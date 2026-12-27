import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s32046 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353654517804) (lf 90117) (lf 90117)) (node (lf 100617059360931) (lf 123151745237036) (lf 100617059360931) (lf 100617059360931)) (node (lf 6375989323) (lf 891803993536774182) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 1071939182069006358) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 954875280517398604) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 123158993305676) (lf 7449600047) (lf 7449600047)) (node (lf 118761551708308) (lf 7969741112153366380552) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293453) (lf 7305658340891777351716) (lf 3293453) (lf 3293453))) (node (node (lf 14161191059) (lf 475164) (lf 14161191059) (lf 14161191059)) (node (lf 69823216705591) (lf 1116992771199909942) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709555343520) (lf 6051225687487578062860) (lf 123709555343520) (lf 123709555343520)) (node (lf 3457353) (lf 7305703380186586021930) (lf 3457353) (lf 3457353))) (node (node (lf 6375612447) (lf 139649252048936) (lf 6375612447) (lf 6375612447)) (node (lf 6912860231) (lf 9372062998708729348180) (lf 6912860231) (lf 6912860231)) (node (lf 7584194667) (lf 7453205263087864905748) (lf 7584194667) (lf 7584194667)) (node (lf 3506547) (lf 8781560015069509140550) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597579) (lf 14227767307) (lf 1597579) (lf 1597579)) (node (lf 3288670217) (lf 1080980466318344236) (lf 3288670217) (lf 3288670217)) (node (lf 62127843434573) (lf 127557845344344) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986798647) (lf 747682206847385626) (lf 7986798647) (lf 7986798647))) (node (node (lf 385055) (lf 1117009265149542484) (lf 385055) (lf 385055)) (node (lf 11216124826914795094032) (lf 125358956118106) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 729173) (lf 7453340364479616499720) (lf 729173) (lf 729173)) (node (lf 3195163) (lf 7453367401470543560740) (lf 3195163) (lf 3195163))) (node (node (lf 1237015) (lf 1080976068271767580) (lf 1237015) (lf 1237015)) (node (lf 12819243169) (lf 1144037459110920250) (lf 12819243169) (lf 12819243169)) (node (lf 55531981545509) (lf 7969714092754625363980) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424597) (lf 7453340386469849055280) (lf 3424597) (lf 3424597))) (node (node (lf 1297054836638056464) (lf 8633995053186144632872) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1477229061658427460) (lf 8634103170363527299168) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 69826572574767) (lf 891794096388620308) (lf 69826572574767) (lf 69826572574767)) (node (lf 3539325) (lf 1071984268622544976) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10000343173) (lf 16107044875) (lf 10000343173) (lf 10000343173)) (node (lf 32438613270563) (lf 1144039658134208556) (lf 32438613270563) (lf 32438613270563)) (node (lf 132506252353681) (lf 6124994647185017716744) (lf 132506252353681) (lf 132506252353681)) (node (lf 1007725) (lf 936833391197290522) (lf 1007725) (lf 1007725))) (node (node (lf 7600842271574581133446) (lf 125353386098788) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691405335) (lf 139653278580836) (lf 3691405335) (lf 3691405335)) (node (lf 50033349713947) (lf 909801897828368392) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260711) (lf 7453277330577507614758) (lf 3260711) (lf 3260711))) (node (node (lf 87970997764232) (lf 1144039658134208540) (lf 87970997764232) (lf 87970997764232)) (node (lf 15235375299) (lf 8412724216084984234060) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 1044931879968833548) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375457) (lf 127555160752176) (lf 3375457) (lf 3375457))) (node (node (lf 11476967587) (lf 1053934678895804456) (lf 11476967587) (lf 11476967587)) (node (lf 129207314784459) (lf 9371999957110039068772) (lf 129207314784459) (lf 129207314784459)) (node (lf 9372026984762365821102) (lf 738672808569372694) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 116557561364508))) (node (node (node (lf 1630343) (lf 1026920779659116598) (lf 1630343) (lf 1630343)) (node (lf 59926403964941) (lf 12214648886) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916739) (lf 7674566185375712411656) (lf 14295916739) (lf 14295916739)) (node (lf 3260675) (lf 7453340377673756033056) (lf 3260675) (lf 3260675))) (node (node (lf 10805715081) (lf 981877083783626780) (lf 10805715081) (lf 10805715081)) (node (lf 1107989974220161174) (lf 9150503894947532996662) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6376087631) (lf 6493920523659648335884) (lf 6376087631) (lf 6376087631)) (node (lf 3277113) (lf 7969885243834116915238) (lf 3277113) (lf 3277113))) (node (node (lf 86871821664394) (lf 92365822197800) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111747289221) (lf 8855446078252865290324) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030211084363) (lf 1044953870201716748) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391851) (lf 7969885260326791331908) (lf 3391851) (lf 3391851))) (node (node (lf 125905424130181) (lf 835628) (lf 125905424130181) (lf 125905424130181)) (node (lf 12249124497688531337228) (lf 972852294557827080) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507124957360) (lf 855766398881218582) (lf 132507124957360) (lf 132507124957360)) (lf 92368037265448)))) (node (node (node (node (lf 286739) (lf 131950724382764) (lf 286739) (lf 286739)) (node (lf 819750800968704134) (lf 136347495383084) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7449862223) (lf 909820591069544490) (lf 7449862223) (lf 7449862223)) (node (lf 991349) (lf 7305631313796454940698) (lf 991349) (lf 991349))) (node (node (lf 80999653353768227677749252) (lf 1053954472319729740) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 131955086458956) (lf 16040468655) (lf 16040468655)) (node (lf 5973368855) (lf 7453250292487068925960) (lf 5973368855) (lf 5973368855)) (node (lf 3260687) (lf 1044926384021225508) (lf 3260687) (lf 3260687))) (node (node (lf 12013756563) (lf 835612) (lf 12013756563) (lf 12013756563)) (node (lf 11732696719070832476190) (lf 954875276826345530) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 7181475939) (lf 7231817308207136849932) (lf 7181475939) (lf 7181475939)) (node (lf 3260747) (lf 7453340383171314171946) (lf 3260747) (lf 3260747))) (node (node (lf 4228112407) (lf 9150404808059149271080) (lf 4228112407) (lf 4228112407)) (node (lf 13826056326) (lf 9150593986731289870426) (lf 13826056326) (lf 13826056326)) (node (lf 7584194661) (lf 7305658332095684329492) (lf 7584194661) (lf 7584194661)) (node (lf 3424633) (lf 972886377472131142) (lf 3424633) (lf 3424633)))) (node (node (node (lf 7158066364012550996100) (lf 15033491552) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104984289447) (lf 119853613269036) (lf 128104984289447) (lf 128104984289447)) (node (lf 7583965261) (lf 5903588682303826657288) (lf 7583965261) (lf 7583965261)) (node (lf 17114783927) (lf 7453277323980437848090) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302673) (lf 1080983766665396314) (lf 1302673) (lf 1302673)) (node (lf 11879653521) (lf 136354072559706) (lf 11879653521) (lf 11879653521)) (node (lf 991321) (lf 7453367386077380771848) (lf 991321) (lf 991321)) (node (lf 3490077) (lf 1044943976207532068) (lf 3490077) (lf 3490077))) (node (node (lf 12282224791) (lf 116555078336540) (lf 12282224791) (lf 12282224791)) (node (lf 4765294659) (lf 1117021358502264890) (lf 4765294659) (lf 4765294659)) (node (lf 13134604253569890156580) (lf 6272640659568023879692) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3408215) (lf 7674728336952530599984) (lf 3408215) (lf 3408215))) (node (node (lf 15100813471) (lf 8412670153098246389800) (lf 15100813471) (lf 15100813471)) (node (lf 1663051) (lf 1117015860944093280) (lf 1663051) (lf 1663051)) (node (lf 110621361578709332567638062) (lf 6125012669280108625942) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3441023))) (node (node (node (lf 11074117765) (lf 16643981323) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 1080992560946429996) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8855446076609906966672) (lf 7674521149379438624776) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 14093884496544902529118) (lf 7453223284083444187168) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3288473613) (lf 1117018061242564708) (lf 3288473613) (lf 3288473613)) (node (lf 7986405415) (lf 17046683750) (lf 7986405415) (lf 7986405415)) (node (lf 120410684874907) (lf 1044949471886704648) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244331) (lf 7305766428382346068006) (lf 3244331) (lf 3244331))) (node (node (lf 118757994430600) (lf 1144042956669141020) (lf 118757994430600) (lf 118757994430600)) (node (lf 46734412128323) (lf 8855464088253328293964) (lf 46734412128323) (lf 46734412128323)) (node (lf 13208400238163494748198) (lf 7674728317161321299980) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490145) (lf 7453367415764194721854) (lf 3490145) (lf 3490145))) (node (node (lf 12013854883) (lf 9150638995239772962856) (lf 12013854883) (lf 12013854883)) (node (lf 8634004080183119200394) (lf 1080992560946430054) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856946257) (lf 747680007824130070) (lf 62129856946257) (lf 62129856946257)) (lf 139647305891868))) (node (node (node (lf 11342520453) (lf 1053942377691824182) (lf 11342520453) (lf 11342520453)) (node (lf 11068532857727317475340) (lf 139650191573046) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 981901281160872082) (lf 7231862342004387381256) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3350935) (lf 7674728328156437577760) (lf 3350935) (lf 3350935))) (node (node (lf 14027071633) (lf 1116985074618007580) (lf 14027071633) (lf 14027071633)) (node (lf 20938407976) (lf 8855392018564662329398) (lf 20938407976) (lf 20938407976)) (node (lf 1843297) (lf 7453151215494289850380) (lf 1843297) (lf 1843297)) (node (lf 3440955) (lf 7674755353052736733222) (lf 3440955) (lf 3440955))) (node (node (lf 18143888236565) (lf 1144006672784916520) (lf 18143888236565) (lf 18143888236565)) (node (lf 954875284410613892) (lf 8634103163766457532500) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 58830516477995) (lf 6051225691885624573972) (lf 58830516477995) (lf 58830516477995)) (node (lf 3285391) (lf 7674755369545411149892) (lf 3285391) (lf 3285391))) (node (node (lf 1026913085091496068) (lf 17046683692) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114912724033677) (lf 909804098395127820) (lf 114912724033677) (lf 114912724033677)) (node (lf 958563) (lf 7453367393773962166294) (lf 958563) (lf 958563)) (lf 1080956278874701864)))) (node (node (node (node (lf 1204357) (lf 12214255627) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 1026932871938015276) (lf 2751782949) (lf 2751782949)) (node (lf 16040730831) (lf 936857582399258694) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 720660609083113498) (lf 8523817079) (lf 8523817079))) (node (node (lf 79174300680324) (lf 981901276328181844) (lf 79174300680324) (lf 79174300680324)) (node (lf 12819226791) (lf 123159530176596) (lf 12819226791) (lf 12819226791)) (node (lf 6376022087) (lf 7305703361494888349704) (lf 6376022087) (lf 6376022087)) (node (lf 3195157) (lf 1044928583044513828) (lf 3195157) (lf 3195157))) (node (node (lf 46731190509587) (lf 17046683676) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819292319) (lf 1117004865827602490) (lf 12819292319) (lf 12819292319)) (node (lf 15772459235) (lf 7969687071156861091852) (lf 15772459235) (lf 15772459235)) (node (lf 3457357) (lf 7453376411968333201450) (lf 3457357) (lf 3457357))) (node (node (lf 10805829783) (lf 92365822312488) (lf 10805829783) (lf 10805829783)) (node (lf 4765294601) (lf 9371972930014716657754) (lf 4765294601) (lf 4765294601)) (node (lf 7315693613) (lf 7453250299084138692628) (lf 7315693613) (lf 7315693613)) (node (lf 3187075) (lf 1071984267951456326) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 15301959780) (lf 2483101701) (lf 2483101701)) (node (lf 128104447385737) (lf 1144034160575987756) (lf 128104447385737) (lf 128104447385737)) (node (lf 7583965201) (lf 7674476113383164837896) (lf 7583965201) (lf 7583965201)) (node (lf 136905775456473) (lf 882790195668746266) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1433739) (lf 1026943869403299936) (lf 1433739) (lf 1433739)) (node (lf 1080961229026295952) (lf 128657893703776) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8120967257) (lf 1044942874816839688) (lf 8120967257) (lf 8120967257)) (node (lf 3244321) (lf 1071946878650400804) (lf 3244321) (lf 3244321))) (node (node (lf 14563860629) (lf 1008926169741606940) (lf 14563860629) (lf 14563860629)) (node (lf 13356277955) (lf 8265096220299510841420) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425509) (lf 747674510265991180) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359067) (lf 8781541988576371720240) (lf 3359067) (lf 3359067))) (node (node (lf 1843361) (lf 8412697174696010661928) (lf 1843361) (lf 1843361)) (node (lf 99739700883462732043010058) (lf 9150666047623862812768) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192090799) (lf 693636812295585814) (lf 132507192090799) (lf 132507192090799)) (lf 92368305192988))) (node (node (node (lf 13221798021) (lf 17046683659) (lf 13221798021) (lf 13221798021)) (node (lf 1053937981793255562) (lf 1144046255204073516) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 696403) (lf 5903651732698609958920) (lf 696403) (lf 696403)) (node (lf 17114775790) (lf 747685505382268960) (lf 17114775790) (lf 17114775790))) (node (node (lf 5435957257) (lf 1144042957541720170) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841239) (lf 136355548954736) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410617757850) (lf 1071931485487611912) (lf 120410617757850) (lf 120410617757850)) (node (lf 3457325) (lf 1044939578295173158) (lf 3457325) (lf 3457325))) (node (node (lf 50031738724379) (lf 11274649640) (lf 50031738724379) (lf 50031738724379)) (node (lf 6778691653) (lf 1117004865827815500) (lf 6778691653) (lf 6778691653)) (node (lf 136904835899561) (lf 891789698342109196) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424613) (lf 891817186132803646) (lf 3424613) (lf 3424613))) (node (node (lf 8338730055520019054755) (lf 9372062974519473537064) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 1144050653250650214) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510795824) (lf 7969759134248457289750) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 819747500218302504))) (node (node (node (lf 106507) (lf 1116992772475125814) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 15033172026) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486623764) (lf 738665111987978248) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3211529) (lf 8781541979780278698016) (lf 3211529) (lf 3211529))) (node (node (lf 1543675923) (lf 112155286667292) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 9371927874227233570870) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457315920) (lf 1044916486805815308) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211583) (lf 8781559997477323096102) (lf 3211583) (lf 3211583))) (node (node (lf 1279039888305635348) (lf 116559507521576) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1026937276964839556) (lf 1053958868151615572) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407411962059) (lf 7453178241490100633620) (lf 131407411962059) (lf 131407411962059)) (node (lf 3408241) (lf 1044949475913236548) (lf 3408241) (lf 3408241))) (node (node (lf 56628540153895) (lf 1008906378532012076) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713499443340) (lf 127552745070604) (lf 112713499443340) (lf 112713499443340)) (node (lf 1007715) (lf 7674737329858134196246) (lf 1007715) (lf 1007715)) (lf 1105964)))) (node (node (node (node (lf 1335431) (lf 1138746) (lf 1335431) (lf 1335431)) (node (lf 2751782921) (lf 1144026463994478636) (lf 2751782921) (lf 2751782921)) (node (lf 1071971074416656582) (lf 114357061795920) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8523800679) (lf 6272640667264605274138) (lf 8523800679) (lf 8523800679))) (node (node (lf 139275) (lf 1026937272601968724) (lf 139275) (lf 139275)) (node (lf 62125695688749) (lf 131955623329876) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104422856315781142) (lf 792708307516522504) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3227927) (lf 1044931881579446308) (lf 3227927) (lf 3227927))) (node (node (lf 1243039678052057092) (lf 128649974464540) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 140200551833759) (lf 1080983764853276730) (lf 140200551833759) (lf 140200551833759)) (node (lf 15772442787) (lf 7231844329804901122060) (lf 15772442787) (lf 15772442787)) (node (lf 3178833) (lf 909820589526040618) (lf 3178833) (lf 3178833))) (node (node (lf 12819095703) (lf 1144006672785031208) (lf 12819095703) (lf 12819095703)) (node (lf 5973352517) (lf 9371999951612480929882) (lf 5973352517) (lf 5973352517)) (node (lf 69826572574827) (lf 7453340371076686266388) (lf 69826572574827) (lf 69826572574827)) (node (lf 3416479) (lf 972891875030270032) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 15704580202) (lf 4630618117) (lf 4630618117)) (node (lf 1044931881915957384) (lf 1117015860944044076) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 132506252353743) (lf 7231790284410349322248) (lf 132506252353743) (lf 132506252353743)) (node (lf 1040507) (lf 7969903251635556663322) (lf 1040507) (lf 1040507))) (node (node (lf 1695879) (lf 1080987063388209163) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 15301656676) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 891787499318853640) (lf 16711950553) (lf 16711950553)) (node (lf 3227941) (lf 7969759143044550311974) (lf 3227941) (lf 3227941))) (node (node (lf 10805747849) (lf 123152148201500) (lf 10805747849) (lf 10805747849)) (node (lf 13624729795) (lf 9150539935839179931724) (lf 13624729795) (lf 13624729795)) (node (lf 127558718603428) (lf 7453250294686092181516) (lf 127558718603428) (lf 127558718603428)) (node (lf 3490139) (lf 1044946176036126768) (lf 3490139) (lf 3490139))) (node (node (lf 2885984291) (lf 8634085125178692206632) (lf 2885984291) (lf 2885984291)) (node (lf 120410416455883) (lf 1080989262411513956) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773485231) (lf 7453205264187376533526) (lf 140203773485231) (lf 140203773485231)) (lf 1105948))) (node (node (node (lf 581639) (lf 954863185889493046) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 116560447045686) (lf 26941055131661) (lf 26941055131661)) (node (lf 745555) (lf 1044919785072312328) (lf 745555) (lf 745555)) (node (lf 140204243271870) (lf 765699903891783712) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 9731940489) (lf 819747494782369820) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322647) (lf 1053942375476838454) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701915) (lf 5903624713299868942348) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244337) (lf 7674728331454972461094) (lf 3244337) (lf 3244337))) (node (node (lf 85232590831888008332066826) (lf 954855485616783400) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111747289283) (lf 9372026965513663807564) (lf 117111747289283) (lf 117111747289283)) (node (lf 136355080077480) (lf 1044946173620207628) (lf 136355080077480) (lf 136355080077480)) (node (lf 3408231) (lf 1044946176975650878) (lf 3408231) (lf 3408231))) (node (node (lf 55528357404677) (lf 14227767340) (lf 55528357404677) (lf 55528357404677)) (node (lf 44535388872717) (lf 9372063014101892137072) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192074417) (lf 1044931880639922198) (lf 132507192074417) (lf 132507192074417)) (lf 1008898684568207400))) (node (node (node (lf 1155211) (lf 9060532282) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 16107044922) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530389) (lf 7231871349203642138632) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178765) (lf 8781559994178788212768) (lf 3178765) (lf 3178765))) (node (node (lf 5570256915) (lf 125351036813340) (lf 5570256915) (lf 5570256915)) (node (lf 11585104751532957843482) (lf 1026920777444524086) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123709622460577) (lf 7231799293808627335180) (lf 123709622460577) (lf 123709622460577)) (node (lf 3350935) (lf 972868785286086694) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 11275124776) (lf 1302559) (lf 1302559)) (node (lf 6912860231) (lf 8855491114249139077204) (lf 6912860231) (lf 6912860231)) (node (lf 130857656139946) (lf 6051252713483388846100) (lf 130857656139946) (lf 130857656139946)) (node (lf 3359091) (lf 7674755370644922777670) (lf 3359091) (lf 3359091))) (node (node (lf 88859811120685952352403462) (lf 1116992771199516716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 909811795379175450) (lf 5436465223) (lf 5436465223)) (node (lf 111830139851395718072385586) (lf 1044946174291296278) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 116557292929068))))) (node (node (node (node (node (lf 155653) (lf 9060532268) (lf 155653) (lf 155653)) (node (lf 6715398561535624495238) (lf 125351036928044) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7449731147) (lf 909818392046288934) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 6051252716781923729434) (lf 1859763) (lf 1859763))) (node (node (lf 42334217707533) (lf 981896878281670732) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702699) (lf 125358016593996) (lf 11879702699) (lf 11879702699)) (node (lf 972894631594852500) (lf 747672311242735624) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3162383) (lf 7453232293481722200100) (lf 3162383) (lf 3162383))) (node (node (lf 10403111059) (lf 14630469660) (lf 10403111059) (lf 10403111059)) (node (lf 69823216705583) (lf 9150639002936354357302) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709555343520) (lf 6125012663782550487052) (lf 123709555343520) (lf 123709555343520)) (node (lf 3490121) (lf 7453277332776530870314) (lf 3490121) (lf 3490121))) (node (node (lf 2080595991) (lf 819747495050919976) (lf 2080595991) (lf 2080595991)) (node (lf 113263053914246) (lf 8412724223781565628506) (lf 113263053914246) (lf 113263053914246)) (node (lf 7315742821) (lf 7674566191972782178324) (lf 7315742821) (lf 7315742821)) (node (lf 3252619) (lf 7969930297422576746566) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 14630838362) (lf 1335443) (lf 1335443)) (node (lf 97318121824421) (lf 1117009263874179116) (lf 97318121824421) (lf 97318121824421)) (node (lf 6510223439) (lf 130849736343646) (lf 6510223439) (lf 6510223439)) (node (lf 974903) (lf 7010528444612839030810) (lf 974903) (lf 974903))) (node (node (lf 81605370723245044590002182) (lf 1008926172627337306) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702697) (lf 14630568026) (lf 11879702697) (lf 11879702697)) (node (lf 8120901717) (lf 7674701293364533772296) (lf 8120901717) (lf 8120901717)) (node (lf 3244315) (lf 7674728330355460833316) (lf 3244315) (lf 3244315))) (node (node (lf 10256632915856606773254) (lf 1117004865827602460) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1450145) (lf 1053967664244621370) (lf 1450145) (lf 1450145)) (node (lf 59930162274341) (lf 6272631652368769122316) (lf 59930162274341) (lf 59930162274341)) (node (lf 3473749) (lf 1044939578966261808) (lf 3473749) (lf 3473749))) (node (node (lf 10625756950164884652048) (lf 9150503887250951602216) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1477229060987322376) (lf 8855464099248444571744) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 69826438324327) (lf 7674755343157132083220) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359103) (lf 127557845106776) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074084997) (lf 16107266160) (lf 11074084997) (lf 11074084997)) (node (lf 58827831877675) (lf 128649974825004) (lf 58827831877675) (lf 58827831877675)) (node (lf 1080987069898670284) (lf 7231799291609604079624) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 208915397509228) (lf 972862188216320026) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1187857) (lf 125353654534244) (lf 1187857) (lf 1187857)) (node (lf 4228309031) (lf 15704342630) (lf 4228309031) (lf 4228309031)) (node (lf 12765696389844703002698) (lf 1044946173351772168) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3309863) (lf 7969786164642314584102) (lf 3309863) (lf 3309863))) (node (node (lf 118757994446996) (lf 131948912361500) (lf 118757994446996) (lf 118757994446996)) (node (lf 8338874188302428700867) (lf 9150593979034708475980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65427854647335) (lf 7453340366678639755276) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408225) (lf 1071953475720167472) (lf 3408225) (lf 3408225))) (node (node (lf 12013838499) (lf 1080956277062680616) (lf 12013838499) (lf 12013838499)) (node (lf 129207314800843) (lf 9150666049822886068324) (lf 129207314800843) (lf 129207314800843)) (node (lf 1144046262788145326) (lf 7305658333195195957270) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 123154631229468))) (node (node (node (lf 1122313) (lf 1026920777309929483) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 128655075131446) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 1044923083607244808) (lf 14295916691) (lf 14295916691)) (node (lf 3293443) (lf 855771896439357472) (lf 3293443) (lf 3293443))) (node (node (lf 11879456905) (lf 1008898681950502940) (lf 11879456905) (lf 11879456905)) (node (lf 1107986125593821334) (lf 9371864823832450269238) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8523604059) (lf 7010429357724455305228) (lf 8523604059) (lf 8523604059)) (node (lf 3309881) (lf 891803991993270310) (lf 3309881) (lf 3309881))) (node (node (lf 119857371897994) (lf 1053934678895329320) (lf 119857371897994) (lf 119857371897994)) (node (lf 125907840311429) (lf 9150593983432754987092) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030211084331) (lf 1071984264059142156) (lf 61030211084331) (lf 61030211084331)) (node (lf 3441003) (lf 891820484667686980) (lf 3441003) (lf 3441003))) (node (node (lf 92370051022980) (lf 15704342572) (lf 92370051022980) (lf 92370051022980)) (node (lf 114912724082885) (lf 666609718516678668) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507124760752) (lf 1044939577221431318) (lf 132507124760752) (lf 132507124760752)) (lf 92368305700904)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348770959404) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 954875276826345516) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100949364644900102929465414) (lf 909820591472197674) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958565) (lf 7453205266386399789082) (lf 958565) (lf 958565))) (node (node (lf 81000833945388945089052676) (lf 1080976070084001868) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 136353133035596) (lf 11745452199) (lf 11745452199)) (node (lf 6376071239) (lf 765686709752250376) (lf 6376071239) (lf 6376071239)) (node (lf 3293455) (lf 7231889378995314442276) (lf 3293455) (lf 3293455))) (node (node (lf 14161240211) (lf 15704342556) (lf 14161240211) (lf 14161240211)) (node (lf 11732696719070564040734) (lf 981896874993221690) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6778806339) (lf 7305604284502109274124) (lf 6778806339) (lf 6778806339)) (node (lf 3342667) (lf 7453367404769078444074) (lf 3342667) (lf 3342667))) (node (node (lf 6375596055) (lf 918826688061063208) (lf 6375596055) (lf 6375596055)) (node (lf 113263053914246) (lf 9371954915616207143002) (lf 113263053914246) (lf 113263053914246)) (node (lf 7584194637) (lf 7453232284685629177876) (lf 7584194637) (lf 7584194637)) (node (lf 3449251) (lf 1044953874094030918) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 15033524320) (lf 1089541) (lf 1089541)) (node (lf 128104447402121) (lf 1053962166686400556) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192781) (lf 7231754255613330292744) (lf 62128917192781) (lf 62128917192781)) (node (lf 139654621749430) (lf 7453340374375221149722) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 1433745) (lf 1144034160575987719) (lf 1433745) (lf 1433745)) (node (lf 16174686377) (lf 139652607492186) (lf 16174686377) (lf 16174686377)) (node (lf 6510288981) (lf 7674728314962298044424) (lf 6510288981) (lf 6510288981)) (node (lf 3522845) (lf 972867685774458916) (lf 3522845) (lf 3522845))) (node (node (lf 819742003734659206) (lf 1080980466318344220) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5033730115) (lf 1117024657037197370) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076771388835266596) (lf 7231871351402665394188) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424599) (lf 7453376415266868084784) (lf 3424599) (lf 3424599))) (node (node (lf 15100813471) (lf 8634031081983163662376) (lf 15100813471) (lf 15100813471)) (node (lf 58829174317131) (lf 1144037459110969440) (lf 58829174317131) (lf 58829174317131)) (node (lf 110621361574202983892762670) (lf 6493947550754970746902) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3473791))) (node (node (node (lf 13221601413) (lf 16644137080) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 1117021358502264876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080987069898670224) (lf 675614717204676616) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 14093884496544902529086) (lf 7010510433512864399392) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5435957261) (lf 131950455947366) (lf 5435957261) (lf 5435957261)) (node (lf 7986405399) (lf 131957099724906) (lf 7986405399) (lf 7986405399)) (node (lf 14698561738) (lf 972852292611670024) (lf 14698561738) (lf 14698561738)) (node (lf 3260715) (lf 7453340380972290916390) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 1117024657037197340) (lf 1269787) (lf 1269787)) (node (lf 55531042021443) (lf 9150611993433217990732) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400242012120989734) (lf 8781532961585907662860) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3514795) (lf 7674728344649111994430) (lf 3514795) (lf 3514795))) (node (node (lf 15235080355) (lf 9371999924124690235432) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478226456714) (lf 1117021358502264934) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856716849) (lf 1044926383081701398) (lf 62129856716849) (lf 62129856716849)) (lf 92368305225768))) (node (node (node (lf 11342585993) (lf 1080963975187660854) (lf 11342585993) (lf 11342585993)) (node (lf 11068532859376786243596) (lf 13690830906) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1744981) (lf 7305649318299359805448) (lf 1744981) (lf 1744981)) (node (lf 3482023) (lf 7453376406470775062560) (lf 3482023) (lf 3482023))) (node (node (lf 14027202705) (lf 360476) (lf 14027202705) (lf 14027202705)) (node (lf 20938948662) (lf 9150539923744552026166) (lf 20938948662) (lf 20938948662)) (node (lf 53332690018337) (lf 7674512144379207122956) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473723) (lf 7969903258232626429990) (lf 3473723) (lf 3473723))) (node (node (lf 18143888236557) (lf 100066832859176) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026932878448541828) (lf 8855464092651374805076) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 109412288176133265261609034) (lf 6125012668180596998164) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3309935) (lf 7969903274725300846660) (lf 3309935) (lf 3309935))) (node (node (lf 125355399856260) (lf 918834384642424876) (lf 125355399856260) (lf 125355399856260)) (node (lf 114362968260804) (lf 909804098797781004) (lf 114362968260804) (lf 114362968260804)) (node (lf 1007735) (lf 7674728322658879438870) (lf 1007735) (lf 1007735)) (lf 1116985074618007563)))) (node (node (node (node (lf 1335429) (lf 12214951990) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 1053954470104891436) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893198023) (lf 972886379418288198) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 6272631660065350516762) (lf 8121147495) (lf 8121147495))) (node (node (lf 918813498284261508) (lf 1008922873824018516) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040452263) (lf 125358553464916) (lf 16040452263) (lf 16040452263)) (node (lf 7986733127) (lf 7453277314084833198088) (lf 7986733127) (lf 7986733127)) (node (lf 3227925) (lf 7305703376888051138596) (lf 3227925) (lf 3227925))) (node (node (lf 46731190509573) (lf 1116992771199516700) (lf 46731190509573) (lf 46731190509573)) (node (lf 17114325175) (lf 116555078336570) (lf 17114325175) (lf 17114325175)) (node (lf 15369789635) (lf 693631314737446924) (lf 15369789635) (lf 15369789635)) (node (lf 3490125) (lf 1044943976610185258) (lf 3490125) (lf 3490125))) (node (node (lf 12819112095) (lf 1053934678895444008) (lf 12819112095) (lf 12819112095)) (node (lf 5973352519) (lf 1053962166686498906) (lf 5973352519) (lf 5973352519)) (node (lf 7315497005) (lf 8781415872393642328084) (lf 7315497005) (lf 7315497005)) (node (lf 3219847) (lf 7969930299621600002122) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 1106022) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289417) (lf 1026943867054456876) (lf 128104984289417) (lf 128104984289417)) (node (lf 101553901350691461298487312) (lf 1044912088490803208) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712122600) (lf 7453376403172240179226) (lf 16712122600) (lf 16712122600))) (node (node (lf 1695883) (lf 1026943869671735392) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 131956428636256) (lf 1466419) (lf 1466419)) (node (lf 136904298930389) (lf 7453376393276635529224) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277089) (lf 7010528451209908797478) (lf 3277089) (lf 3277089))) (node (node (lf 10805764233) (lf 1053962166686400540) (lf 10805764233) (lf 10805764233)) (node (lf 13624713411) (lf 8412670172889455689804) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 1044926382410612748) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391835) (lf 7674755358550294872112) (lf 3391835) (lf 3391835))) (node (node (lf 15100813457) (lf 8634058103580927934504) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385855918090) (lf 9372026976508780085344) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203907735759) (lf 6272613643467817746454) (lf 140203907735759) (lf 140203907735759)) (lf 2953019399))) (node (node (node (lf 73735) (lf 17046790270) (lf 73735) (lf 73735)) (node (lf 128654538793098) (lf 1144050653250650156) (lf 128654538793098) (lf 128654538793098)) (node (lf 6107603027) (lf 7305604282303086018568) (lf 6107603027) (lf 6107603027)) (node (lf 140204243271870) (lf 1044926383752790048) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 3288604689) (lf 1144046255204073483) (lf 3288604689) (lf 3288604689)) (node (lf 100617327796375) (lf 139654083887216) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410617757850) (lf 1071984263790706696) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522861) (lf 8781505954281794551846) (lf 3522861) (lf 3522861))) (node (node (lf 32437673615379) (lf 819747494782402600) (lf 32437673615379) (lf 32437673615379)) (node (lf 5704818693) (lf 8855491109851092566092) (lf 5704818693) (lf 5704818693)) (node (lf 136905372803241) (lf 1044943974596919308) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457381) (lf 1044943977952362558) (lf 3457381) (lf 3457381))) (node (node (lf 1351717) (lf 12214255660) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 9150666053121420951658) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792661942320) (lf 765694406333644822) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 92368305340456))) (node (node (node (lf 221195) (lf 1144014370239397942) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 15301640250) (lf 4228259887) (lf 4228259887)) (node (lf 102762974708232082422267924) (lf 1044925282630533128) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3227913) (lf 7674755349754201849888) (lf 3227913) (lf 3227913))) (node (node (lf 1812111379) (lf 116553870049308) (lf 1812111379) (lf 1812111379)) (node (lf 32439015923739) (lf 1008906378935009334) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585320401457315872) (lf 8781316788803793485836) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244351) (lf 7969930279830390702118) (lf 3244351) (lf 3244351))) (node (node (lf 1279039888305635340) (lf 119858042454056) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 581699) (lf 1080980466318491732) (lf 581699) (lf 581699)) (node (lf 131407411962027) (lf 7674539170375017906196) (lf 131407411962027) (lf 131407411962027)) (node (lf 3441009) (lf 1044953873959813188) (lf 3441009) (lf 3441009))) (node (node (lf 88858040197222780681601030) (lf 1026920777309929516) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114362968211596) (lf 765696606900404250) (lf 114362968211596) (lf 114362968211596)) (node (lf 1007699) (lf 891795195900248086) (lf 1007699) (lf 1007699)) (lf 360459)))) (node (node (node (node (lf 1597575) (lf 13691314252) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 1008922871206674476) (lf 3288670245) (lf 3288670245)) (node (lf 1712209) (lf 127557308473424) (lf 1712209) (lf 1712209)) (node (lf 1040503) (lf 7010510430214329516058) (lf 1040503) (lf 1040503))) (node (node (lf 385041) (lf 116557293076564) (lf 385041) (lf 385041)) (node (lf 62125695672361) (lf 136353669906516) (lf 62125695672361) (lf 62125695672361)) (node (lf 12618104419557378146326) (lf 1044931879700398088) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3277079) (lf 7453340379872779288612) (lf 3277079) (lf 3277079))) (node (node (lf 14295408787) (lf 981896874993221660) (lf 14295408787) (lf 14295408787)) (node (lf 1144019320927797406) (lf 1117012562409111610) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1053967672365564066) (lf 7305631306099873546252) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3342673) (lf 1044946175633473578) (lf 3342673) (lf 3342673))) (node (node (lf 855771900802187414) (lf 7822338313941447966760) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 5436383241) (lf 9372026973210245202010) (lf 5436383241) (lf 5436383241)) (node (lf 69826572574823) (lf 7305793440084505690132) (lf 69826572574823) (lf 69826572574823)) (node (lf 3441021) (lf 1044953874765119568) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2483200005) (lf 15704342539) (lf 2483200005) (lf 2483200005)) (node (lf 1044931881915941000) (lf 1144037459110920236) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 132506252353741) (lf 7305577260705321746440) (lf 132506252353741) (lf 132506252353741)) (node (lf 1007723) (lf 909811793433018394) (lf 1007723) (lf 1007723))) (node (node (lf 1433759) (lf 1117015862219309152) (lf 1433759) (lf 1433759)) (node (lf 100067571941522) (lf 128658162139236) (lf 100067571941522) (lf 100067571941522)) (node (lf 136354476007636) (lf 1044943974328483848) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162407) (lf 765703202426667046) (lf 3162407) (lf 3162407))) (node (node (lf 14563942549) (lf 1053965465221333020) (lf 14563942549) (lf 14563942549)) (node (lf 14161600707) (lf 9371900864724097204300) (lf 14161600707) (lf 14161600707)) (node (lf 125909249589412) (lf 1044928581433901068) (lf 125909249589412) (lf 125909249589412)) (node (lf 3539291) (lf 8781560002974881234992) (lf 3539291) (lf 3539291))) (node (node (lf 2886000675) (lf 1026913080863129640) (lf 2886000675) (lf 2886000675)) (node (lf 129206509478091) (lf 1144039658134224996) (lf 129206509478091) (lf 129206509478091)) (node (lf 1144046262788374734) (lf 6125057705276382412822) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 229387))) (node (node (node (lf 1122439) (lf 981884783653765174) (lf 1122439) (lf 1122439)) (node (lf 59926672416811) (lf 119858981978166) (lf 59926672416811) (lf 59926672416811)) (node (lf 679955) (lf 7231844327605877866504) (lf 679955) (lf 679955)) (node (lf 3162371) (lf 7305703374689027883040) (lf 3162371) (lf 3162371))) (node (node (lf 10805715085) (lf 92362869375004) (lf 10805715085) (lf 10805715085)) (node (lf 135801968320663) (lf 8265060179407863906358) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338127) (lf 6051198665889813790732) (lf 6510338127) (lf 6510338127)) (node (lf 3309873) (lf 882796792738512934) (lf 3309873) (lf 3309873))) (node (node (lf 85232590957989897477251082) (lf 981877083783659560) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125907840311491) (lf 9372062994310682837068) (lf 125907840311491) (lf 125907840311491)) (node (lf 136355549880488) (lf 8781559983183671934988) (lf 136355549880488) (lf 136355549880488)) (node (lf 3424615) (lf 1044949475510583358) (lf 3424615) (lf 3424615))) (node (node (lf 10773096719422698307588) (lf 14630469676) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12249124497688531386436) (lf 891787501265010696) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507191877809) (lf 7305766419586253045782) (lf 132507191877809) (lf 132507191877809)) (lf 1008898684836642856))) (node (node (node (lf 1269899) (lf 128652189450298) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 16643981370) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 7305658325498614562824) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 972865486751203360) (lf 3195149) (lf 3195149))) (node (node (lf 10134659219) (lf 136347495268380) (lf 10134659219) (lf 10134659219)) (node (lf 11585104749883086422042) (lf 8634103147273783115830) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101264080) (lf 7453160222693544607756) (lf 15101264080) (lf 15101264080)) (node (lf 3547567) (lf 1044953871946547238) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 128654135607336) (lf 2214846491) (lf 2214846491)) (node (lf 843847) (lf 9150639019429028773972) (lf 843847) (lf 843847)) (node (lf 130857655943338) (lf 6125039689778361270292) (lf 130857655943338) (lf 130857655943338)) (node (lf 3391859) (lf 7969903275824812474438) (lf 3391859) (lf 3391859))) (node (node (lf 96218610196643) (lf 1144014369366392876) (lf 96218610196643) (lf 96218610196643)) (node (lf 6376005711) (lf 84670247845914) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 936831192174034966) (lf 2023651) (lf 2023651)) (lf 116557561364524))))) (node (node (node (node (node (lf 286725) (lf 9328967724) (lf 286725) (lf 286725)) (node (lf 783718705347707014) (lf 128649974464556) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 6375989319) (lf 909818392448942118) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 6125039693076896153626) (lf 1728691) (lf 1728691))) (node (node (lf 42334217674757) (lf 1008918476045942860) (lf 42334217674757) (lf 42334217674757)) (node (lf 11879702695) (lf 13691043916) (lf 11879702695) (lf 11879702695)) (node (lf 117112082825364) (lf 1044926382142177288) (lf 117112082825364) (lf 117112082825364)) (node (lf 3211535) (lf 7674593222366639472676) (lf 3211535) (lf 3211535))) (node (node (lf 12013723795) (lf 15033171996) (lf 12013723795) (lf 12013723795)) (node (lf 69823216705567) (lf 9372026953419035902006) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859683) (lf 6272586616372495335436) (lf 1859683) (lf 1859683)) (node (lf 3162443) (lf 1044931881982099498) (lf 3162443) (lf 3162443))) (node (node (lf 4228112411) (lf 7822239234749645635624) (lf 4228112411) (lf 4228112411)) (node (lf 113263053914246) (lf 1008926170144309338) (lf 113263053914246) (lf 113263053914246)) (node (lf 7315742797) (lf 7969714097152671875092) (lf 7315742797) (lf 7315742797)) (node (lf 3375481) (lf 936857580453101638) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597587) (lf 14630469643) (lf 1597587) (lf 1597587)) (node (lf 128104447402149) (lf 1144030862041055276) (lf 128104447402149) (lf 128104447402149)) (node (lf 62128917192783) (lf 5460866824533992112136) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114800375) (lf 7453250302382673575962) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187979) (lf 1026940571136852058) (lf 1187979) (lf 1187979)) (node (lf 132503030849705) (lf 128657491050586) (lf 132503030849705) (lf 132503030849705)) (node (lf 794713) (lf 1044939576281907208) (lf 794713) (lf 794713)) (node (lf 3277083) (lf 7453376408669798318116) (lf 3277083) (lf 3277083))) (node (node (lf 10671546515) (lf 981901273039798300) (lf 10671546515) (lf 10671546515)) (node (lf 12752126112) (lf 1080989262411497530) (lf 12752126112) (lf 12752126112)) (node (lf 13134604257418382426180) (lf 7453223273088327909388) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490133) (lf 7305793455477668479024) (lf 3490133) (lf 3490133))) (node (node (lf 1297089471455674384) (lf 9371864816135868874792) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1477229061658427400) (lf 9371972933313251541088) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 69826438324303) (lf 1044949472692011028) (lf 69826438324303) (lf 69826438324303)) (node (lf 3383707) (lf 1071984269159415896) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221568645) (lf 16643981319) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 131948912361516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1008921229322190992) (lf 7305586267904576503816) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2089087) (lf 1071941381092261914) (lf 2089087) (lf 2089087))) (node (node (lf 1140957193) (lf 1053967666459263076) (lf 1140957193) (lf 1140957193)) (node (lf 4228309015) (lf 16107044966) (lf 4228309015) (lf 4228309015)) (node (lf 12765696389844703002650) (lf 7969930263337716285448) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162411) (lf 792724800190939174) (lf 3162411) (lf 3162411))) (node (node (lf 118757323341960) (lf 139646433280028) (lf 118757323341960) (lf 118757323341960)) (node (lf 1613893) (lf 9371954907919625748556) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219142) (lf 7305793435686459179020) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3440993) (lf 1071984266475061296) (lf 3440993) (lf 3440993))) (node (node (lf 15235063971) (lf 1144006672785391656) (lf 15235063971) (lf 15235063971)) (node (lf 129207314768067) (lf 9372026978707803340900) (lf 129207314768067) (lf 129207314768067)) (node (lf 1144045712696787118) (lf 7453232285785140805654) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 128652189450268))) (node (node (node (lf 9740061023700435124228) (lf 1026920779927552054) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068532859376786292772) (lf 131953610063926) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698569923) (lf 6125057697579801018376) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 7305793446681575456800) (lf 3318163) (lf 3318163))) (node (node (lf 14026940553) (lf 1026913080728420380) (lf 14026940553) (lf 14026940553)) (node (lf 1107989974220062870) (lf 8265096208204882935862) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8523603999) (lf 7231790286609372577804) (lf 8523603999) (lf 8523603999)) (node (lf 3359035) (lf 1044943976341749798) (lf 3359035) (lf 3359035))) (node (node (lf 119857170497674) (lf 1080956277062205480) (lf 119857170497674) (lf 119857170497674)) (node (lf 125908377182341) (lf 9371954912317672259668) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930564976683) (lf 6272568606372032331796) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457387) (lf 1044943978355015748) (lf 3457387) (lf 3457387))) (node (node (lf 125355601207458) (lf 16107044908) (lf 125355601207458) (lf 125355601207458)) (node (lf 114912724082829) (lf 666609718919331852) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506722107568) (lf 8781505945485701529622) (lf 132506722107568) (lf 132506722107568)) (lf 1053934681110429736)))) (node (node (node (node (lf 1106053) (lf 139647305891884) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 981896874993221676) (lf 1384489) (lf 1384489)) (node (lf 14027448523) (lf 909831586185822270) (lf 14027448523) (lf 14027448523)) (node (lf 958549) (lf 7674566195271317061658) (lf 958549) (lf 958549))) (node (node (lf 81000834017446539126980612) (lf 1117004867103031372) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 139651667968076) (lf 12819226795) (lf 12819226795)) (node (lf 6376071191) (lf 1044928581165465608) (lf 6376071191) (lf 6376071191)) (node (lf 3326223) (lf 7305676355290286866468) (lf 3326223) (lf 3326223))) (node (node (lf 7748434236364146507923) (lf 16107044892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96114251522628260181950494) (lf 1053954470104891450) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181492323) (lf 7453178237092054122508) (lf 7181492323) (lf 7181492323)) (node (lf 3375437) (lf 7674728333653995716650) (lf 3375437) (lf 3375437))) (node (node (lf 6375858207) (lf 1008898681950650408) (lf 6375858207) (lf 6375858207)) (node (lf 5436399685) (lf 1026940568653824090) (lf 5436399685) (lf 5436399685)) (node (lf 7584194605) (lf 1044926382947483668) (lf 7584194605) (lf 7584194605)) (node (lf 3473785) (lf 127556637147206) (lf 3473785) (lf 3473785)))) (node (node (node (lf 872488965) (lf 15301927012) (lf 872488965) (lf 872488965)) (node (lf 97318121808009) (lf 1080983764853276716) (lf 97318121808009) (lf 97318121808009)) (node (lf 7584096337) (lf 7305541231908302716936) (lf 7584096337) (lf 7584096337)) (node (lf 2039929) (lf 7453367395972985421850) (lf 2039929) (lf 2039929))) (node (node (lf 1695889) (lf 1144034161180262490) (lf 1695889) (lf 1695889)) (node (lf 132503030800529) (lf 125359358771296) (lf 132503030800529) (lf 132503030800529)) (node (lf 66526963769429) (lf 7969876220142187741192) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178785) (lf 1044953871812329508) (lf 3178785) (lf 3178785))) (node (node (lf 10805764245) (lf 1117009263874179100) (lf 10805764245) (lf 10805764245)) (node (lf 5033746499) (lf 1144046255204073530) (lf 5033746499) (lf 5033746499)) (node (lf 13134604257418382180388) (lf 7305658327697637818380) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3473751) (lf 7674737344151785357360) (lf 3473751) (lf 3473751))) (node (node (lf 1319057) (lf 9150539916047970631720) (lf 1319057) (lf 1319057)) (node (lf 50032947060803) (lf 8855491120846208843872) (lf 50032947060803) (lf 50032947060803)) (node (lf 140203907735787) (lf 7010456384819777716246) (lf 140203907735787) (lf 140203907735787)) (lf 3506559))) (node (node (node (lf 11074183301) (lf 17046683655) (lf 11074183301) (lf 11074183301)) (node (lf 129204361715875) (lf 1144042956669141036) (lf 129204361715875) (lf 129204361715875)) (node (lf 1080987069898653840) (lf 1044917586049024008) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 14093884496544902398014) (lf 7305658338692754096160) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2214731785) (lf 139647037456486) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 136355146301546) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698561690) (lf 1044953869933281288) (lf 14698561690) (lf 14698561690)) (node (lf 3309867) (lf 7969849215037097885734) (lf 3309867) (lf 3309867))) (node (node (lf 32437673631771) (lf 1144046255204073500) (lf 32437673631771) (lf 32437673631771)) (node (lf 5704884293) (lf 9371972922318135263308) (lf 5704884293) (lf 5704884293)) (node (lf 136905372803301) (lf 7453376395475658784780) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375461) (lf 7453376422963449479230) (lf 3375461) (lf 3375461))) (node (node (lf 12013887651) (lf 9150666016837537234984) (lf 12013887651) (lf 12013887651)) (node (lf 8634058123378647646346) (lf 1117024657037197414) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657386792662171728) (lf 7010528442413815775254) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 11275395112))) (node (node (node (lf 756683911430455428) (lf 1080963973643681803) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1433647) (lf 14227767354) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 7453223270889304653832) (lf 46734814781461) (lf 46734814781461)) (node (lf 3514795) (lf 7674737335355692335136) (lf 3514795) (lf 3514795))) (node (node (lf 7674638256168252833928) (lf 100059182366748) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 171531867439144) (lf 9371900852629469298742) (lf 171531867439144) (lf 171531867439144)) (node (lf 53332689952801) (lf 7969660049559096819724) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506491) (lf 909818390502785062) (lf 3506491) (lf 3506491))) (node (node (lf 15944730714125) (lf 11274764328) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276495052932) (lf 9150611997831264501844) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 109412288176133265261609002) (lf 7231817312605183361044) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3342703) (lf 1044946177378304068) (lf 3342703) (lf 3342703))) (node (node (lf 125355601207428) (lf 954863182198259756) (lf 125355601207428) (lf 125355601207428)) (node (lf 936861435992506508) (lf 936825696159399948) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974947) (lf 882787996645490710) (lf 974947) (lf 974947)) (lf 1116985075893731368)))) (node (node (node (node (lf 1597573) (lf 1105978) (lf 1597573) (lf 1597573)) (node (lf 3288670247) (lf 1080976068271767596) (lf 3288670247) (lf 3288670247)) (node (lf 16040714443) (lf 972891876573773904) (lf 16040714443) (lf 16040714443)) (node (lf 991351) (lf 6493992588950267789338) (lf 991351) (lf 991351))) (node (node (lf 112159850864778) (lf 1008922874092453972) (lf 112159850864778) (lf 112159850864778)) (node (lf 16040583343) (lf 14227914836) (lf 16040583343) (lf 16040583343)) (node (lf 6375923735) (lf 7674638242969750470664) (lf 6375923735) (lf 6375923735)) (node (lf 3162391) (lf 7453277329477995986980) (lf 3162391) (lf 3162391))) (node (node (lf 1243008891726479364) (lf 1144014369366392860) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 17114325167) (lf 1117009263874179130) (lf 17114325167) (lf 17114325167)) (node (lf 15369789603) (lf 6051252709085342334988) (lf 15369789603) (lf 15369789603)) (node (lf 3539277) (lf 8781541985277836836906) (lf 3539277) (lf 3539277))) (node (node (lf 10671579287) (lf 1080956277062320168) (lf 10671579287) (lf 10671579287)) (node (lf 5436399625) (lf 1117012562409209946) (lf 5436399625) (lf 5436399625)) (node (lf 1957999) (lf 7305703368091958116372) (lf 1957999) (lf 1957999)) (node (lf 3375485) (lf 936859779476357194) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1409392645) (lf 835595) (lf 1409392645) (lf 1409392645)) (node (lf 792726454291169416) (lf 1053965465221333036) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 123709085573325) (lf 5682263782215928414216) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712122584) (lf 891797394923503642) (lf 16712122584) (lf 16712122584))) (node (node (lf 1302663) (lf 123154362843232) (lf 1302663) (lf 1302663)) (node (lf 3959873587) (lf 136354475212896) (lf 3959873587) (lf 3959873587)) (node (lf 15101272277) (lf 7674737322161552801800) (lf 15101272277) (lf 15101272277)) (node (lf 3293473) (lf 7305676356389798494246) (lf 3293473) (lf 3293473))) (node (node (lf 14563942551) (lf 1117012562409111580) (lf 14563942551) (lf 14563942551)) (node (lf 14161584323) (lf 954875278034370636) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 7231889365801174908940) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440987) (lf 7969903263730184568880) (lf 3440987) (lf 3440987))) (node (node (lf 1335331) (lf 9150566937645734903848) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 9372063005305799114848) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203907735727) (lf 7010483406417541988374) (lf 140203907735727) (lf 140203907735727)) (lf 2953019403))) (node (node (node (lf 188423) (lf 918834388870463542) (lf 188423) (lf 188423)) (node (lf 128654337392778) (lf 12214288438) (lf 128654337392778) (lf 128654337392778)) (node (lf 5704933443) (lf 7453178234893030866952) (lf 5704933443) (lf 5704933443)) (node (lf 17114775742) (lf 7305676353091263610912) (lf 17114775742) (lf 17114775742))) (node (node (lf 5436088337) (lf 1144050653854679160) (lf 5436088337) (lf 5436088337)) (node (lf 105015642742935) (lf 139654620758136) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338139) (lf 5534689831825006821388) (lf 6510338139) (lf 6510338139)) (node (lf 3178801) (lf 7305793449980110340134) (lf 3178801) (lf 3178801))) (node (node (lf 50031738740763) (lf 92362869407784) (lf 50031738740763) (lf 50031738740763)) (node (lf 6778560517) (lf 9150639015030982262860) (lf 6778560517) (lf 6778560517)) (node (lf 136355549880548) (lf 7674755338759085572108) (lf 136355549880548) (lf 136355549880548)) (node (lf 3506533) (lf 7674755366246876266558) (lf 3506533) (lf 3506533))) (node (node (lf 55528357404707) (lf 475180) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535388921869) (lf 9372026982006338224234) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792527724592) (lf 7453277321781414592534) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 918826692289069096))) (node (node (node (lf 352267) (lf 119856096297018) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 835642) (lf 7449485359) (lf 7449485359)) (node (lf 12544308436063486509076) (lf 6494001586253917896712) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3260681) (lf 7969903254934091546656) (lf 3260681) (lf 3260681))) (node (node (lf 1812127763) (lf 119852807585820) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957909034) (lf 9150593966940080570422) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1585320401457250336) (lf 5682272791614206427148) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277119) (lf 936839988267057190) (lf 3277119) (lf 3277119))) (node (node (lf 1279038238836817932) (lf 123156577386536) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 6912794691) (lf 1117009263874326612) (lf 6912794691) (lf 6912794691)) (node (lf 131407411765419) (lf 7969687075554907602964) (lf 131407411765419) (lf 131407411765419)) (node (lf 3457393) (lf 1071964470836445252) (lf 3457393) (lf 3457393))) (node (node (lf 88859811084653856798556166) (lf 1053942375476805676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 792718204664676378) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 7674755344256643710998) (lf 811091) (lf 811091)) (lf 1138732)))) (node (node (node (node (lf 1204363) (lf 13690830859) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 1026937269984591916) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465229) (lf 1071971068376105040) (lf 5436465229) (lf 5436465229)) (node (lf 8523800631) (lf 7305658335394219212826) (lf 8523800631) (lf 8523800631))) (node (node (lf 647185) (lf 1053958870366240852) (lf 647185) (lf 647185)) (node (lf 11215841098488869093392) (lf 139652204838996) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 7231979435594699227144) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 1044939578160955428) (lf 3293463) (lf 3293463))) (node (node (lf 14295408773) (lf 1008918473160097820) (lf 14295408773) (lf 14295408773)) (node (lf 1564849) (lf 1144034160575987770) (lf 1564849) (lf 1564849)) (node (lf 1876069) (lf 7453205258689818394636) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 8781559999676346351658) (lf 3375445) (lf 3375445))) (node (node (lf 1318945) (lf 8265060171711282511912) (lf 1318945) (lf 1318945)) (node (lf 5973254153) (lf 9372063002007264231514) (lf 5973254153) (lf 5973254153)) (node (lf 62129856897103) (lf 7453367392674450538516) (lf 62129856897103) (lf 62129856897103)) (node (lf 3473789) (lf 127557308235856) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4630683653) (lf 15704612970) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 1080989262411497516) (lf 1400875) (lf 1400875)) (node (lf 123709085556881) (lf 7453151213295266594824) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007707) (lf 1044946174559731738) (lf 1007707) (lf 1007707))) (node (node (lf 1695903) (lf 1144037459715145824) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 131956697071716) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 8781541966586139164680) (lf 1794139) (lf 1794139)) (node (lf 3211559) (lf 1044928583178731558) (lf 3211559) (lf 3211559))) (node (node (lf 14563844233) (lf 1080987063388209180) (lf 14563844233) (lf 14563844233)) (node (lf 15235342531) (lf 8855419052257054507084) (lf 15235342531) (lf 15235342531)) (node (lf 127558718357668) (lf 7305703363693911605260) (lf 127558718357668) (lf 127558718357668)) (node (lf 3277151) (lf 972874282844225584) (lf 3277151) (lf 3277151))) (node (node (lf 6644129827) (lf 8634103139577201721384) (lf 6644129827) (lf 6644129827)) (node (lf 120410282221763) (lf 8855491123045232099428) (lf 120410282221763) (lf 120410282221763)) (node (lf 1144046262788374702) (lf 7010501420816051503126) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 1138716))) (node (node (node (lf 1237127) (lf 1008906381149601846) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 123157516910646) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586627) (lf 7305631303900850290696) (lf 6107586627) (lf 6107586627)) (node (lf 3195139) (lf 7453277327278972731424) (lf 3195139) (lf 3195139))) (node (node (lf 11879456909) (lf 918826688060915740) (lf 11879456909) (lf 11879456909)) (node (lf 855784546461073558) (lf 918834386387435574) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8523620447) (lf 6124985642184786214924) (lf 8523620447) (lf 8523620447)) (node (lf 3178809) (lf 7453376409769309945894) (lf 3178809) (lf 3178809))) (node (node (lf 85232590957989897410068490) (lf 1008898681950535720) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377182403) (lf 8265123246295321624660) (lf 125908377182403) (lf 125908377182403)) (node (lf 1117024664621449384) (lf 936825694615896076) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3457383) (lf 7453376426261984362564) (lf 3457383) (lf 3457383))) (node (node (lf 10773348921001831055364) (lf 15033172012) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12249124497688531386380) (lf 909801899371872264) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132506789224625) (lf 7453340372176197894166) (lf 132506789224625) (lf 132506789224625)) (lf 1026913083077722152))) (node (node (node (lf 1400971) (lf 131948912001035) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 17046683706) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 7453232278088559411208) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244301) (lf 6494001601647080685604) (lf 3244301) (lf 3244301))) (node (node (lf 10403094675) (lf 139646432804892) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124557991190806554) (lf 9371972910223507357750) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101264032) (lf 7674521151578461880332) (lf 15101264032) (lf 15101264032)) (node (lf 3457347) (lf 127554489663526) (lf 3457347) (lf 3457347))) (node (node (lf 2214846487) (lf 131952670539816) (lf 2214846487) (lf 2214846487)) (node (lf 5302181955) (lf 9371999948313946046548) (lf 5302181955) (lf 5302181955)) (node (lf 129207784521898) (lf 7231844334202947633172) (lf 129207784521898) (lf 129207784521898)) (node (lf 3424627) (lf 909835982688829510) (lf 3424627) (lf 3424627))) (node (node (lf 100616656707747) (lf 112155286781996) (lf 100616656707747) (lf 100616656707747)) (node (lf 7449747535) (lf 909815093511405600) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 1044949472826228758) (lf 2023635) (lf 2023635)) (lf 119856096297004))))) (node (node (node (node (node (lf 155659) (lf 128652189450284) (lf 155659) (lf 155659)) (node (lf 819747502366670982) (lf 131948912001068) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7449731143) (lf 936839990213214246) (lf 7449731143) (lf 7449731143)) (node (lf 135255098540210) (lf 7231844337501482516506) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 42334217805837) (lf 1026932874555457612) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 128656551526476) (lf 12819243183) (lf 12819243183)) (node (lf 118761551593620) (lf 7305676339897124077576) (lf 118761551593620) (lf 118761551593620)) (node (lf 3244303) (lf 747687704405524516) (lf 3244303) (lf 3244303))) (node (node (lf 14161207443) (lf 15301640220) (lf 14161207443) (lf 14161207443)) (node (lf 11732412989545260630046) (lf 9372062982216054931510) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913040483) (lf 6493947545257412608012) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 7305766430581369323562) (lf 3195211) (lf 3195211))) (node (node (lf 6375596059) (lf 819747498003709992) (lf 6375596059) (lf 6375596059)) (node (lf 13356253318) (lf 8855446081551400173658) (lf 13356253318) (lf 13356253318)) (node (lf 7315742765) (lf 7453223277486374420500) (lf 7315742765) (lf 7315742765)) (node (lf 3408249) (lf 1044949476047454278) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597603) (lf 14630871130) (lf 1597603) (lf 1597603)) (node (lf 97318121824393) (lf 1008926169741606956) (lf 97318121824393) (lf 97318121824393)) (node (lf 6510223437) (lf 5682227753418909384712) (lf 6510223437) (lf 6510223437)) (node (lf 16712130743) (lf 765696605356900378) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187975) (lf 1053962168901124186) (lf 1187975) (lf 1187975)) (node (lf 16174686383) (lf 131956025983066) (lf 16174686383) (lf 16174686383)) (node (lf 8120967257) (lf 7305793433487435923464) (lf 8120967257) (lf 8120967257)) (node (lf 3293467) (lf 7674737337554715590692) (lf 3293467) (lf 3293467))) (node (node (lf 12282159251) (lf 1026937269984591900) (lf 12282159251) (lf 12282159251)) (node (lf 1597507) (lf 1144039658134208570) (lf 1597507) (lf 1597507)) (node (lf 13134604257418382426148) (lf 1044925282898968588) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3359063) (lf 7453367408067613327408) (lf 3359063) (lf 3359063))) (node (node (lf 1319071) (lf 8043735271623384268840) (lf 1319071) (lf 1319071)) (node (lf 1477229061658411016) (lf 1080987063388258400) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 69826438291535) (lf 6051225692985136201750) (lf 69826438291535) (lf 69826438291535)) (node (lf 3408255) (lf 130857453863006) (lf 3408255) (lf 3408255)))) (node (node (node (lf 10000375941) (lf 16644104312) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 139646433280044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080978823360118928) (lf 7453160220494521352200) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 69826438225983) (lf 7305649331493499338784) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214731789) (lf 1080989264223535204) (lf 2214731789) (lf 2214731789)) (node (lf 3691307031) (lf 16643981414) (lf 3691307031) (lf 3691307031)) (node (lf 12765696388194831515674) (lf 936823495592640520) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195179) (lf 1044931881713664038) (lf 3195179) (lf 3195179))) (node (node (lf 118757994446984) (lf 1117021358502264860) (lf 118757994446984) (lf 118757994446984)) (node (lf 6778560579) (lf 1026932872072429644) (lf 6778560579) (lf 6778560579)) (node (lf 13208400242012121219110) (lf 7453367388276404027404) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473761) (lf 7305793463174249873470) (lf 3473761) (lf 3473761))) (node (node (lf 11476983971) (lf 8855491090059883266088) (lf 11476983971) (lf 11476983971)) (node (lf 8043708269824413548682) (lf 9372063007504822370404) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 7969741119849947774998) (lf 1974385) (lf 1974385)) (lf 136348770959388))) (node (node (node (lf 9731907717) (lf 100064618659894) (lf 9731907717) (lf 9731907717)) (node (lf 11068532859376786292748) (lf 136351656640566) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698569875) (lf 6493992579054663139336) (lf 14698569875) (lf 14698569875)) (node (lf 3326211) (lf 7453367399271520305184) (lf 3326211) (lf 3326211))) (node (node (lf 11879587985) (lf 1053934678895296540) (lf 11879587985) (lf 11879587985)) (node (lf 8120623145) (lf 954863183406465078) (lf 8120623145) (lf 8120623145)) (node (lf 105785658228184424664121374) (lf 7305577262904345001996) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391803) (lf 8781541983078813581350) (lf 3391803) (lf 3391803))) (node (node (lf 981871590588432522) (lf 1116985074618040360) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026937276964839618) (lf 1026937270118940756) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61030076604459) (lf 7453160227091591118868) (lf 61030076604459) (lf 61030076604459)) (node (lf 3260783) (lf 8781541999571487998020) (lf 3260783) (lf 3260783))) (node (node (lf 1026913085091496068) (lf 16643981356) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 112713566560397) (lf 891789699885613068) (lf 112713566560397) (lf 112713566560397)) (node (lf 974965) (lf 7305793441184017317910) (lf 974965) (lf 974965)) (lf 1080956278606266408)))) (node (node (node (node (lf 1138821) (lf 12214919222) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 1008918473160097836) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448519) (lf 936856482887630916) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 7969714100451206758426) (lf 2023543) (lf 2023543))) (node (node (lf 112709673787525) (lf 1144026464867303500) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040452267) (lf 119860995244116) (lf 16040452267) (lf 16040452267)) (node (lf 5973270551) (lf 7231916385199915925512) (lf 5973270551) (lf 5973270551)) (node (lf 3178773) (lf 7453250307880231714852) (lf 3178773) (lf 3178773))) (node (node (lf 1220629) (lf 16643981340) (lf 1220629) (lf 1220629)) (node (lf 12819292335) (lf 1080976068271767610) (lf 12819292335) (lf 12819292335)) (node (lf 6913024067) (lf 7674539165976971395084) (lf 6913024067) (lf 6913024067)) (node (lf 3391821) (lf 1044942877098541098) (lf 3391821) (lf 3391821))) (node (node (lf 10805829787) (lf 1026913080728567848) (lf 10805829787) (lf 10805829787)) (node (lf 5973270597) (lf 8855464095949909688410) (lf 5973270597) (lf 5973270597)) (node (lf 7315693645) (lf 8781397857995132813332) (lf 7315693645) (lf 7315693645)) (node (lf 3506553) (lf 1071965570348073030) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1409359877) (lf 15301640203) (lf 1409359877) (lf 1409359877)) (node (lf 128104984289445) (lf 1117012562409111596) (lf 128104984289445) (lf 128104984289445)) (node (lf 6510223377) (lf 7453115184498247565320) (lf 6510223377) (lf 6510223377)) (node (lf 1693419988264583256) (lf 7674728324857902694426) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302667) (lf 1144034161448697946) (lf 1302667) (lf 1302667)) (node (lf 16174686353) (lf 15033221216) (lf 16174686353) (lf 16174686353)) (node (lf 8120901717) (lf 882780300064096264) (lf 8120901717) (lf 8120901717)) (node (lf 3211553) (lf 127554355445796) (lf 3211553) (lf 3211553))) (node (node (lf 10134659209) (lf 1144030862041055260) (lf 10134659209) (lf 10134659209)) (node (lf 97322144410151951708749891) (lf 1144050653250650170) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 128108474425541) (lf 7453232280287582666764) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490135) (lf 891809489551409200) (lf 3490135) (lf 3490135))) (node (node (lf 15100813457) (lf 9371900844932887904296) (lf 15100813457) (lf 15100813457)) (node (lf 58829979623499) (lf 9371999954911015813216) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090831) (lf 7453178242589612261398) (lf 132507192090831) (lf 132507192090831)) (lf 3539327))) (node (node (node (lf 13221666949) (lf 17046757502) (lf 13221666949) (lf 13221666949)) (node (lf 95668988559498) (lf 1117024657037197356) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728595) (lf 8781325793804024987656) (lf 1728595) (lf 1728595)) (node (lf 140204310388927) (lf 7453232291282698944544) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3288473609) (lf 1080992562758418538) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841255) (lf 139653681234026) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698496154) (lf 127552476397576) (lf 14698496154) (lf 14698496154)) (node (lf 3391789) (lf 855775194974240806) (lf 3391789) (lf 3391789))) (node (node (lf 32437539397651) (lf 1144050653250650140) (lf 32437539397651) (lf 32437539397651)) (node (lf 6778626117) (lf 1080976068271980620) (lf 6778626117) (lf 6778626117)) (node (lf 132506789388457) (lf 7674737324360576057356) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391845) (lf 7674737351848366751806) (lf 3391845) (lf 3391845))) (node (node (lf 15235113123) (lf 9372026945722454507560) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478159274122) (lf 1144046255204073574) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792662171696) (lf 7453250300183650320406) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 11274616843))) (node (node (node (lf 1138699) (lf 1116992772206690358) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 14630469690) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486623812) (lf 7674584199774221926408) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3178761) (lf 891800693458386976) (lf 3178761) (lf 3178761))) (node (node (lf 1204243) (lf 3892674588) (lf 1204243) (lf 1204243)) (node (lf 20938948648) (lf 981884781170737206) (lf 20938948648) (lf 20938948648)) (node (lf 53332287299617) (lf 666609716973174796) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522875) (lf 1044946175365038118) (lf 3522875) (lf 3522875))) (node (node (lf 18143888187405) (lf 112161460944936) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670172895966150788) (lf 9371972926716181774420) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 109412288167125515646877738) (lf 7305604288900155785236) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375473) (lf 7969930296323065118788) (lf 3375473) (lf 3375473))) (node (node (lf 1368103) (lf 981884780365135916) (lf 1368103) (lf 1368103)) (node (lf 114362968260748) (lf 936825696562053132) (lf 114362968260748) (lf 114362968260748)) (node (lf 974931) (lf 7453376400973216923670) (lf 974931) (lf 974931)) (lf 1144006673658003496)))) (node (node (node (node (lf 1204359) (lf 475147) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 1117004865827602476) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714439) (lf 972891876976427088) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 7453223280784909303834) (lf 8121147447) (lf 8121147447))) (node (node (lf 112159649513604) (lf 1026937272333533268) (lf 112159649513604) (lf 112159649513604)) (node (lf 1450033) (lf 128657088397396) (lf 1450033) (lf 1450033)) (node (lf 12618104422856315781190) (lf 7969786148149640167432) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3211543) (lf 792723700679311396) (lf 3211543) (lf 3211543))) (node (node (lf 10182981046450943836164) (lf 119852807700508) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 17114325151) (lf 1026940568519524410) (lf 17114325151) (lf 17114325151)) (node (lf 15772442819) (lf 6125039685380314759180) (lf 15772442819) (lf 15772442819)) (node (lf 3408207) (lf 7674755355251759988778) (lf 3408207) (lf 3408207))) (node (node (lf 12819095707) (lf 1116985074618155048) (lf 12819095707) (lf 12819095707)) (node (lf 5973270537) (lf 1144034160576086106) (lf 5973270537) (lf 5973270537)) (node (lf 62129856929895) (lf 7453277320681902964756) (lf 62129856929895) (lf 62129856929895)) (node (lf 3391869) (lf 1071984268219891786) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2483134469) (lf 15704342535) (lf 2483134469) (lf 2483134469)) (node (lf 1044931881915957412) (lf 1080987063388209196) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 132505178595533) (lf 5903624711100845686792) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712007896) (lf 7674755346455666966554) (lf 16712007896) (lf 16712007896))) (node (node (lf 1433735) (lf 1080987064931844192) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 139653010145376) (lf 12282388643) (lf 12282388643)) (node (lf 16711885013) (lf 7969885227341442498568) (lf 16711885013) (lf 16711885013)) (node (lf 3195173) (lf 7453250308979743342630) (lf 3195173) (lf 3195173))) (node (node (lf 14563860617) (lf 1026943867054456860) (lf 14563860617) (lf 14563860617)) (node (lf 15235326147) (lf 8855392030659290234956) (lf 15235326147) (lf 15235326147)) (node (lf 127558718603460) (lf 7305676342096147333132) (lf 127558718603460) (lf 127558718603460)) (node (lf 3473755) (lf 909823888060923952) (lf 3473755) (lf 3473755))) (node (node (lf 2617548835) (lf 9371927866530652176424) (lf 2617548835) (lf 2617548835)) (node (lf 113813212455107) (lf 1053967664244637796) (lf 113813212455107) (lf 113813212455107)) (node (lf 140203773485263) (lf 7305631311597431685142) (lf 140203773485263) (lf 140203773485263)) (lf 9328492572))) (node (node (node (lf 319495) (lf 954863185621057590) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 112162400469046) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933395) (lf 693629115714191368) (lf 5704933395) (lf 5704933395)) (node (lf 17114710206) (lf 7453250305681208459296) (lf 17114710206) (lf 17114710206))) (node (node (lf 5436219409) (lf 11274616860) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322663) (lf 981884780365168694) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034767) (lf 5682263784414951669772) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211569) (lf 7453367402570055188518) (lf 3211569) (lf 3211569))) (node (node (lf 85231410240267290920763402) (lf 918826688060948520) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 9150666036628746534988) (lf 55531042086981) (lf 55531042086981)) (node (lf 131957033566376) (lf 7969903243938975268876) (lf 131957033566376) (lf 131957033566376)) (node (lf 3359079) (lf 909831584642318398) (lf 3359079) (lf 3359079))) (node (node (lf 55528357437477) (lf 13690830892) (lf 55528357437477) (lf 55528357437477)) (node (lf 42336231399437) (lf 9372063010803357253738) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192074449) (lf 792716004097916950) (lf 132507192074449) (lf 132507192074449)) (lf 954855489039663144))) (node (node (node (lf 614411) (lf 123154631229498) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 15704342586) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 7010510420318724866056) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293449) (lf 909815091967901728) (lf 3293449) (lf 3293449))) (node (node (lf 3422740499) (lf 123151745122332) (lf 3422740499) (lf 3422740499)) (node (lf 11585104751532957909018) (lf 9371954895824997842998) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401054597152) (lf 6272568601973985820684) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309887) (lf 1044949473899970598) (lf 3309887) (lf 3309887))) (node (node (lf 1279039888305586188) (lf 125355600674856) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 647239) (lf 1144030862041202772) (lf 647239) (lf 647239)) (node (lf 130857656139978) (lf 8781343814799604269076) (lf 130857656139978) (lf 130857656139978)) (node (lf 3482023) (lf 1071984267817238596) (lf 3482023) (lf 3482023))) (node (node (lf 88859811120685952419553286) (lf 1080963973643681836) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465227) (lf 909811794976522266) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 7969903249436533407766) (lf 679987) (lf 679987)) (lf 100064886702124)))) (node (node (node (node (lf 1335435) (lf 14228185172) (lf 1335435) (lf 1335435)) (node (lf 2751766537) (lf 1053958868151468076) (lf 2751766537) (lf 2751766537)) (node (lf 53331750412365) (lf 1071971068778758224) (lf 53331750412365) (lf 53331750412365)) (node (lf 974951) (lf 7453232287984164061210) (lf 974951) (lf 974951))) (node (node (lf 253963) (lf 1080980467862077524) (lf 253963) (lf 253963)) (node (lf 91882494582086001678942224) (lf 123159932829786) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6510288981) (lf 7305766411889671651336) (lf 6510288981) (lf 6510288981)) (node (lf 3162395) (lf 7305793448880598712356) (lf 3162395) (lf 3162395))) (node (node (lf 116558232961156) (lf 1026932871938015260) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564833) (lf 1026943867054456890) (lf 1564833) (lf 1564833)) (node (lf 59930162520133) (lf 7674566187574735667212) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391829) (lf 8781587021274110623786) (lf 3391829) (lf 3391829))) (node (node (lf 53328528777233) (lf 8412634124301227360296) (lf 53328528777233) (lf 53328528777233)) (node (lf 5973352457) (lf 1026943867188707424) (lf 5973352457) (lf 5973352457)) (node (lf 69826572574799) (lf 7453376399873705295892) (lf 69826572574799) (lf 69826572574799)) (node (lf 3506557) (lf 1071971067906211920) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9463472261) (lf 16107233392) (lf 9463472261) (lf 9463472261)) (node (lf 32438747504683) (lf 1117018059967332396) (lf 32438747504683) (lf 32438747504683)) (node (lf 132505178579089) (lf 1044916486537379848) (lf 132505178579089) (lf 132505178579089)) (node (lf 1007675) (lf 8781559990880253329434) (lf 1007675) (lf 1007675))) (node (node (lf 1695919) (lf 1144037459983581280) (lf 1695919) (lf 1695919)) (node (lf 3691405351) (lf 136354743648356) (lf 3691405351) (lf 3691405351)) (node (lf 52232909840411) (lf 7674755336560062316552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227943) (lf 7305703377987562766374) (lf 3227943) (lf 3227943))) (node (node (lf 14563942537) (lf 1144037459110920220) (lf 14563942537) (lf 14563942537)) (node (lf 14161633475) (lf 9150566957436944203852) (lf 14161633475) (lf 14161633475)) (node (lf 56631493189671) (lf 7453277316283856453644) (lf 56631493189671) (lf 56631493189671)) (node (lf 3318163) (lf 1044953872617635888) (lf 3318163) (lf 3318163))) (node (node (lf 11208532131) (lf 9371972902526925963304) (lf 11208532131) (lf 11208532131)) (node (lf 129206375243971) (lf 9150639028225121796196) (lf 129206375243971) (lf 129206375243971)) (node (lf 1080995317913600174) (lf 7453223278585886048278) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 100064886702108))) (node (node (node (lf 1368199) (lf 1008906381418037302) (lf 1368199) (lf 1368199)) (node (lf 59926403964965) (lf 125356540198966) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698586323) (lf 7453205256490795139080) (lf 14698586323) (lf 14698586323)) (node (lf 3227907) (lf 7305766425083811184672) (lf 3227907) (lf 3227907))) (node (node (lf 14026940557) (lf 954855485616750620) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974220161190) (lf 8855355989767643299894) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338079) (lf 6272559594774731063308) (lf 6510338079) (lf 6510338079)) (node (lf 3211577) (lf 7674737338654227218470) (lf 3211577) (lf 3211577))) (node (node (lf 120407194820755) (lf 1026913080728453160) (lf 120407194820755) (lf 120407194820755)) (node (lf 125908377247941) (lf 981901273845153876) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925227) (lf 972854491634925580) (lf 1925227) (lf 1925227)) (node (lf 3359083) (lf 7674737355146901635140) (lf 3359083) (lf 3359083))) (node (node (lf 125905424130211) (lf 15301640236) (lf 125905424130211) (lf 125905424130211)) (node (lf 12249124496039062568972) (lf 909801899774525448) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507124957392) (lf 7969849206241004863510) (lf 132507124957392) (lf 132507124957392)) (lf 1026913083346157608))) (node (node (node (lf 1663115) (lf 136348770959418) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 116561923440716) (lf 7449468967) (lf 7449468967)) (node (lf 118761551708356) (lf 7674593206973476683784) (lf 118761551708356) (lf 118761551708356)) (node (lf 3260685) (lf 7010510435711887654948) (lf 3260685) (lf 3260685))) (node (node (lf 12013707411) (lf 12214255644) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 1053942375477198902) (lf 1564735) (lf 1564735)) (node (lf 15101198496) (lf 675616916227932172) (lf 15101198496) (lf 15101198496)) (node (lf 3408201) (lf 1071984265803972646) (lf 3408201) (lf 3408201))) (node (node (lf 4228128799) (lf 136350717116456) (lf 4228128799) (lf 4228128799)) (node (lf 56630151012419) (lf 9372026969911710318676) (lf 56630151012419) (lf 56630151012419)) (node (lf 1071985919098699946) (lf 7305631310497920057364) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3473779) (lf 1044946177512521798) (lf 3473779) (lf 3473779))) (node (node (lf 100617059377319) (lf 119852807700524) (lf 100617059377319) (lf 100617059377319)) (node (lf 5302214727) (lf 909815093914058784) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 972859989193064470) (lf 2023603) (lf 2023603)) (lf 123154631229484))))))
set_option maxRecDepth 524288 in
private def p32046 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x445427046a380ea01e412581b9210a3a0a270c0f5030a033c02982f100ea09cc351815d1dda138c27090d906191a8e02986a2a24f428c6c55113a22a444a891c4f90895444e13e912318aa38a46d780cf042e444a891c27d00e6061489182f10376449612586c70f261bc486f51239e0609f40c28dcf1912414e10b9052a2431a9412550c18b5a195a352d0c10d49447e07484468def1cfc37b5053819e414a379c27d00ae061486f86f32085445e10a9116a23b3b2c7908ca11bba09c406782172237060c88cc2c720a51bce35f87830de5445e10c8c92a22b0b0c1628dc4a2270624829470b8df21c2a888c7910d3d443e0788122a21b0094008836ca217038c036c05b00d93f7e0218fdea213049c0865107837e079a84dd09b04953f2603e8fc8a20b035c1fd80a28d131a2405150d180ae4342881c0eb081e0302880c23300d9124e24984910ef143a602990e8a1ff017c1c450fd865a439a839d073014543ee13b9042a1f30dec5cb47078f261c1a87bc07d050603021e5c07f079543d606e90f2879f01fc1e749c39386271c2d189cea1e7017c14280c0a1e30b0c82150ef859a414a876c24b0012055a875d0910d9143a610b82a11fea410a859c053006206e4859824a8d1b1a3405150e78ace0ed2872c2570539438e34180a2a08b41140fa50d9a1b2028a3bdc7990ef617e2870c053042600c403250df85e20c1a86ed0910db141e6066821704e2414e02990790e7e1b0c0f98009000a414a83cc0530cee1a7483c5073a0e607da86dc6470615436634486f58ed21bd286bc5dd0561435627690d38146415e82b81a4a1a303d40c1807505e20b340ab86a3a18e1a6435150618016028c830865ca19f1cfc36650cd85121712865c18500e60c1c0ab86f70e7e1a9a864c1c103c51a1634280a2a127424c0d050c781ea048a122c2f10489431622c84d509891b9e3cc86e6a1871a6435850c18ed21b2a85fc49d09f942f602d804101c601b285dc2472173022485bc6cd0e7e1a0285ac07901ba421238dc1b10a0519a6334871aa1671b34005873f0cc542c632187870f321e5a336c66d0e4942be3d387338f321cca856c6990d911e263c58788a1571a2c05150a98e5e1d2c3d6471f8f321c7a7f9c6c51fe60a72326c61b09ba1932853c1970635429615a830105ed428e06d903e8f471e943d19024a1431044060509f81b241f284ec0570d121b0405185a703f1426e05190610d8d42663c886c4a12f06ec2a081f8a12b1e0c35f50938d6242463c18672a11b015c10b908c8dcb1e94372508f817a0c6a846c02f00c93f2e3c9867a8ef317e43218fcb0ef1422e32690898c863f2c3d150878a4e412e2fc904b0e9942160248090a10701d402b81bb20f6091c35e90818f261b1a839d0730d7d41fe02b907aa0fb01e401f80908cd3028c334868c8d0f1a1c051507b837607d283cc0650006048a7eec0431fb941de044829d0cf61b5e3c986d6a0eb01fc20680c0a0e341c405146998f061a62839c7830d0d41c634486db9fde048a332c6650db541be2d189e0a07f01e481f506d8dba1a563c88694a0d7015401880cd2083019405190410cdd41a63b486a4a09f413c35d50678306048a832c7910d75418e3c986a0a0c31e4c342505f80ea09bc069905aa0bb015c10a81f303421aec3c886aca0b7068482cc0a320af4104356416380f6058a82ac69b0ed21b02829c12300ca414634a904f8f2219ba826c1a1022a1abc348c7930d21412e3d2877883db01f40f650498cca1b0a823c7a70ec31e643b050458d86028c332868a83db0a3412941e583ca004c0f6416780f6059a821c1bb03e5059e0818166a0831e44341503f808e024281ec0a901560c6a81dc05f052206fc10247758b9e19ae3358774a07318443258fbd9f7a18ba81bc015004e078a81ac0451fa940ce07182b0a063106c1f5502f80f6059a816c4b1085a3ffa815c1c90396181a336c66d0f1d40a60358146a04f184c317417182a205c2812c611202d404680886e4a047187c80cc37b092d13d632184f520321e5a810c6270c69407e7f38028a03b1874326501b8e3e40663cc8742a02f18e4326477d8efa17e280ac43f0bc51c863c58720a027189432947318f4a1cc2808c7a50f09403e24b900d8e3a1c9e3d28726a017146c3035009855e0a9c060451b8046009428d5007851a093a802c35f07d5400e1e083eaa00318e432485cd0f461e943b74fff8c5e3ff6278844d8f121e2c3a24443888602b42264ffb8c1a1284228846e9ff3004401283689fef07041274ff58d763fce3c886d49fe30e4c65d4fef8ed21a6a7f6c0b3017200a27f5c60b0a5a3fa632187510f161e6a7f3c1c3038a181a1c1c06108260e0a7f2c06107153f8e08084689fc3189431a4fdf80b6038c116806c9fbb016c118806c9fb70a242e14fd180fe0ccc7e84fd9881e3f5e030833107093f5602d80e500d93f4e02d8fce9fa30f8c20683c69f9f103c1c14fcd8986190c3988fcb8f4a1e527e4c28f04a53f1e0e3824e9f8b1e1c3a7c7990e9d3f0e31e859304ca3f0632186d10eee1e727dfc63d075e131a7dec7851f771e943d14fb9897218d27dbc4a709462d827dac46108c600a27d9c9e50b0e2b2a7d8c1c70516082a7d7c63d09aa11642614fad894a109c7d4462f8c1218ba7d5c429085a2d0a7d4c37b0741) (ReplayFast.packedGroup 6 0x1e0613b90828efb18fc85247778c7240e23b6c63920391dae1cf8ff080cb014c032456f8c7615ba2b6c63b0ad915ae31d856a898718f426145298c1614a2295c60b0a55055e039815683e7015c0f9408d80e20232123c075048d0566039815882bb01cc0ae408980e202220adc07302b507e602b81f883eb015c0fa41f780ae07da091c05502450ec603b83b0876701dc1d9408b80e2022a239c60d08e511d6306847488e31834238424b80ea092a1dac0770769192631c864885eb18fc17a44c78c7a131a262c63d09890bf631f82fc85f718fc17d42f98c7e0be217bc63f05ed11be306846e8c9718e4325452d8c1614b2292c60b0a49149e30585268ed31e2c3be475b8f161d6a395c78b0e551d463c587508e971e643c0470f8f321c3a367c7990d9d197e3c1865e8d731e0c35c46938f061a4a382c79121c5196e3c8865a8df71e4438246ef8df61bba369c6fb0da51aae37d86aa8e931d2c3a447398e961ce2397c74b0e5d1c963a587248e271d2c38947038e961c0a354c74b0d510cbe3bb832e8ecb1ddc3b2475d8eee1d72388c7770e211c063bb87008ea71ddc3a9475f8f4a1d7a3abc7a50ead1be637c876c8e7f1cfc3b546e38e7e1b8a39ec7690e791b863b486e08d671da4359465d8f26197235bc7930d6d190e3d086428f2b1e7c32147818f2e190a3bfc7950c851c5e3ce86428dfb1e6c32145f98f0217e2333c77f0bf1102e38b840a865f1bf4197400b8cce002a331c66300151986330800a8cbf197c005465d8cba002a32dc65b00151386066805309c1401e178818504f20c1a7fbc05302f6033c10b802f02d213827e7c05721f53f1e07a805520cd3ec60bd911c9e43103c87f46c58c7a4312326c6390c991afe03e90068d7701f47fb469f80c23f3a1e3c07f078d025e03c80968407017c10143c980fe0f221e6c07f0799082e02f820a840f017c103420580be0812104c05f0411093e03e824e84a301f4128425380fa094a345c07d1f8d095603e825482570174095409380f2024a04ac0790129058603d816082cb01ec0b2438780c20e1a1c4c06107110e0e19c83828d0703947ee467b80be3ec21bec2952141028e1be80a30cf63b2a124c21701a605ec0dd807304e2015c0798169005e423433787910cb61a7c35d86c50016092488e467b864a3c240dd8e2b00e63c84138812d1b3219ec6a180c904b200d40b690ba8cf738ac0968d991e1206ec0398f2104e201e406d81331942033c846866f0f221b141238257210a3a6a210c11708aa1de2124c15920f6410c123850f08ba0bcc310825b0ef1028e1be90c721be1afc13980a30492387c62a8d0d1c4a382c10b807104b206ec123868b1fe509260c2824900ae10846448d391cae033c10b802d02d61382339c513068513868498064884301cc13982f10376092c210821720f910861398c5f218630ba124c07304e63adc63e8e4f1a5e0bc4067816b005a096427040a38492389469c812d1b2205b475b8c89042e033c02b818500e600bc139908d0cde19c433987910f261e0c341867b0db2028c04582a107a20fd42e38421223e3c5a124c27300ea092470f8c551a1a06ec067821704b21b6a124c075025a09cc0c282f1049206ec12586c90f064412892cc3d02da30ba124c0751a5e362c12c80f302da09243528156a1bf431c86f86bf9c523b04781807305e209f40dd86bea23b01cc079816902ad437e863837d21be322488e8324a243145c014511d9d6e085c067805704e601e406d812d1b220b0c846866f0f221aec0f981b7210a3a3a368c7770da1437e86f83248d7f092c36487830d7d43c635081a0a1bf01d413990c706fa437c0dd812d220a1e0c364824b05e231546b890ed209e43c2882c2730d7f1afc878c0570586445c82150ed819e423286fc0db04e6431c1be8c7d1c3e014c06782f1025a362c110802f00ca19bc3c886c50d45436606d809180f20242378c27d0d8f01cc0dd82f104961b1c3c986f1030a0b0c86f50c786fa04cc19250c3819209640b586cca17342e40b5816919d142e668e816d1b011b3603a82f104961b3439f86810d86000c0444ff384e63fca83ec6c90f061afc02b827321e13fce069829c8db73fcc12346d785861bca361c075030a0bc489081568d4f038483e46a180ea1acc35787690f261b2c35090ec8d171b5c36344e1a17209221bec4e106fa3b2c7908e2b1e12377407a818304e2015c163821520861b6c360437d86fa38a47608f031baa01cc0c282f104fa06ec166912486fb09cc84f86a7218e38946e78d3900e6061407a82cd06fa1a2c747469b830a415c86181a08d17010c16690570d361da4360910486fb032402b805b036e083c131803703e61b0c35d873f0f221a2c33186810daa028c005808d053e0c9c1be84211e223f3c78b50c784e601d40dd90c721b236ba863c1bb00ea015c13982cd223a0b340dd807500ae09cc17890c7049544766868259048e431e86386c88d4f09cc75b8e1f1b8a34bc03a818505e203d412c82490d9a1cfc353815702d605b472791138272362a882c05704e608540f981b5036e3a3c78d823103c5431e3c186bf218d4366178824b0d921e0c35f805704e64454863c2152085415e0c28057059a431a270c4e1223a38aa776d10509da415a1c2c017004a0e12270d1131d823adc63e8e1f1b8a)) (q (ReplayFast.packedGroup 6 0x1a7482481f3036e102c74746a7811a032471286a70d6e34e410a8c89005a0194338869104e2446c6e7812d1b2203cc0b681148d6f03240468e25042a1a9c5f542c985b20b443034119857e0b2435b869100ae06dc0ee81f50cba0464283834b0a821154333c32f0ccd2fae64486db21b12fa6288857c8db701cc02b802b008e012402580651b223a3c785867101e606dc34886b70cba04641a581dc8d4f03243538d39011a389409981391b9e364401a816d01e60b1c7e386970d220452340ce751e2e102e3418f1a84930b1c0edc1331b9d032604681bb03b609640648075042a1b6a0edc08d03b63434124840b0cc7060471d440b81a608540de8e17009201d484f8c55081635c481f80df1c6e368c1cf8e3d00ca38e401983951c5a3014719440b81a609c402b90ed0cde19d433b87050d66199404881a50542037c2128e368493076c6868e0b011a08543538c550cc6419c70b41db811a028c0ed8681042a06ec06990e717d62fa40bd90eb1ab630bc1248ce9009a33040988d57073e355420580331a8e0e5c7ec8d4c8817034c0bd839f037601d436d825b04e2015c032866f0ce219d433b906521321c14359866520fe092c0d282a1029e13ac2ce865d0e960dfc2054d5b842a43ac0dd80d321ce05ec0ce8043198204bc85c4cc1842a06ec06990e704e2015c82f81a107ea1ac435a90950cca41fc15085c70b3a356c14a84210b7d1a060ed808d213e330410b817b01a6198c34080471dda40fc05680df1ed20e7c6d1806500660e546f781311ed63f5c7bd4def9b7e37a46f78df9180a37da7b4cdf51ed204c47c94f69842e034c7fb806500660e5c7b48fd71ef13fde06986750d6606942758f949ddb085c1654da381a601d4138805721851a0610b866302f6034c03a827100ae3fdc6c380490122037c6d190c30d0133060698215037a31b4024807502f609c402b809101be32fc7768cc0a20743ec7e75101858e3f1a14fc25d053d43fe0798114811b387c0468eb6a1fb037c01580331dd63c9a6cfc6e50efd1a060568681072a3f5c6cf50e9804e0daa33ec67d0ced438e1fd8f369ceb0fec78c4781852a170a33ec665054110862be85110a3207aa0edc08d042a02340dd826f03b6033c21087811a3a0964016867c97fb0c9c1fa837f1fca35323c0c31f014510863c081db011a10841658db917fa037c7398131073e39d25ffc2bd02552ff63318e4900920242352c1570d4a092a210c78103b6198c724804917fe2ff4067808d0376015c13780751b0203cc876802f0cde19c483290990cb61a440f9907f048e092c287862104b60bcc210814d01221c1406f90df9ce60fec73b478183b602343c080a29b3b3f9c0f54c03882e3f5a3c0d0670cc6064c0dd826f059636fc0968d8721da19bc83281f3057a4364008812a8d03033c876806500663672331c0cf04de095c6014381a0ee1b220edc08d070203240ed8d1d185e04cc8754381811a06ec13781db0702347462f8259048e433c34090df1a3a42e48718d80870306ec02b826f00ea43a461782590f02091c867868121fa04b4623818301ea42ac1c083f519663f9419383310cc600e465450fd985e44948718c3ca1d304e487450fb8d821b8417450e9826643ac12c90e8a1d70b2c67d50e9837609bc12390cf0d020b2c6b38cfb006a05b404450e780ea06f436d82591a49438e01a808883b702340ed90a318be437e09790a483b7076c84f8c5ea18b16243a550a5859636e20edd09f187a076c8338c6c85970b1c7e790551f8d02360468e4f0596431485250c78e5e17e2862c20d04363a0c02180d302f609bc26b8d2f02d606843578fcb2102096485bc089000a091a26bc0d900d9122639884d709850b2e0468e4f01a6122463e82cb01a605ec0de8e83009242cc6c590b700663b5c04880df1b8a3ba2861c66f0cea19dc38286b30cca069421282a0a16f014c069826f00ea019433786750cee1c1435986650122069415080df084a3ba2859c17b02d200bc27050938a6a0792822c0df1dd70fa40494dc5873e0e547758eef1dba301623e853506620db2601c1b9006219f612390eb00c912260468e4f01a6427c165cd2f02d609641378075208a001436d429f806e06e404490b7048d06f603a8257216502368498d2f04b2032404690a50272362c0b680f3006a022433e86930229023669780c904b209bc0468d8b02da00d4822408d9a5e032412c8c05180609bc09c8c7d005a04b409d80651b8a3bac33786710cee425c84c8fcb0cca0b041658247011a0a7c24481bd0b161de285dd05100c942ce0dc86daa14b088463e509d866e0cd4303509780ca41447e35093a13e31f4110909320ce3a0a849d12703b709bc12b803b0372091c0ed86b90d9142368448648a11705b417250858f2a420e3a484f0a0fb03a4222507b82da04b46c850798e261e5283bd0951f9d41ce06f8090a0d73a3c833c04921b10c1e183824a85cb03cc36142dd85ba17fc17243078d961bd41834eed81ae3bb282ec0d320b91b6e13786da8d9b09e4366504580e241da821c057208940e602b9072a03b18e48454ff184fe42723d2c07521651e8613890e88f3f05f483546c384f21b0a122c07504891e7613982a08f3701dc873479980ee43f23cbc059212d1e4e0be910e8f230184880478b80c2440a3c1c17d20f1) (ReplayFast.packedGroup 6 0x1a5e85a8cfa8103023418e80808cc316dc32844ef858e048a244c3211c150cbe02d822d0f62030447382b10b5e15ea14fc00f00d9056e288853682af44046b340f98b5a15ea051c2111c91020601b8277037601d402b808d0102038c06e80e701d631546508c5f185e107465f82f102d61a84352824b02ae068c00190810cf21a1420f808a810300dc13b81bb00ea015c04680811c5631540518e0b02fe427c68680f91b5e056c16181a10d6a1ab435986f70e0a0c2c1fa86451fe238f471f85d91fb5056e0b7812f1ae103e684f8d0d0146382c0bf8bf917ee09dc0dd807500ae0b3407c8d71006a05bc3c980f10d2e1a747f786611f961a4484090490d1242dc045811703f209841a484550a1e0dfc197871681f30b3484f8d0d0146382c0bf827700ea015c02080f91c2e04f471c8e3d0d061e4471b8e3309de0fe486940f984ee06ec12e82470d92425433f8fce8147427c68680a3026636ba051c2cd0312028c09c8d70814709dc0dd807500ae00d407881230d2e1a747f7865d20921a2419381f907ea0dfc7f28e32810300dc13b81bb00ea015c04680a30d4e1074040829f17ba2f7c6508c5f05e21b0c36686a1049603e413081a30d96420483486850efe12240ad429f84ee0a7c3578fdf1d351abe0dd908b21a21e9409789828103020413b81bb02d642e462f8e6105e2092c364869920ae04bc6dc46a784ee06ec0ee86a719420bc484586af04951a9e13b829f0de23a6c02181330d4d302e14485d905611bc60dd908b21a204cc60541dd810209dc0dd816d0de2328489282f10496077436546f18de204e46cc4c0b8272359a353c6a71bb9260e6498d808f4b324c6dc46af8d9630f40eec6f503b91a9e165867f841a01b2270c2c31f9d028e0518036883b06140bd8e608147023413b81bb0146350c183c2f1030a0b0c18340a3a16a427c6368ca104221b5a01bc08d1c3e3adc01b8c7d014634bc33f89831c9e05ec3d28287018a00b4029807309c2068410686af0d66087c7e590631dde3a0c044808b083a1a2413d823f1de23ec42ec8d8b05621a9c0758ee8883b0f441fa841d1dd203ac2ee844693070234190867e8f4b05ac1908e4e8cff00dc63e80a31a5e031475b8e1f1d9609e4178867f0d46260c72746b9817e1112353c04d0736371476b46a38646023233fc0a31c3e34bc046816b0646393a0eed007025a445208cc5dd0895028e01b8c7d0146023485a821f1d05028e046803718fa387c08c8e4f03ba19fc01880a28cff05ec270415785e209e4888909902ae002412541dd81ba05a481f8d8a82af0bc40c281568233023401b8eb71c3e302c63e90b51d06037413c82f1224e1a8c36486b9006206e407987a503ba0d1c048804b1dad00de0468eb7023219fc6978e1f0d4e00dc7274c9384f20bc44c146a79a5e083475b81391b161a9c605c3211d951a9e84581b503723a0c02181e28cff0464106808d01c600fc03641199c3e3adc08c8e4f213e34bc04680378d4e031c0b5817b006e0974044867f0d6606825f5d115200d260e0bd90f08233023419081188d6f16bc06046a79fbe3a0a08cceb71c3e023476582f1213e34bc08c8e83045a04cc16e9115130504660dc908b2225028e85a8e82811b02347148f031d82028c08c8c93222e0b2c6ea831f1cba05ec35386811a7d1a9e35380df1e6642cc1cf8d9702623cd2353c079019a05ec039827700ae1a9c79990fd03b6019479d866f0d6e1c12353c0cd02f60664039827700ae42cc8718d97215603ec8248bff1f9d0df607d812a83b7066402e837c823302347608f0304ee38a40ed8e5d023208341088f391d2a010c3418f3300da036469f816b21c603540bd807300ae1c1434386ad0d32068c88084ef1baa04dc79a4119811a076c72e8ec11e0606ec714807300ae028c1658dd50232030c06380d51a7e3ccc01f812f1b2e03cc0b486a71e562fac01d81150d1e024c32d83e906523c9a353ce291cba365c0b480f31e0601cc20786a717d73a543418f388d4f06ec02b803b022a1a3c32d83271fc904667608e290596375472e817b00e609dc09781371b2e3cd40b48beb1a7e0a7c74a8c0b02321a9a605c1371e6a02b40728f3307320e4c7938fd71e551a9e353806c980b00847f24beb80b609dc02b807901b22fac38286ad034613ac79b4beb83320fd406082951e761ade2048f368d4f08c479c46938346022c7e586ae83b7023476080e103b608341088e950817010c03641db811a3c0c7608e29059604cc6ea41198082010c6cb8e9502da0a7a08ac03b0229032684e836c811b023406482151c4a028c0ed8e5702f60464644840b1a721a06016816b09c1102e02b827100e60854069817b08163c5c36d907288173c641fd90d48233395c71281191c4a395c069840b2202373c0bd816b03421ac4349816b025e364401a90fe857f367c17a411984e2102c8808dcf02f6034c0398057023204bc6c881690342417435681b70e0a1a0474741199a72036403c8271042a102c8808dcf0332016c0bd80d300e63024605805705fe0afc0978d9101e605a40d086b10d5e1ad4356909520c619943828fb1053a0a841fa82f50b1a030437582950da23c74134803b0231102e0bd80d30d2a1ab40d0816b0493427c69c41db811a032410a8e2504e21a9c06b80cf1e2e322412481db1f8e))) (q (q (ReplayFast.packedGroup 6 0x1c421583dc8693114c263432f851a429a194c07708061c12193c01103c50c36178830c860f0f2c1e7833307e50b960858db0859700fc04942618512176c20885be84930654081816083bb08bc86b4153858a048a08ac0e3008a04520a7c6071fce00a428981ea825f03f408bc18f02c1042e0b081630216132a062c2b1017e111a051c5192241026604c83fb080a3de204ccf9507f23df2046c33d0676181a040c07504f20bc484d4037811a00dc040809b0132028c64480cd018a395c69c906b0642084c0db8f090586045a051c09901021a8c72b80c704910266040808d0146033404c83231c15026604080a3018a033404d8037011a026468e812f0642350a097c219029d026604080c3207e02040518037011a04bc10c828700f2034406681bb0132026c06180570642360473980f3005e42940cc81db0f1639e4735854120fe1af432e83291cce012c775414da13a0da2097c0810146034406680370376026404d8057011a1a8c7308d811ce60bc4079802f04961b2484a865f216a0c9c724821320fe0dd434f8e6a8147020401b808d014631540978e2b213e34340638488825f3f7c70b82c30422440a051c08d063a028a08ac23300d9028e04080370146053408a826102a630bc0638c5e822b028c01b81bb0102026c08a80470186054c33f82cb025e37720a9c1bb01360bc412586cb0dea04bc5f5414d814600dc0dd8081013604e408ac3071941028e01b81bb0102026404d80c3011a028c0ee814d02a61b1c6cc8e6101e603547aa8fdf1d3600fc0dd80570076045434780930cb60fa41938f491fa60ca47a6415382a603cc36182619a86031c73041539b02031c674414d806e06ec04680810136028c0ee909f026605320a7c1bb02a505360a7814d019637747aa82cb04223d643418e9a83bb32841728c3c829b06ec868814c829f350c8688cfa8147053c0ee90b9216a09840b480a284c308446c341dd829e0774130832f026630ba197d0b502660844636426183760cbc84f8d4304c233ea197c1bb1942311c130c2f120ae42b4125414f84c206ec0a9814e84c309840ee909f0dae350a130c1bb1942054e17882c30702092a0a7cd9902d23982044c5b30ca10206040808d006e053c0448e250432054c69c83211cae05ec34041538432389406e86db012102260a780811c4a302401b808d052e3c2413e818504320b0c88d81a11b9e054c69c802d00ca19bc338911120ca3f2c0f9800904c202240ac8fc3011509860b5907b1cad054e13e82190586054c0d0c1b721c2413c0f9414f811a0c740a74157882e3f920a7c08d0102322401b814f042209820a7c081011a322401b8157011a020401b8e251e1206840a78e8f045a34e416180e30692395c0b5869b1b9e0cbc09488d88343020469c8037011a38941448f1d1e120b0c0c2827d00e6015c15183491cae05ac0d086b10d6a1ab484a86f70e0a07dc2d3830a869304cc09c82dd1b2205b446c42619fbe3a3a0abcf09029e054e85a8e8e829f0b0c13e81b7022f43ec0f94081806e02340408117029e054c6868219005a2fe45fb82ff04ee06ec032866f20ca42647e7824b048e0ad417b82611b3d054e10c814f02a60c843318e0a82a7037403c8287069209dc03a805720ca1c147e783f5058e068c6d7414f829e0c840c3817b1ced053e10c81530642055c075837f029e00b40178d5519d20e7c0988d56829f06ec13b8379049601d402b80650cde19d483287050d6641fc86f86810342053c5fe865a82af0a1c13b81570cde41947e782bd06fe066402b80750e0a0fd40d1841d803a04aa1bfc27721d61a041bf415780ca055c019802d1a8e3564117909282af4384032802d1a49054e1908219050e01e406e827700ae01d40a9866f0e0a0fd40d1869506fe0e2c85981568717037481f437fa23636e20d1c05d033203020a9c21901ba054a08bc081022e023401b81a31c560864686802d00ca19bc83284e0869319bc87090b51c2d068e715821901ba0b0c7e790490cee054e032802b0121045e040803704ee01d402b808d022e037407380eb083a054c6a18f55005a0864032866f0e0a0fec7ab4153883a09dc0dd82f1049608641bc4117810200dc10c8116829b33ec8458d66822f020401b8277037601d402b808d0d2e068c0c2841d06fe350c01680650cde19c484c8fcb0d22092c123814d02a60974096808b0cb63a6c6cc83d1064e045c23583491e9201441b785351eb10dfe0c2841d04ee06ec8518d9901e600bc032866f0ce24264348824b029a04548338e9a8347023401b80810d2e09dc0dd807500ae0dfc1bc824b0c7e0bc41798c0d1a8600b4032866f0ce219d483287051f961a443598fcf20fe0fd4310838b1b3204b4730816b0116068c1e884e9083e3d5422485dd1eb10e2e888845c86f309dc03a80570d92420484890950d0a019483f83f5006600b41bc8d471fae35321bfc08d006e020434b850f06fe3984859903f1b310dfe02e8277037601d402b90a31b3203cc01780650cde4194382865b20fe0fd4193837f07163d32287c277037601d402b82f104961b2484090b52122425434290e100ca41fc1fa803306f23a847eb8ea488bb03cc0b6865b02b2022c08b850f06fe11741a486668d2f09dc0dd86a11bba0bc412586c9212243840328dbf005a1a5a350c2772235) (ReplayFast.packedGroup 6 0x84007836900fa007c037888b0a9a154c42c888703ce1f5412187f680df02cc052807900de0084007807d00f63f942228369069a109c7178deb1e1a3d7c6a4818301ea015411f824106e60ddc042808320c10b9603f807b05ca1efc3de47f786a2075c74547bf8fee1efa409cd8109e51fde0a8885f0fee219431f807b0d8a135439c8bfb0f290b9601b8871083a02cc057807f004201ec3df881302a2215425986350c4a3f9443984e305ca390c2478e3490ab1efc3fb885510b718947dc485590e6054403c807d00f6138c7138d130486021c43488a510a9204e03f807b0f7b133c42d4037902610743fa80371d1e1ef44408826910706c40a14881856a182431f80b100f2007c03d81511112190c5f986ef11060bdc12c825d05860b146d48da7110236aa444c46b00fe01e42c985911cc23bac1f8835f11892206111820290b32224467888e806f1fd420e87bd006e21641218587056a2fcc0a88e1311212166304807900fa128c6b2403790b220ac3fa841d0f7a182431f807f00f201f403d8037113a2fa445288991102164404386430dde220c0a884cf112100de3fa841d0f7a182431f807f00f201ec01b8cf51112164c04386430dde220c2678e5c99eb185c3048ec110121d2c3c384af0c5d00de3fa841d0f7a229401b4883856a33d416282f6806f0ad430b86090c7e02c403f807900fa007c03d857b0afa1654300850509a2220c10580370b26021c78585ad0efe054473a88af1f76192a452c07f00fa2fa403c8021001e3b5a260c5950cad00de15a86090c7e01e403d803711123974404808719ea190c1628e48806f185c30480b100fe01e403e801f00f62fa42be8505041600dc4418593010e1bf43bc8f0b0ea2130444888a506ae1492441ce6111021de422988829e1733d41638d028bf317e4784c72508dd3bb639285f890b321643de4db38b26398242cc7f50c1218fc6d98eed10ca21643bf8e8f0e62216c781c1510d893bb620e87f50c1218fc77685910e961e1c30b8ef1894e18ba777c5fb0af93bb6775883d0c1201e403e84b11ac9231644c88c51d1e161c12188a502a22fca775c07f00fa2fa44184ee98b2a192a6d9c7f5083a36cc2568ee89acb18fc2c38d9f1ac93ba6304863f102620c430b859106f137463c3862e9b6712b4304863f1dd2190c377881300fa182403c8eeb1acb0ad412182bf05f60b1467b8dd102d605b46d9813b1ac93bae03f807d17d220f2774c07f00fa2fa472b4ed786da0fc2765cd7902d6336a760c07f00f210ec1f74e1380fe01ec2674d0780f201f403d8151010e384c68382571a09397672e87c49cc301fc03e85870b22398275ec3af09853ade22984709d1f01fc03d8eb69c2b0ebc7474e1380f201f403d8d011c26096470a4eb788be1342750c7171d3719ac2e64bf38c7e01f403d82fb17e6367a74ac58704860bec2b68e838eca1baa3bac7750e2d39e638b8e778ea6149273ac8af0602216a263c4c70ad939ce0f88ebc9ccf422432545d18e2e19ac2e84e6191122fa44434e5d82a2229a72bc7f50b0e20f2467c07f00fa03e2404c809119e163440348098b02161c40442bf8c7e0afa727c58b0f29392637782f690cb01fc03e85870b2221944344e3f88960fba71ec4d9098921965f488649c7719b42384d0f82de05a46874e398ed21ea271bc2970ba138ce03f807907dd38b633587169c571a9c2374e298c7a1d2a712c5ad0bc5387e304862f0f0e1d3c3a585f10a4d1076057841c9a4305b46904e178516071c1024e0ba0a2048a6fcc285037e088c10249a993520d3c4cd4df78bda17d424b4def8c72161c2d1874b0f4e371215fc58704860afa6eec1cd039e181a6eac1bf044a08126e7c07708021c126e3c27d031a1a1a6e2c6190c9536fe0c980c09b73105c1c44daf8bba103c2234da385061aea6cccd99193608647634d99842a088464247a38f461e126cbc66b0f19364685784c480171c2c0054d8b81d2036c6754d87897e0ec26c0c7490f2935c62b385a89acf01f414680c09ab703c407a8cd69aaf01440144d5584de06e412b82469a8f02fc0568d43840a004c03645cb8b960a8269fc195020604aa697c7390f5a1cdc3b285990ad617b4324409381ba024a692c44709fd347625c86369a1b06742794cc1858a371a650c5070a4d324e228849f08e132263ab874c98ab114462a4c7d8a0e421a636c4f318bf1d243d64c55893e193423887210f511176313845c988f03f40b04c3d8b32192a606c45f08fd302614786ba86e317f431a436786ce00541b84bfd8e2e19ac2ea4bf981be024a5fbc33306d12fae2a6838097bf153431b4bdd89b213ca4c1c45f0901236638f874f0a4a17d423747b188be12123d2c45f0f270d7c24246f189ba192236dc2370a220a4c2e246cd85561782134cfc104d11b2e38b87650add1b1e30085390a6e014419a83688d870aac2f246b587821342358c35f0a751abe23886a78e4a1e52352c5110aed1a8e1e084ca8d431aa43ca469b8e3e137434bc74309e11a4628a80288d1f10ac342c58b07b91a0628a8513005119fe22f84ca8ce3065c0b04667888213fa331c5b50181197e18f84fe8b4f133c2fe86550a1f065c08544c78eca1c5a244c10902c111762a68632883f0a3435d43e98a9e0e06288853886ff1dfc37282fa86f342c4317437580ee)) (q (ReplayFast.packedGroup 6 0x227a239c48f093a046442e842d08e51f6608c839b10f11ede2c887b68faf123c3e8810f0fb212743eb88c10fc2225a3ebc7d1021e04643f3801b001a0db4030805b0032200c44d889f06f6154c3eb81e70ff2075c74f839b18d5200e247849d06a211d4391871d0ea61c9c40188b188a2408a401c8030b22123c24e83510232016c2928df7072a32ba3ecc48f093a1f623f3c119091e1f44087849d085a1f6644988b106a211ce22884730e3a1c9c81188b48fa31f44247849d0232006c00687e706da15442a687d9085a217444f47d980c2017c02d87d9116a0dec6c482191875217645b88cb0fc31144811900d19251f4608c805d00b61f440a087e10232018402f801b001a0e541cd8ed506da154429a832310ba1f323f0c02f01a218b410c80650cea1b8417747d180ba016c0a088790232017c02e805b003600343f08cfd119a31043e88c428fc302e405b806100be016c00d800d1972320c657836d0aa2153429a85c318e2334410885410fc1233667e88cc8fa31f441b648cd80be016c40782c7058a0c7c63b48798232018402d838d19711f9e03087e7072a0e6c6cd47e780c2016c61d838d18711f462a887d10fce1f62435c06100b63e341ca8cce891f123c08c806100b6332c1ca8f888fcf153421687e690cf1144237448f82320e7c24747d18a9a1f44216886b03e2232a42ec06100be016c63d87dd9d02087475f47d190ba07c445a448f80c2017402d848e82331f74030805d00b60464247cccb1896123c65c41198fba18d43ee80b9014e189c312863702321f442a9844b119a21e443347d18fa21f841bd8db2823302e4053805f0432088477a81191d89218618d832490af3e342a08fa68fbb20cc030805f0fba0dec77147dd90ae218441988cd0a9a154c24e8cff0bba12dc3ee4cff80c20dec7c248cd817202dc053806100be112c2e18ef51f0a15047cf487980be017467f4857896e12746d3887910ae219a43cc8611b66127402f805d0c6636c411f837b119a0c0443c4db185fe0dec4668db1116936ce030805f00ba37cc1638ee29b63183c6d5d0171b53420c3d64da78c4e18ca64dc20f1935344e806846e90c3189425b86330ca21954689837710c135961bd8ee490af217469888568fbb006c006836d00b61f7444d88c10fc20d4410a8219191d1f761bd8d650fae1f74228835120460e84380872c9acb018402d821504323242430c31310c1352630f90c7204534c6228902309e234be393874090c334c4697885700c2016c00d800d196a08643e8855110c20db41a88f5e9a63018402f8edf1a5f0dec4334d1380be0174328837719ff3bd41638dfa86ef02e4053837699fb017c02e831305b933e6009820299eb09c48214c098c0218140e84bfb836e2fde13f81f497e73fb47f248d186660f1a462c17f20b522be3148652915312fc0ae48a7831203c40a9489d8682181a0fcc27703f12266027836a91230d94026853a910306cc440488f882a15c41a083c891171c5c3b2856a91131bb439c84c48e6f1d9439b4307860e0fba442c1511d29220621e84fe90e7017c102801f018121c63c3874f0a49217e2c7885e90d3142429248658c520c4c32a485f869e149242cc45f09f21334097898290ab064c6b348198b02136440c85f50bde15ac8238648903313642c08d2f0f812036308862e900f1624255880586a22362236c5f508da14aa3ffc51117d230242bb47fd87820fc23fdc5070b1e14941ed87130ea91f5629c853700a22fda3e4c593010e1f1638b871107c11f0626c84c2883b012c04b42e58ea21dca120c4b70c69020e1628e7e80df1c9c24c403790320b9403780370482020c25c86350ffe201c2af841d016602c40578625100a171418d880d0b460c046f282c71da5020e120841d016202bc03e808310aa1f1412184b90c6a189418d87c906021f02041c241083a02c4057807b0faa054425c86350c4a1ffc18d80830ff6090c27188d08ff701f403d8e190586388a3eac7fb0faa090c3fe88559f721ffe03f807d1ddd1ff603f807b099e229a3fdce1305fe39d43fbc6250ca91f56120841d016202bc03e87c110b60c6a3e0ceb3058e373201bc037109501be01b806f10951efe30687bd856a0c0415f47b783ae14b239dc4290b990dce283860b0ef102160428cfd07a633e2042c3d507ae37aa037c2e5083a02c4057801f00f6384c037862504160c6c0428083047e0c0473a81510f9108fe6f082c71d9d021604288a309ba22ba042c4d509c622fa037c635096e090470982e5083a01ec03787c1112a224426a8151010736c41638e2080df10741728e13047e18cc1208635093a11441b9806f010a020a037c60d0c7e135426e88af0ca2165403788a90b1a15fe2168ea080df15fc03f80790042003c2e3854d06da0fb4037457f816602941bbc5d708950dce31182b5083a02c405780a500f201f403d837306ee0b1c7108ebb058a090c12c825d1d9e39747628e870636233c11782b086ef1144306863f014a01fc03e807b093236c46e987290486096412e877b1cba375c6e085050afe08bc605437399fe0b1c69842418162007c105423f856a01ec3ff87b70ff61ff40a8845309aa13146d882c51c921cea07ac42b2109021603f80790042003c76b80b3014a01fc03c854d1c7d020e306863f1b6622141a68e2a80df) (ReplayFast.packedGroup 6 0x161c50b51699496164c5aa51678b02161c51b516589c61f9a8b1c4dd094e375a8b0c4e30c91457e7f381e2a2bb12c479a51398c7a44e28adc3410a6d45665e9858d149529365ea858d14992d4e2a8848e94930dec4664a1394262d4c2c98a48a2af0ccc1e64a138b1616345095155892e1cac39a5153893a120a8a8c459098521a67f48868a19b43342ef514f81ba178a847c0bf211d45362a78536a297109c2784fc59f8a18ba1bcc60906f145263b1875b0a89451e28a81df0a71451622f914380a2013424250478b46437c8238dc49eaf3d5c1285141a1860f327fecffd101944fe2c8874a9e133c243aa509ba13618ba7abc5151ead43ee32490fb09e144f6255835108dd44ce2069132a277168c30c8648a273114c715513792ee0b9c52f513581aa2312899c43b079544c624a8ceea25f189c16f512d8bfa1952895c54d091d44a63c6875d0a89449e0f8837b1d7d44960f88e88a243160c2c389dea23f184c530511d895a2aba88dc50d0b463da2348c53d0a720d8c34851198a9e1792866d0cd0bc93ef63a4872f0e4a186c22884dd1f79445e2fe8632a22b0b1424c4e2b8c1a38aa889c2ab0bc5444621d84fea21f189c8715105887613ea881c2ad054a0302837d06f13d143fe3128650a1fb154c24750fb883616542ef50f1883616542f150ef8092025a876c1b109f9227619f889ca1d715342ef50e782961332871c5530c65430e01380152185437e28685a30ad543562c3858513ad0f7e04383dea1a7105406050d18bfa1332863c0870f2a1c4c1ef50c386820ccc29d85370a9e078a85cc3690a753cce20684fe91b3236479950b7883613ea859c3c91ef710347bd46a7881a0f2223ac6a708e942c61ab8866a15f137440943398672104c1e450ad8c7614242c185279fd2149a445c63b0a12160c44550a58bae1942365c6cb105d428e254862ea1371e1c3998faea13310342255093815a0f3a7f9c5a31fe5422e30d84e32039421e1e7840d07e51136279844d0c5d41fe304860b157d41ee09784fc8d2f1ccc34b506b883613fa82fc7250ea9417631482dea0b70d04199853690332a3c40c8a96a0af0d1429b50538b361dda0b3c19502cd413e074844a9033206454e500d885a32fa7fbc7710b993fce2718ff29fe318642cd864890332a6440c8a9096f33fc45bc4ff386f63e3a7f8c59b16e13f2e13e8e18974f16642d18ba69f8716642d18b729f8316642d18ac48f83114c3e04fbd88de125c1c684f09f6318940444f9f85ce29727cac35111b21e1a7c9c4371ef710542f14e2f9c5e051a7b5c96d05ce29525bbc59716ed3da61bd85449eb3153429c456f8ed21d8c2b74f57838214ea7aac3511ff53d3620d83f29e9318243068a9a9e77166c6e24f39851e178a79bc36d07e53cd631c874b1e671e1c4064f278b022f0a78ec19d06491b2e30586ca9e330a3c2f04f1781fa047a786c30118a91b2e31d85830a121b2a785cbd30b122efa77ac6110c2e29a2777c63f0c7629da775cacd1daf25ec1738a629da718e431d8ace9d9f3b3c55d858115793b3e2c48583159502060c280808d27031c34948cd8c32233270cc21922311fee1a787fa81af035c2e54dc780ae371a186c2790619316e13890528f43033c3d048cb8c2a316a449c41b1125230646088ca9033166440c48a9830e22a26d7c0eb1b5d077607581dc82a706240a943758b160dd2122c27904891e76069879c8f37100c3cd479987fe1e623cbc27b0f2d1e460288e1889af038c3c8403f807e135a345c28b0d153b1602481ea9d7710ac2784eb38c721c5a749cfc104cd3a2e30a862e9cff0c4c4574e758ee2173a734c1d70b223282730c285041139760df82069c931624292486f85ba21ba613cc270c5d38fe30282e29c5f0df40a44e2781be0252711c2571fe538860db821103e507e60dd81f89c1f013408f4d21943e16345bc4c5b8946114424d4c5198b6348470748b78c3e185430d8bd091270e54628476b912633243b58ccc912722dc44942cb836e09f40f940d981b20b2a70ec05700b2387270cc22f0a6a07040f34de588be13326ebc6111f7a1922624c27d058640e23eec7dd042e31226e9c0cd00c9373628b83bf0aed235e46b88eb03ae241a2dec1bf041516ee2dd80bf0b7937062fd8601045240ac6d8c2850409366e02580909b0300547f24d138b1e14925fbc54117ed34461c68cc69a17114c2374c9b88a6326a349c0350d2533fe3c3871f1ff532fe6c084f699371c7c2374c7786f620ca630c4690c0d316e0b781691a2131467b2839b1f0d31261098e92988302d400b81608d2705bc3494c398a6e30de3008484986b316c630838d18b930c61c68c489853005c00684b5023d309e6cb85d28cd319a421948cd8b361512336c66d0c5d232e7b2839d1f1523061c883971ee522de1cb83951f3522d60dd90428343084c0d0489f99760e3c658489b997e0f5c61848979cca0e5473448939f0e0e7c7c548798a12160c293486b9936321242ec5070a49200e13e90ee8ff31fe4704816d1a351fe60b781691a151f9e30886488fc30f042bb43b1865a0ec23ecc11f02811f5e3eb8c37184a05ac61a47d78fae30a40b68c508faf05bc0b48c268fa30d442288d132045123e312863288e706740a04119891e12dc08c886b0fae15343e8810f02321f642398893085a)))) (q (q (q (ReplayFast.packedGroup 6 0x46405b9282903733f43d448158e3e1bfa05bc0b9016e0d341a8881b105a400c2a685be8f73135495046fb9052017402d84bb103e1bec0a247a9902a1ee4414884f09ba21bc427849d0f5121be02f805d25451ea632687a90f12409c4194815902a046442348158f7220544148017001a4a5425b811e902b1ee424e882900be017402d8141033a205446a929509e61d047dd864d05fe4a3c437481590524a7408c47b980ba016c0a28017001a047c62088ad023220a442384a70f72208c05a8017205e390c0a888149883117c620529f875215da808d01105ed4a6602e805b028a051c09784cc9b6720a46d984d52532208a6d9d29f00c2017c6d98c771dc5378622884969b6718a4407883300ba36cc2a082c71c02193c1618de09b6718a46d9880ea53f20a442784dd253e129c02f805d0f464a8e17f928f05ba203a950c4cd10454a7e41488470232189494ec4dd109d4a6e1628ec8a53317f4620529787223dc2456c82909ba22b294ac4dd11a9310662084cca527311c26652918dce0bd2947c05f00ba372616282c31b914a3608f8144a517180c2fd82e2a51332242a44e3b9c7618ba943c5ad0d494a1638f8866a507310c16384951da94a0661b853a81af09d406b430d830a0c3262dc2c718b547a62c191e8963b18e458e527f8c4e3ee2838c05520e1407e021901ea27f182c89f527d8c4a194414a87f6a4f711640a884c4a4f31c7c8cf5277809e0da293ac0e9214149ce0d9926aa4e3153c29c526f896a1202331c5b30cc549b61dc84caa4d70c5c18a80c0a4d312d4876526785460c923d1c7a31019499626c876ca4c701e403f83f0a4c323046664baf87061a7c1f54b99975e13545cc525f824e0b8a92ec2930bc1496e1af8536a4b30d8c8c852578a260d7429b52558a7a14e42898368a4a7180c2fd82e0a32f14443ea919695d701ac0764ae595ca2baa5c4c4e309ba2e22928c5152451493e26e9084a35b46b43e0524d809a078a925c971069a25ba924c63f14f92c7631e863f163948ae1ae84610909465e796922aa0f3109c8cb83db0be641e2923c593084e32fa918c07f246149161418252a487430c1e75241a1860f2291fc283051215e291ec283049d48ee12182f4a37702a48dd5239a40e480a906c5110a72483491bc0510a6d48d60e08254a37b180c0e191bca467065c817432780460c9a918c333005148be1998f7b078d48b61e68513066614ea915c6a50a22483c914c013004e42e2913c4010131489690989e6867f0cfc1e3522383324886083812a95cb12c457250cb84f2432a90fc2910409432e17890caa43b0a542e25211a422294a796c5110d4a15f40e0920e9e530f143524c95992a3ca41c88f2ca4373dec1e552038bca480c2f052198b2609aa90bc255241e1a9290ac2e3020e181a23ac60d08e9484e53d8243159948465eb8243165d483e2be85b1049d4836288857d219214e2900c2b72401482e90385e2a08b012c8225209947212ac5115207815602b42e2520594761354518520388221112900c2b9005147fe149820496bb13745ae48bd826a215416e48ad917a135445651fd88b2138c81151898c0a0b7a575d18915d547ee77a862e96bb138c5ae51f98576181a8fbc62b0c0d47d62138b5881ff03fc0808606a3e729a41738980a36713648d94081837602028f8c467099947be2c58378a3db11941e44deb9816404a434c35110d1379e22991ae988737ac62183951bcd0dc61b88480a3d70cc41c351e98a1215aa8f3c61506f147962cb8f68a3c70d3c53f51afa35e1dfa8f0c61b215219228efc75d0e59364630d84e308b2364432451dd86a21eda2e7c5970b9d476e21e8435018147660878480a19703cc86551d786b21212854d0a9093117de2fb84c4a39b01bc3c250ad8b22160c52546fb821e324a33cc6fb0cf1173e2c8860b0e961dfc85687710ebe173c12b91cc943f16442c18a1ea3ab1c9c3c251d38c3611642718d91202d46965d391a5176544562289114a3a31c0c3aa4c6d98da405a8e7c6c517354736284856c90d318ec43442e585ca17527fbc8071fed472e28686210b2e47260f885468e6f1cdc2b551c7804e11a28e2c08d1fc9470e30590aca383417c29651bf88520f6a8dec53700a2078a8ddc0bd088946e61bd8f8aa36f0a3c32b51b5817a1122818c3a9206143ee3a187a721f546ce34b84c2a3630a6c2e7481994fe2a3c54b83af103146be39884c48d3712ac34d8ffaa35b1cd43908d0aa1f7186c26e90faa35713747f851a9869a38aa8d3c5470edf1d5c3b751a58b2e2eaa8d1c6390c762f5a8d0c6150cda3fea8cfc34d1ff546761738972a33716543285199838245ba8cbc4ab069a109c23783db22e31c4439150d5a1aa45c44f151958026009c1b451938bde38aa71ec4531c7946462a781e10a79348669085810b0e28828c7c58d06f1463628a81df0a75462e216829b17f946262558af495cb12bc572518788a238aa5b1c4a5094212a45b151858c121d2a8c1c6c509aa1a5a8c0c41521fd45fe28685970ad945f631e863b154945ee30b911ea2f3185c1bc517789ba1354555517585fe0c928b9c297064945c62c98a86a10f421c1f8516f850609428b6c35f22d70ccc1e44a51896e18da526ca4d0b0e16045284a13942616142c38581142945668ac85870b02293a8b4d1690b0a) (ReplayFast.packedGroup 6 0x33ac9a180c301c630940738cd926b2337403a80ad015644c46739333040a082c106879f04f2338c167c2cf05ae47129acc17d04ee386299ac49526694d5e2af82509a8f351c7f2535580b6038c060510780a214d4883535381d633ac9a8c39b19c94d3e2768cee99eb4ad467341e982fe09cc382402b99c208840618dd3252a00ac0028cdb264214d467a8cdd037e08940f4534d82c2335a9a5c5d701d94d2603a82790d0d4d162af81bca6634d1495a9330a68310142009340a68f023434f534599d64d0e1fc83f726834c6c6735331a662339a6abd09d1aad4cee99d8ceea67f0b5466e533b80ee33c41c68ce5022a338499e932919b203541fc805903021c1499d533d84da09bc1388cdf19ba071c1158204a6774ca466c84ed0302035499cc6ad03494cde09b8ceca66b04ac66a5333815a4c42998c40519dd4cbe677849519a94cb61908ce2a657122c6775329872a0e4c612813f19d94c9e1ca8c24a64b0a3c20a85750792009c1284cf999f201b2991c32b260e339245ac07511694c860c08ceea5bb01d403b8cdf19d210346b34ff583ee40e4832800125b9035e107821719e2336c61280d70d0633aa06bc215072a309413f8541072633b409b8cd5058e035c7fa81f6a2d70f8c8b5531f881233ba98ec18d19dd4c6e1c18ce898b7316c66a53198d16337a98bcfdf0422336a662c08901810ab615685e501ca08ea656ccc5195a0e547b74cc5871a0e446624a198b22163c50c5315856a0afa914c2090b7a08ea1b7c027039648a41b753138ab2177a988c0271fc94c3e0789070a61b1024382530b80a20dba984c04f023d04360cb810ca60f01140364d7184f635c26e4ce89043e321211fcdc9047d4c160d484fca60748fc980c5b10bc14bfe2c7860b0e9532c61ca838d19614bf63ea8366a5f70c8c27f52e583620c92765d2f1016602c42e24d75a5ca195243dc63f0c7621ea44ac4a3094e2252628c451094611c23f2cc511ae91f7e3f292f10fbd380e1af926290eb18f431f88748e6f0ebc2c287370985222e305888a9af3021c1f04d6f8b8615ea6b4cecb1ad1345668a8e0302da35e2262c4590989345e0b68d168ff31fe46b752f9814a0a7a97bc07f00fa15f23e9c47d06d91f2e3f287cb04861f4a97ac027004a0aea61bc35f186e1ac2979c46509954bc603e807f17d11dd630487749b83385c6e08578a5df00fc0a052ed89da06040d252eb882a1e02974c35115354b9e1dd8576a5cb0c4c01b52e394b20b9c4b852e192ea2ab40eb89dca5bf05bc46b504ba096149296ec66f00c94b6e2838e78a5b3008c10552d78b6a178296ac2a503fe08e2969c24305f54b4630e86390602399a8e4c62123914b3e2d690fea59b213c73085e0a1d3004c87452cb808e025a964c4290ba93b1e1af847e85cb162410f822105ca14b246cc34d0b1e2362435cec710d631ca763cec7042e084c74c4ec79d12087476352c780a6033c1378688a5374a5410e929a915f1ee418988af064a06b43314fff8c2a13547ff50a98c3642a480b52c588a2186c32684dd093e42a2961c4b5090d4b060248bf8a01f219c228900ea57f0c0415a82f49d7b116475e52bd8b36186480052bb82de05a468151898bfa462295cc6550b754ade1478250a56b103c1c452b3a566084410d8ec6a5673a6410a8e88a56349ac32a52af8aa618da933c4fb01d213f2703c60d0e953466703816d02d23462703cd0902de381a6b7cd6f19cd35ae6b58cdc9b0b039434f8021002a0304036830f24cd35d66768d7502d636126bdcd6d02d635f26b7cd7f02d635ba6b5cd6b02d635ea956c1d7157d4aae52f81d713a54aa6021915ea54f16345fe529580624a52952c0230d7d4a8e23e8146a54337741274337866e0daa94ecddd0d7d4a6e86e829ca5331a640a95295843a019278ec2ff1e3945ae206916aa51f0ea4265528d82c2387e0088e1ea5070ad417b519785aa0c927fbc07500e6341271cc533107d06f66708cdb037a337a70fc02506d536ee0138025057642726d9c4b509f933f61618dba98ef0b1c94d4c41838e0a2c10148d59b8237e429d48ad88120ff4278486f881216aa427c2930411211e26a84f2907f01440f548338c16387c2f685eb0a4d20b630985a30c9120a630084cc904738e480b481f8a6e483c1f19196903718e4733480f8b2a1dda3f8cf7b0b5e15da3e6c5af0af11ee60d387a986220c9236dc75d0f5519b6155854f0bc111e61e284ca88d70aac2a785e50bc214e420886da86ef014491841cfa056081a08cc07d0516030205cc253049e073c2bb40b78a2215e205ac5ad0af1006e21685891fed00363d4801b103e003400cc4b71fc1003641484a50036207c40d880f0c4602e4053805f00b6211c17387cd016e003411c82ab0fe220fc225858d085a306c1bc400d894a18bc3c78749016a017c02e805b002e003400c8119028211e40b087b9205a20fc155854f03d608d208cc4a5016a005c0ce84f309aa208c0b0845f0f7102de41484a500ba016c0a3819d0c5e1e3c3a484f309aa208c22f9298803711ac3d4805d00b6005c006801b091e12ec946401b905211ac40d880f0c461ea46d9801b001a19b408c84d50ca2208c2ca8377016e0d141b68ffb0aa21c8c4198c770f9a1d7437dc1f10a9519b6414849f08d6211c33686fa816f018402f805d00b6)) (q (ReplayFast.packedGroup 6 0x33bc202830b82ae339a0fcc017003a05e406180d101821044675409d8206335c0c2818f19ba026c0778017003a008c0bc8cf303f2030c06880c119d6103c2068ce719de33a42a08647097e122c676809d0ece1c24437879902b3157c1288cde813b03446758cef081a33a425f809d20d21cf40ac84e7033e04d466c41f999e6040c66b8073013606140c78cdd00ae4c7c855873f2092009467781f90a820e1c67341f98c8e063c66e809b004621bc2af825119be07e415e810319ae063c66e809b0046094466f82c306150c361fe840726e90c2e0c2805700e60bc40fc8ad90d82425437a86870b4a0c320c7c30b19ce4b6416a8ce305b6040c66b8107002e00740bc818f018603440608ceb081a104467484d319e633bc32c84bf0c8e43e20c7c30b19ce01640818cd725b20b546718185020a041c16d8607057a01cc04d818f19e622ac67583f921561bdc011900719be15cc95b48ab8206335c96c82bd05aa338c1858ce7031e33cc00b801d02f249d420880c101d6465a0c7c059030a01cc04d8023080e42ac37b9007031d0c2e0818cd725b20b546718185020e0b6c15e8073013600940ab83831fca33cc67483f5081e33ac67784d30cb2034425f864711560c2c8555299a6ae0ed204dc02304da4a64105809b19ce4a641368023040a19dc670827319c60b5499750bb8062425a04dd2990142026c13680ef00464a6c15e92a519c60b5466a92ed19e609ec13a8cdf19c2368c66d820526ee083461280312176048a976c02502ad4a96012828126bd4a6e94c826d25b14a6666e827d19c609dc9528cdea263193c2b98606a14319442fd8576a0b3009c1c3505582f204aa70cc05500ae4cfc66a4dc787fa101c2018ceb19ce33a403f878a9ab733640618ce102fa0af414981791ab6048c7f78675252a336c6ea8cf09ab703bc0b08d5a91b701d4068821905863f3c84a8dc719dd1e7620b817905124d5400784d719e11c160e38ce68d930a24850469d99c613be068832119b2060482c92ec81a3034406a88da82f305e467380bd071105e60bc82cb99d6089e99381c7a262335409b936082f305e4678418f849e337a0bcc18f184a123466c81c719ba089c670827101a605e2113c0a9017608cc86b4179838e3374677934102f201cc0038cd7032a065c66a8ce3044e0b3482a81c719ba063c612868326c505e60c78c250d06336c0e38cdd00ae05e434490ab1fde412427782cb19a913be0e38cdd0332338c1618e208597063c612868319b6071c66e805702f2089c6ad819726da338a113c1c719ba05e4277418f838e33740c78ce30332065c66a8cd7044e3fbc880422799e2063c6718cef032e064c66c80cd0596339c1138cd700e6071c66e805702f219d48708cdb0d12071c66e80bb04e24a62165c6c9031f33c40e38cdd02f202f4054827d031e33540ca819119ae33bc66c8073019a1a7467085dd05961ab40d284e908950b2e0e38cdd00ae05e4165469d831e33540c88cd9019a065466b807319de33c40e38cdd02f202f405482170d3a0694274844b038e337413e805702f2171c2eb879d19e64c3436a469d831e33540c88cd9019a065466b807319de071c66e827d00ae05e435682cba6821c120c7c1c719ba0b3413e81790596063c66c80cd1c310b2e0e38cdd0d3a412410c81c719ba0b3467881790176200c16580cf19b64a660ee8ce0a1cb176c22546c9a532338a113c4012635071e0e382270d91388e05e80a90895089e1138d4381a6033c46dccd9091a3092113c8db0db242447118c251a86089c6734d43891a0a5c94c8324844f089c05e80bb2622082a46dc227038e350c46d8cdb0cf6337c13790e4a53306649974e23838e33c4114822519c2336c705c0cf252933e67eb8ce6844f071c11388db844a33c2113c1c719b6089c364cce10cef08a4678418f8322063c33b4227844e309401882bd1a86033c032866f0d2a1b243328ce28d9306640cb8677a6fe3352332c0cf04e64a6c12b9318844f071c24682270f51097e1c48ce6838f071c12f8c25025233e212fc25f038e064466c80cd00a633bc0cc8ce31a8605e405480bb00ca19dc84886650d92080c62081bf19be336c711934919c210241fd82b119e6176c67546c98252071a12fc0bb0062336c122c1bf0409071e9c280a9002601b466a81c71c1633520e3d38519b2064c671818f1ab6335c6a18be317ca06d40df81c719b6337c17888db02ee1aac321825f048a4a643644e0b9c1633cc9bd93849c1730940668179263e4e047058001000600c48388cdb04ea09ec6708da319bd382e6a19381019a05e49b98065000e382a9b9c0531a8605e40669381212e410466b8281032e338a67cc0a9017633e26a1d373041a02a405d8d42a6e702ec6128cf11baa4dca9c2c0bb04094e0e3238ceea7030af405d8208a6ff3f1c66b430b8dee0c2a9bec06d18494dee013815726c94de60cc812aa6ef089c6d8537599d61a7c6735373843e336a976c0d125d94dc61ca8ce6a6df3f5c9a8536d858a06dc108827d03e64dae36090951fde1a1c0038122a6d3089c1925365a262339a7e9d3651fa54d9e6018ce6a6cb0054036448d827e04cc6768cd5091a33ba9b1ce2119b54d86677848b19d94d7e0ab8cf2a6bb1aec66d535b82fa05fc9acccd505aa338a999c1b904ee084c0fa479f81d6) (ReplayFast.packedGroup 6 0xc2466a801702f22ffc14f8ce104e208846a1859508362f8c5f28fcf0f42425436c829d04b63a82184c2c70f050bc667082210156350c6ea85bf19b6157c0de867b1ab619949ac411999c2175c2088179023233b4184830b0182170c2df8fe105e10c2e676805b00c230941cb8ce68613350c1368295051e0a4c6718cdf19ba0b0c10a8fcf212a1b6414e825719b61a0c612839d072e4d9c67241198bae1044225844719c2350c0bc84f919de33649a081810232337402b821506120c2c14a828f19c6337c161907726910c2e2df830d01810c2602d805d05e7316c612411999c2350c0bc805f052621cc08c82250b7e08349a2429f82f233c420880eb05120c2c66e82610bae0bcc223844b09f233bc66c8181053e30941848cd500ba0554186d2f1114a12cc2aa430b845221ca14fd35504660a7a184c0cd0432200c18e8ce285e733c4179805b00ba0512179c4110bae3f6c7f0826102f20554178d2f10aa9092e86d8ce283f3122c09a8cec831f4cbc673418584524164102415d8ce2335a0acc1811b9d055607586c881af4cb466c409d892a339a040c575256d005e00b8cd501024d9204dc21919b902060128fe501020af400b8cd5004602fc10582c719b902061c28cef002e33541fa818b081e33ac06880ef0136104c674807720e1005e012809d19e60c2c00b809d19e60a24670829319ba085414a8ce3051e337c2708017013a33cc1498cdd00ae040c66b829519c60a3c66f82f103760a246708d43010202fc039809b01de009435e90952102418c343824b02ba0ffc2af80d6813b055435e8017013a33841428cdd050e338c1418cdf02b2339c161879682b3005c05f838482ab040c66b8017013a33841438ce30506337c178828519ba06ec04080bf013603bc012908120c6092c0ae855f0ace035e25e83cf19d1027600b80bf004a05640818cd7002e027466e829119c60a2c66f82f10102350c039809b01ae309402984070d121bd49c1830881af005c04e8cdd052212348b9409d802e02ac008809d041a085c9be409d804a0c3402b8d430102005c0818cd700e6026c01290ab2092027467180810206335c0398017017e00947f28ce70a82312204ec0bf051a337c0dd8bf702b1020608181f919ad005e012809d02b20614674815519e6035c00e801702f2027406080c30102338c0c78cdd00ae040c66b8073020e026c0128541080e0ecc66c817b215640e439f84e7057a157c2d58645063506160aa8cf301ae007400b8179013a0304061818f19ba015c0818cd700e6026c0118403030a19141798ce70a820ecc66c817b215622d439f8cdf26ae16aa1d9d3291b1506160c28ce705e702741c2418582aa33cc0c78cdd0a820eca0aac0d7003a005c0bc809d0182030c0408ce3031e337402b810319ae01cc08381050136009417983b50abe1014674818507f2181c2b9831b19be0af40dd8fcf0d7a425484087070d0e092c0aa85a4830b05e4040818519c510162b881850c0d0ed6179809d0102487467143b381ae007400b8179013a0304061808119c6063c66e810319ae026c1ff8cef00e6061c81c82bd06350bce06b801d002e05e404e80c101860204671818f19ba015c0818cd700e6041c082809b004a193c3038cef030e0bcc67484011b9e12fc34686d50e1616942df85c720120a8467040d7813a009406b81599fca339a06bc01d02f202740c78cdd02b233cc06b8ce126aa12420acc18f19ba0274678808119c6056466f83b30b8617142ec85d70aea33846758ce9042e4cec61243b3820a041c011913104a105660128103020a041c04e801d002e05e4060818f19ba0fe4061808119c6015c66b8073013603bc0c2860719de061c344868d20d21c2c0ac8ce905e715c427341858c9e0b6418d415997c62f9419684bf11520ed417985690aca124a04ec08119c6063c66e801d015a056404e8ce7076633cc0ed8184813b0564106818f19ba101404e8cdf07ea02b402b810319ae01cc04d8413082e33bc6748cf3030e12fc346870b0f364c8c248c219184905660c78cdd080a027466f810319ae041c2488ce70826105c67784d319d233cc0c384bf0ace05645524491831e3374202809d19be06ec1fa80570206335c039809b01de2f8c5f2870519e610546778ce9030e12fc19686890d1a410c834870b0a7e150c45483b505e612442b287788e0b0fd40818cd7013633bc2a08187116910160408ce3080a309406780cd19c20c8466c440581a233ac20787048767035c6708219262e309204ec10319ae02740fcc18719dd027604e8413081a339c0c2cceb072a0e4c99b8c24813b040c66b807301360fd40c78cdd00ae1a34385809d004609440accce907ea01cc04d80570d1a1c2c2af86a502b212fc677415987ea009400883b507660cac1e8836b19c902761fa8023082e10546738cef19d212fc19692988103063c66e80570206335c039809b01de008c0c2809d03f21014834808107ea105c20a868d19ce33bc674870b097e22a419682f102b20ed2040c09d03f2040c66b8073013606140c78cdd00ae009408383f90d1a1c2c202906901de008c677808119d212fc45482f119be09442d2c55f076a0cb4185408199ae0204273c4cd079d020602b855f0aea020466f4405804a02740818cd7030a01cc04d818f19ba015c0fc868907f3))) (q (q (ReplayFast.packedGroup 6 0x35a04fc09d0cca3092015c07b19ce0274612802b030a0bc2015c1b719c209c404e8c25042e01ec673801702f204ac99882bd00c2030c1c881f71fea33941ca9065013e33c46c5866f005633620dbc07b19ce018404e8c2501d60bc2068c061013a0a7c612407b80c202b404e8c2500f604d47eb92b526a603b203dc061013a01ec6c5814880f7018404e80d100f63382068c09d0836018414b81ad01d901ee073814880c3027461281b719d6018467781810316336466a8135073e33b2030c1b719d60274612935101a2339c19880d119ce3f9404e8c2500a601846a1807b19ba09c40688ce7082633a410b8cef1b9e1b540db8ceb082e172c67941b799ea0346998809d184a03441cb8ced2642336409a818f99aa062c67740d180f633741138ceb030a0184138809d184a085c6a1801702f2034409582bd1fe906162a08119823233ca068c06100f6337404e82f280f7027461280d119d64dc40688ceb00f602fc19e40d199e203447908ce681a301ec1458cdf00ea0a44671829319e609b40308d43013a30940298407030a0344674916b06660f8c2af80b706d64c7402890ab19b6433c6aa40d180f60a2c66f829319e601846a182970ace034410682250379034603d828b19be0a4c6798567030a01846a1829701a2441c0de4185813a309406bc39119c9034604e8221184901ee02f817900f633ac83a8ce901ae034467340d780f633ac02f8179081e0304010869e81a333bc03d8ceb00c202746128397023233b467980d10302062c66c813519a9034613a83ff00ee350c04e8c2500a6005c0bc90ab0dee125466a933505aa0af4125407b99e20c2c0308d43013a30940298dd519b633bc018821d07f601ec679905904ea082c184838319d201dc820407b82f2105c1d9406199c206dc030818519b9018604e8c25043201ec6758ce1036e018404e8c2502f2034466d818f19be06ec06b8ce900fe0304144828719e6338c1fe88da81af034466d818f19be338416581bb01ae01ec67581b700c20274612817907ee236c67182870fc603020ddc27700ea01ec6758ce1013a309402983f511b61a74677418f80f633ac6708cf1013a30943c8935081a301ec6758ce1036e0184165809d184a05e406840d780f633ac67081b700c20b2c678809d184a05e4106822f0452336c66e80d181a219bc832933317f6337c679841721ed034604e8c2501a2438203dcce102f233c40db840f080a337467885dd036e103c08c8cf302f2018487b8cdf04f60b2c03d818f056101ee0dd809d184a05e4106822f054607d466d878b20ca00c403d866f19ae374c36b80d6836f0b2c678809d184a339c0fc83b502321774679842519ba09fc0c781dd0562336c1068031036e07d41fc906519b219bc6e9418f8506337c1438ce3013a309400b817902c208640c7442583f233c40bc840584520a1443943f9813a30941cb844b09f233b21dac30b19d50e1604e849083f3339c04e8c2505e20b2c0fc80bf21ae33c20fcccf1013a3094106822f0452336c66e8031070a33cc5fd90650cde374c66c8cef092a07e21c2c09d184a0464178c39519d50b2e17882cb19cd0bc667882f119d636bc7ec838307e10bc604e8c2507360bc219ec09d26de3092165c33d19ba0ed4151838505950ed619e8cdd19e20ed42e385d90bba0a9c6798ceb04fe150467380d102f2371c04e8c2500a60e0c6748cef00ee13bc6718647031a1a3437c85a91ae2157c9228cde876b0cf466e8cf118160ac467980bf0a82339c7eb8ce507060ed467583f11b5d0ed604e839b18490ece0308c0501810e160bc811919e61504673840f180a1e2a19eccf104520a1419e90d719d50cf60c2830b844e339a0c2c2850309071e8158204813b0274678418f8dae335a04ec48d19b20c2c66a805502fa027467580d1031e0834119822b0462338466e8cdb267a0b1c71086c1212a41247f786b30db2048c19e82a1000e1094855418f813a33ac068848d19b20c2c66a817d00aa063c670933d038e339c1c18ce919de373c2769338838f0c2c997418f891a336497c809d19d603441858cd502fa0154071818f19e60ff47ef806d19b600540e38ce71a8e3374163827f26d638820c7c09d19d605e43ce830d19ce4cec674409d86163354677818f19c20e1404e418f823233cc1858cd5091a33640728cef08121a0c66d817d00aa016c0bc8d43267a063c1d9822b19ba0b1c710936d212a338c96e8686876703947e9418f8616063a1c2c40f1b02135a19ecd4303490c3620a828926a90c2e09b8ced06164cac673430b802e05e4095813719da123466c805b19de06041858ceb081e3612185c30b19c204541cc8ce486170c2c99e8297091a3364068801702f20c3467381a519de1ab41c1812b19d2373c70c8324861b0e4c99b430b891a4d3c66c41f983f23352184c18b031a4d620c2c18519e10bc68f58ce4853f0a7c33b8e60853f37e466d803101ce33640758ceb00a6030c9ad821f19e2019411490911c2e4d0c66f93490f3e4d6212dc5110a75068619e853a81d303a42eb84112245046614f8ce119e2175c208841b023202ac6c580e5184a0bc466e825b19be0c241388d43057a06849ae430999c233646128cdd0612335400b9054853b14d411a425b853e338420d8cf10232362c66c80e5184a10442eb82f119ba) (ReplayFast.packedGroup 6 0xde431785f110e103d62c580f48d6f0d4c2528ab08d6b0d4c558842d0d6a1eb48d58ac28d6b0d4c55884a52105095e2c582568d43188c1bd86fa8d33183435744b389661202343c3012039197e8e6862e8b3b05448d7435386a62b3c30d81b124d213f454b849d09722b3431787871da61a6470343a58b1a1bf21a9d0ed0d0e2b2c41c883d06a62b3425987f724fa43fc54b8595074a167432f8a87062e476a32fc58b233e3a6c391459d86a62b3432f87f6874b0d4c56687f70836197a1a9d0ed06a6106c27f861508361a1c565849d096a04fc54b84290c5e2a1c3c3871f1eaa3fec55d834507360e341f583f30706419c5ed853b1c0e141456185c905050d4e1a9886514c50d4e87683530b2a185c3438acb093a18bc3c6866b0d3217321a9c6170d0e2b2c31690ed093a20dc41d86510bf62b0c813878d0f0a1c043358727096a2a5c1bd8fa908a20e9424b88cb068a0d4c1a8818b157614dc2ad820d13c616342e685d504ea167406790408d331a1c344cacb0b1a278a343c6890d0e12e434c8a871da618dc2a68abb15861a7630585070b1e3fa442f46998d321a1e3438acc8d3312e488246878d0e1a3624e90ec8d0f1a245678ed30c121a1a344c83d10721a240d8890b150e2b0c41c883d09fe10e4220926b0cae4ad42eb89e3012a0dec0438d528d1310ec88888810356198c19185e28d0f20343c486870cee2a1a343c3d121aa1bf233ed05f0a4919de0d891108ccb12d488245f78a0e15122e5c1f11dc916ae25788d882bb05747c1414f93c616345658591157643543168839107a14f429b91bd206e0c9c30085fb203e053c024804d090a2a5c25783f3175e10ec25d92608b532e6c0a8894c8b4b16945e685a317a516962cc859b179515d65e88bd90b2e2f5a2b8c41121c9151e28685a30a8d159608584ce8ac719849584543820a0aea29fc5930e9514b62838ff10db6233227cc57d0aee0a3c2e144ef809e1f4a276c3271c1d13862288eed1925135e17082e30522071a25fc2910415124e31f82b50ef512463ad91c8891b14142f68ee90af1109630086b48827158c948440f893e42c2203c351069e2cda202c37b1f190fee25284d521090fe622f86a287ab160c434409b8a22027412d87fd0382012404d43b58c3e37dc2a442f78f4e1b9c39985f705ed0ece2658164870b32ac1ea8ca8867b02146f44337866e0cf44cf43418046009c8ca869106d90cf61a689a8866f0d444d4433181b60252185c04b01910c2631f874a85e716b473f42f182660b7216dc0cf0cfa374a169c40d078d0b3e2008d868597014c10b82712081034612180d0854b1bf42f88524853f4da416e428b835a40a2141c4a906f644a4813427d8ada3a0c17a42778a6e056c289908682e31a840b8408d811a0e1a139c42d084e2cf2137cb89176909b66e48219042231ca134cfc50a59098e013824f04aa0a3c6e640f9878203e212fc4ad06f1096628c809c84af10ac2e6424b86820f32113c54d17d601440ad42038b5a194a0fcc2a525ad07de2d886b683eb0d5c68941dd86c212120dec5ef0bd61aba0ddc58b2351017e03f805f0526434a003c0071a82349c12b8d3a836f13745c2418f970e13745cd41859fa213ea0c1c5fd0c0a0b820bcc37b0a950576656839b196d054e288855482471a9419b857681af017c06b41198b26431a073c593010e09a2068c58122fd029e2ca80b6813f090c95f409d878215f204dc0910156037c801825080f70fac83983f080c318f43068de68057180c2fd82de802f0a546df4007800e3c1412e8e98800f098c12c8e90800b0f945fc80150d4d000e2dd85c3082a15f2000c09d00060004030800519c203b413a8118800b00140688cdc800b000400b827d19c605740158cd5058e000413b8cdf00c209c46708005013a30940619097006600c46728cdb0f2233c2002c09d184a026c04e80051849000e03080e719c200ac66a9365000209cc671826f19be09c466e8061015a0b3c33d4001a6620274612800119ba000c002c20d0442087c6708cdb037e36c2001c003005633540c18cd7000e005c3384003800e000466e80050056335403080c3013a30940299041000600c48388cdb057a054a002c01700e60572000c0070002027c3374001870a0184061809d184a019403d80010009027e34a802b19aa005c880815c80f700ac0c74005870a018406180ad013a309402986872082425400281f506f6097a003c061015a0274612800719c203ac03d8cea800f029c04e8c25000e087410b818519b606fc66e400780c2030c04e8c2500a600ac66a8ce30312001c343869902463374166809e8247029c04e8c25024600c466d8153837e0184055820a824700ac66a8ce303120274612805300c2030c8208007814e338c0158cd500ea00040038cdf0246336c0e0818502f219bc34a8152830b0184055809d184a083410b820319b905e603080c3013a0194612412399c602746128007005633540c4806101860b1409140a7814e338a091c12320a24a52053c0a700e6335c00b817902c1027e015809f19a9035e0df8d56814f0184061809d184a014c0158cd503121a1c34c82bd013f005c0bc8fc7269901ee1cd8ce5072a33e2015c061014e029404e8c25002e05e4095807b19ce06dc670802b19ba0b5416d82d319c6027c66d81bf1aae)) (q (ReplayFast.packedGroup 6 0x17ec14682028cfb389c8a780948a3f0d5c33e44c38efe1e5489c87310e920d1426144938926147c6854d278046471a19fc5fd0cc20cfa68fc5b721fd34561b288910909011e04b841d008e1212689c097083a012412d450f8782143c26740a3801a028a053c23d014d33f62d6866c99f70f0435184cf08ce058267cc63d1f9933ae1ac847e985718bc6cb873a870b0e146154c2987223b62041c50d23c901760418cfd1b79016e2288698801b00340d8805d00b633ac614814099eb466c12b4ccb88a2124a109ceab1996084c77c4cf3843e08647434cf1872239b2677c3510a0e3d54676d05f1c9133ae02e805b0362051a674c4bd078d339e2cb814e99cb18f437e4ce38a0e39da466c50706f6392464488cc98cf08546334ce1858a0b0c6e54b8997123b422fcc4510bf131de63b8ddb0586370a66fc5810b2e173266ec7e119b718043514cc98946219a449c89319924a5c7c349878c26185c4c34cbb9c360b1c6d64cb18aee15f414792a09127224c6588cba98730d7c61c4bf98a0e2fe266cc0e1027e4c1c243473b8b161cea66bc515037e14e266acba104862c7a656ccad1ad105b666a816d02d6360a66ac00102d2347a498c93109c624fa65bca93069a2a0a656cd1502de05a46804bcba2ee2f2c54f4cab8ca20c6a654cf731f160e347cd4c739a9e3de41eb8f5e98b705448e94c499f6a1212612c607067b119c2328028810b021419e8cfb07b237d2080c1011c1d301628884f897ff11ec7f14bfb9c1e4c2429d4bf98ea61c043ae85290746084c2a44bf78c4e09025f2c5511b4d2f8e05e83c697b711042f14b2f8c7218fc5974bd9974613745e24b47a34a2eb259acb3506a22d1a5e5c4e3156d2efe2718ba4975f145c28c879c81070b1c0414b9b9eee3c3c2b38f6c97130b1c6f14b8783ae27a25c2c4a31539215e42b8efc805f00bc6e945a581d6112a2bac5a50ae92b3e21d85e507de0374566c3ef1b360faa565cacb1696164c51f4acb8b22163c50b4ac3a15a28fc2c38bbe9577176405b4ab189423fec40a83a0954b141c42f4a97894a116426a8d48950f0ae48844a778b2a1f82537c5ad0ca1278e2ad83809353154431946af8c7a18fc53744eb88a6054431f80610d5e13ac0b8497b895a3ada2f6c58f0bd9242e2c0814e91b7009400a811e91b30544229888991124a0a45bcff926111df66cf877c916b381c3a1860d069a109c255847509ee05bc3e248ab8912402c0b048a98c1a25c2438c589151121be33d820b052602da434c88f099520f60cb84889077144429c87d50ffd20e60829378906f04240b24803860219323b6c3010ed9125e30a845909aa18bc8ea84968fa7186c3118b068f43160c37d479f97122e723cec11b023a00a22a3c6190a8d1e6e2508fbc8f33100c6b846f18c361bc23cbc3bd25e51e462c492bc87ff01d496343b187fe0ec22b8c0eb0ae10c3603f830c8f1701e487a4783838a38e23b3c645116d1cf631688b68e1701c47fb47098c1a41e22fcc60d0bf11c1615c92148df7182479a45cf8c76173a37cc315236d1bd63048aa88313069c192405580aa062485546d78bfa38fa0aec15d195a0e5c1c9838f195505760ae86d7073a0e6465a46d79ebe0e7c653415d82ba3d8236ac5fb0c060232148c291041119f628384a30cf917b630486fd06f21d442f6885e898713c481884c28d6b184c8f7440fa3a23eb20fac507081e417c0fa4689888630621a9c4dd1b550a0e311837b0a0e07c42a4414f85062b3c1a98ab109ba053c35a8aca85073bbc1418689159a18941a98ab1029e2b2c00c8a970c1a1b2621686b7a3363a82344c3531562129c30a8eef06f20a0e344814f8daa2aec3648acd0a9a0a0c56786d714c618740a7859506a62ac435b86f10f5a3ef45288a968d930d4c55884b105062b3c36b8a6314ee0c0426e86c88daf0a0c56786d515761174566835315621374258814f0b2a0a0c6eb8ace829f0d4c5588283159e1b5455d8ac30c32053c2a68acd096218bc3c3871f0df2106c21385e3150e1b5c37a88d48df3053c1418acf0daa2aec2a68acd06a62ac425886f789ba3ff236bc14f05062b3c36a8abb158618642a68acd06a62ac4258862f0f0e1c7c3048f3521aa1b5c37ac34506be3fec54b46d7829e0d4c5588283159e1b5455d854d159a18242588f3521aa177436b83f3063a42d4015853a829f0a0c56786d515761b5c56186190cda0d4c5588ed3107220f42f085df1b4e0a9c56686d90dea0c9c37b8537029e1804340825f06f201348a98a968def1b5455d85df13c61b5c6d38acd0c120a0c20d835315622b3c769890b068a1f24543835f0d362a5a37ac97b0daa2aec29e903504d91b661028df90a2a14e236bca630daa2aec336897b158607c436b8acd0a9a43ac96692b51ac91b5e36a8abb0cda3b5a141c6d515760a0c87f8e7f0cda3baa141cac30c3e1adc2ca8db906f61b5c5668283204e17d43c687850eba1c9c2a5849b10ca0b1c53146d78daa2aec561854d0c4a438c6d3897b259a172c53146d58d6e3bbc4f186d7159a185436a46d79586187c56186d714c63bbc887897b0c16278c2c88fe91cd11b5e53b8ac30a0e182c1a98ab113c616443438acf0c4a438c4bd81f11cd21d343ab837b0a911a1e26e86868dab16441bc46c98f462b3a360c4d91b5519f633e88668d7b) (q (ReplayFast.packedGroup 6 0x198a032c27100c90e5e1cb8c7f072631ea1cbc397073e3b7a640cc81042a086464b4c81990208847614c4f989e0b1c1618dde989f330476642a199023b841ca8ef280cb033c10b82a121ba01921a1cdb9068530a66148c4e97373b5464248c191822e6c1c891289dab086477283951ded31e6110821f043239f2634cc6b18de0e346344c4f989e31fa275c60d09d5313e63c838d18f512566278cbd092a3342669c219185330a41cd83951da930a66148ede9987323c1c68c90834b03340d24c8d87360e446f848c1998632342b38cd2913f230444f40c581d60312894cf911efe159c7895103888605720c7d103031d448e6dc90fea243268c1d789b4a23b1d5c38e51098486288a883c42716ad063e5d984e3031d440e26a818e87ab182c1ea5101851216fa87cc35123823d5287bc60d0e2e1d4c1a885250bea38aa00dd19b003543d621490eb869a2ac2872c34d06f62ac261bcc3706be48ac8438049012202b406f83cf20090c6618c86290ca2159420a83c91a8243860128160837b06f41bc50db8c2a129c1bc4c2f896a30ba86bc2930ca5434e7018c370d62046c08e8680a18f0524241814503224882858c3011e750a963c387890e9e0a92249c71f092542b628685a32391425e2c3858113c942561bd8a94a123128c2538a90a113467c5084d839b06178a841ce0306c30d7c763918d06c142062138a88a0f7021c21483e0a0f310b466f50778b2e095a820c63b0b0e1d2a7ffc37b092d1f4e30a87d2892f129c24b4341803e0d021b7c1bf06dd2ffe2538ffe907b17fc41e4335866a2ffa790c5131e4120e61688838a01711848eb459d8c7e1672263c63b098d0a9630582a482e318fc0b843fb8c7a0fea6e0c0532081208e31c88228597033c16541bd8bce06f2384c34d0e111b66304915c850b0a1436c42db84420b6a1a0c013068107a606981e886df004c1b74a1b84523702285ca1b2411020e30f8082868f0d1c2858524943712bc2588a1a9aaf19fc1e480bd17e3311c6f2483d8c0a20f4266447b8c0e427423d927696130d441a78b08961b355c27f49198c7e18ec8058bf11232021c586507585ce29922e0c4490b812b6631f863b15b141a622c84e30b39418e7178199028d41660d68140a0ab04cc3f2505183620522655c411195503ee0a480fb028d170620885c0977f13745df4e058c2e184c57c4d6ba45208e268bcd6b2576345c7024e95856a3a52824c63f0c76264a0dbc4e3036d2bee88e8a9491cf23742c288e693eb0aac11d823924ba16f24f9cafb13e6160c4fa4afb8b0e164457d4d65a3763592821cd69243921a62fd8868a07307e410545a98b522cb241ec83d0ca940c61d790298486021c69c501f8556179490191bb0cda1044055831b1cf140562f9846e91d727744ed89d505ee23aa7c1c5331f05402e31f863b140921a630088690ca140260ab86509fef02dc5f485b7078d29167fb8a4489af180c26b429f853e0502803d0890de13fde2c0858d14852f5631c863b17a93fd60f081df00513f366a18fcc9fdf4a3c86f4fe9987a270c3254fd7861e0b725e4c0bb01520ac24e3c9650b0e271a522cbc90b0e2912224c0ab017e11227e9ce2b15393f363ce926e9f8b4bec2f24fbd835613fa7dac1a90281068e2208439034503b607681f69cf73e6c16e4d5f9abe390c0b58e7a9f37385c8ff85789f1b16bc4684e21862238827c1c4770c0d3c3e3018f0e9edb13345e54f61840a47fc15385e09e1f17ec7874f3580521a04790c35b0a6d1a4629e835b0d213c3e17182e119ae487a782cee907e53bb612484cc9dd73ba42f24c39a4ae0d7c61c85370a2a1e72774c43f086e030218cc62906313b6624e844f23b10c6618c865488e7114426e90a918aa31b4087812108e5324e5cf8c9316cd2c8e31f8b229daf407476b8bbf977e2e0a76bc4dd20393a6e09682dc9d23009c12740b9817215ea741c143028e01047ea4e79888a41f407583248e3712d438d4e7782824c1c2424e6d8f624a346f24e3f88be181a71cd2850f4d388609482dc9c370d84240847f06b21e721b0c4611a861e741b0848686170fac18583ee9c3344840a74df78352051a6fac3a90cfd379e22f8de69bd318e485742b98572497a6f3d1451b392c8e31d8b229bc70bfc13e42f78602499426c815105ed124e22984929bb70f142bb4dd786021b94941814b1bc9375625486fa8efb05443be4dcf847a1232101c203062a0c5c2d68dbf1989371e3058e789b87065c6f24dbf855e40526decdad06490be617f82f89b630aa415180c09b5f4ae43294c2f88be260c83d84cc91370c8432a4385870a0f6644d83d307b230ba6d6c313006e35a26cfc5bf0cad366e6aa82e29b2f4bd48e24d8b855e36126c3c5db0cad361633186569893037404a400d801a3122612c00d18490cf6006833c975f00345d7479d801a1e722b1c00d0ac5360e0069102868300341a041f7801a07da6c0c00d20e90dde006837682ab00340aa4017801a005a662c00d19891a060068680915f00344574d71801a4ac26b4c00d24d5359e00692729acb003493a4663801a198a6adc00d246122f600688bc9aaf00348ed4d55801a4802348c00d0d21215600688549a9300346b34d47801a4022060c00d018100a600680289a8700347da4d41899a47b426740f98b5a0f0407c87e10172) (ReplayFast.packedGroup 6 0x8f430a834516361a942ca8c2b1242250e30a862f06f21e1c50386e70e661ad49148151154d2486615862f0f0e1e34399870112420de249ec31f06462c6c11a86a501c2069c75e4921940e1ad449e8943084e24824a1cfa91285342e8ca91b706d123868848140835306a40d781f691bf238468588dea4bb25bc2c98950832305240a28191025548c677991ef017e0734001522b8c0a17fc2888cb11fee0f1c05f92a097570f043f084f91756104456651d186f62dca80ad0150e95283e12d8511232a3fe456f85b923a2093c76148f188ee47da35ac58d0b161ad44788f03141d48a617d82b514c9459e8b3893a82474654091520b822a482c983467d812a481c33e51f18bb2286a7e8c5d71fa21a925f1c16502c6008c5f14b39895e342a4abc58f0b22255a55dd23d1575288e59c808714452bf64df82e715f946d64e289af0a3e26924cfc95f0b26267a56fc0b70d4a093c05f88d0940f2b7c4fe858b140d41de05491b49f073e0c3d8465f8c2a197a32cc7712361095632c82549d7b4bc42db4cf58ab2178261bc4110cad2cde47489a3010e259a107c7dd18f6083c648495d91e6467c478432d92ae259412b895c80170cb400583b08b6f16e42db80c0961f0ad496949ab8ee233d24d3c0490125266e4d5899b1d7a269a510c2e713d9282e5058b370b262882505c58d0b16282a56fc5930b1a2c3a4fbc62103e24a24734499585f60d2411e83a917d1264e4fb859315bd26462288459124926360eb85268a13142428689ba931726544c68993132241dc4c54b018c46187c58047a58f4a30da86cc03f21b2052284ec593084e23da4adc0bb049d25564ae895b1e0625526cfc3c10ffd169e2d384ca945302f40b048f591ee3ebc47a4a17817602f418b8d9e941b427450b858b149d1ad63208a29145a1ad450651bd8df21aea793c5e3216a368c1f98051192d35fe51b91bc998710b41fd4c95992a35fc6614f0b9e16160c7934d838b5a233c7748d8282bf057c8f8521998c214ea90ac3630a75483e26583c9017a4a4a904cd6d128148061bd8b748f9b1f346ad51ef9e9602fc77951ed83fa07fc7a54ca98cf632a28f2c42d085224728edc57d0aee16e435d4d7b9fee0ccc5f44d199a3235ec00050d7841612fc86b4b298c7e18ec59451d7a14a13fa8eacfc903da194a0c9c1930ca9196612786bf0b7219628e8c015002616e42db824f078e15f28e7c163032e195284ec5930b1a2d5a615c63d0c7e22846158b0a98c342746304b1b96360f1a8e6c73d06f147260fb8578a38f0d341a8891e8447088c11285e0a21309246f24a19943244225f1cbe31ab5098e010836d24c5028e05182630051376e64b807d0146376c01451c58c1e0de28e0c41b20052c96508874a9407280c2c48591140d280e501858d164946f65d1858d1465439e351850f22590dce15a861d0c16190c1b986ef089e439c94151a58b260de28bfd20717b544265a6859314812e7631c863d173933c630592da986b0e0c33f4897986a225c1cd8cf083a314440e88ec29be7165466e4c038706300c2bb4ded817e082a625cded18960e446f94bc39786293c2c48a3ea133164c48f508d870643745bec02716f93f0e25b92ae9ecb37944684e239fbe45fa51bc5910b1228da1f8c3f307e2388c0728d809c9742641f84db59b6a0b1c7254ca9a47a08d25ccd1cf17652de61058236836f063c0db85971e762e6258acb7b22122c52578caf11f862de2618c6db1e7511b638b84751c561d4c2364b978a2e098e1318b96975702ac05685c296fb145c6ad4b7782ba08c41c74af196fe2ddc5be43938c7242320dbc1b717550e3e654838f1ee20e4c7b24a1d8c7218f45784399943a163c2c88a0a871f0e641c78f8696db30c46144b4b8be61bf2599d1a516962db250eca1d0b262cca8dbc3c5067a132a8d7c57d1bbe15da5a5c34d06a22d2a8d2c34f06a22ce28bfc23122bb01ac90151538c7244fa8a7c5070a4d44a697b81f7192d149e3058526a1bb3f940ab8383017e02e26add20f0aed048e6ad920f02452c6e2db8656963318f431f8b1a962f18f431f8b16914318f431f8b18912b2254450849f11753e9e74d82389e97093c0014e9b845e089474d8324972f0efc2be4a3d96d63adc5c74a158c7e2c9a508ca150b1a162c2c48a10942b285451e8593169128562c78591142906de0db84d5172d2eae0db8baa9e8f000c7674bc38b1a16445e1479f9f4e09be13784d50f3d2cc61a7835116613a1629a85588b4b35f42d24c6f98de087c10c8e8498ff1f5c10c8d1698df31bc1088c7e9d4f0e447534d7d817e02b415840f381e6413264ec0872431076e89089c8821b17942f0843f086e0a540ed810d0181227e44f9260991b3274646839107363d3a64ecf4b193a0e547a34d6d8ff21f5c1c88d19000235f40b58d6c9fd30e0c0ab86a49de7234427c4d7f87360e547924d7d9afa0e446bf4ca386a21a6a64fc0890795270e1d487fa93833fa44e1859b1381323664f838d194531161c18db90d491f363e683c69887310442780b698630b1c6218c8d18623112772c47f1c06350a76ac0a501620ac2647cc29042a334c6488c95071a323a761c25b1ab62fa2667cccf04323bf2688c2111905000e0018578995f32bc6888cb89bbf0a3c1274c978af215ec03f80a2873f013c1b641b38366)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x207e2eb881e88e7186c239504b8c16412a343c61b0d0d2a5e31e8a96a0bb0c4c82e4203919e080a602c0bf1809336609c8cd886a7186c1a9507b8b1e16444eb4e15835a0c9266acde5188e39b25c1d0e10d4d2d069708a3316822e0c5d08cd51c2941d6868865090e3163c438455d8aba001a2b6c7610ad91cde22c87368e77166c39d501593be14fc5414fad8962452a7cfc85d14431edc4f049659cd22882196c96512c2166c1964f8d81ca480a4cfc957133e46d44df499f8df6255e4ab899e913b4bd444e4f0f895e4682761c4af069a1f726edc595253d36be4338b7e98d71e743d84c4f8a2215f47c680b68fbb18243ee87870c5e17ac8c947dd8e3e4052107c7dd041e31aa5ccc86713b1272e06889ca8b5316a45cc44d78c02135a5f1ca130e95283e8f5915708310cce33f8983181a0ccc6ab49e386ba11fa3d4c1ab0f51024e2548092923b03fc5fd48e18a720a1401548b78a7614f446a802a82cb0b7415b82048127059443280930c123b4c39e862f0f0e43543a54563824608d2156c2ad24051116787853887d340d490542f1862636ba109c235232e0502049c4a90125048e1788324812711140b2809307d221945858b1d2399024e2b183810c5a096c091855b04260c8c23e88e102ca0bcc288835d06ca1cf43178787088a04542ec85770126286c5f18b1d07523f443998609189e1d2c6378c7f213a2472109c8e102ca0e04316825b0ab60bcc39e862f088a158c08a85d914361e1c3048bcb0426313a2b1c511070218b42ad87f102ca4bc447085630f72278a2b1c165070218b412d855b05e61cf42228fd10bc616544708345064a0bfc2b1444582ca0e04978825b0a22048c1b2835d1aaa11141f48e3f08be283c1148e21116d283e31491ed0f7222de266824902c20b74011830f116d11160918165070218b42ad8445063a176450d8f9e888b14441c0862d04b6048c1ae92f102ca0d946aa855b0fe238fc314860f11c20d143dc89e3064a111417f85e30b2a158e3bb862f0f1a1c045648a8d1f5a2ada091c25b024646541f492f102ca283c6ed82a91d8618a42b14ec38a2248fc7a54a0f87d2096c8ca8511141e47ba6edc25b1ff2465483a80451d86377c6ed50758246059412d851107d2465411a81ff10ca3d2a612c68b231122de61286291e95080610080028247096c45b88e11ff2465428892f107020594316855b1f36048c55d80450fe238844f184bb0291278e83e81ad13c5238693488e0a05705846f24f9fa2120b72779c5dd25f5278e0fb85e291c3144412d92f102ca278c1f488e093c7059431689e31a26144412d92f1070249447fc8d5b1576048c7bd804525ca0c3c18f86bf062202dc9a580c091c321948ca91ed11c247ba4f5c9dd156e027c538499393d6264a56bc63d0c7e2b5a37cc6f904a5377615a82fa96172c2c4f285931511237e46e834d11bd361e83a897c9a4b0e04316855a93d716342c589ea9a170c245364ca99f3e25d2627d25d061225b2615c5ad016d05962548164982f18fc86d416582ca305c4a882e713a5305e0b28c1718560b9c52a863f223e0de2615c96b0c2e0de431f896c982f49742c98be185ce295a5eac60916f30c245354b1b89622772585c58b0b1a275a222d1bb0a22096c1c087f11fa2175c2228de5016e02ac0b08023049d121e071930700da12d42434a0b9b0e13fa243c11d090d06ce0d581b2940f35a48604943a2f60de249ed17107bd05960b2854f08d60aac0fc914716f124be2588a9e82cb12a40b28a1312431854478ceef06f122865ea8a1306f11c3e18f86568b4f1c7c38786090e961bec2f9846f144a24bc83d8b3a83a310a45a241658a22096c60183e90c5a059431581d10b4e23c45b184bb23f61e1c3c4871f1ff2465422183450c1236ec15d83690c0e011422788a108de282c37e48f18a22117c71f86b501764a8400146b5891213322d3c3e902ca0744288825b0b4e46548f745a78a2212a431691fb0f0e1ccc77980bf000619ec05e862b0c2a2c7484792a108ee48846278379140e1ad44c941d182ca0fa412d851125e207448ca886f0b4e23867a58d0b0546011411a45a784b607448ca816507d214448f741d18c5a059431583e904b614440e8845f19620f0c2d389210b7202dc9758fdb064916e66ee929d247a0c922d3d02b10dd07462888ef3246223c40e881850d49074620884fa82cb12a412d816511c246547fc81d1016e376c0228ca883a30fa431692f104b60594470919510de169c22184bb1ff218542888c03068a16e431787870e3e0aec12781d1008a22841bc88671415169e68585a7036201141e184ff046a03ac69248e182ca0e0412d845f0cfe0f0c49e80b70cf62384490c323124208d409c8480927b19fc1e188e111eb069c47a4921864604fc11a48e19242238422f847d1dda051a490c23300d636f247ac1ad1d7905960b28a0e91432f846098395182d059612d835d1af619ec30a83e90c1249a449e862f0f0e1e24399892102ca228435283a911ea24742c991a519ca245e31f8916923b246c7d7891c914335ec37c824f00464de418b835d245644c475e84770515059612d8d7b0df2093c011835d1242185431787870e1e0594915823d0a220d146898b1b0d4a0ea44a1863d0c8218fc45091bf16152c6e327913108f611dc3f249219af6) (ReplayFast.packedGroup 6 0x68c22f834a892718b445685910f66142c3d988ad0b22124c432884d0f69124e3d988ad0b2221943da880d0f0e1c7c5f082ab0f7241ec67d84928f6b23e451247b3915a164458d88ad0f6621943da884d901a1e1c399859105d2213415588ef144e2804271927a91df184426e87a396f21e8a426c5910b12147451b8a031e0628b23dac591147628c424b837b148d1ece456851d08be219418184cd02c2311c3d88e1f06971a8c70c43038176388418881290f721a2c92982ab1e8d0ba647b88ef0f6a1ecc18141bd90662a74428884d13d20ba44888a7d0fba07640ea86df0c7e0d2c32e8111037922b625486fb1159250e52191ab146924be09d813520160b740c181ff03fa07745438fed018122b643288f0889b03ac0608439056109a654e898106a218545c38268860720343c787490f0a3eec308864d09ba1bc4181844d09e222b489a48f1956e305c53e45f78b2a17da476cfc1029d23ae01f840b01ca0fca3d0c72522790d660948fb486870d646e683bf06851af6022836c884307ac0e084208b0727144e589988a07117c93644939eaa287a1b9c317062a35a466285fb0fe1080e25485030c2e2c7c249820317c218bc3c38bd507f223c2101c5030c2e14741018eef1c320de2101cb1f06e600dc10185ad0bf636fc2bb83bb140d0dce281861706e6492447583788927140c249814f0b063bbc8bc44938a06185c249862f0f0e2c7c5f08bd50d7a0f041a2900319ea1ff2249c5030f42185c58f80f90d5e0de430b860b0b2218bc4ec89d513b6124c3c348eb8b2227a23d0c37314fa18fc54e89e90b2243da3bec5b725cd140e25485030f422b5c4a1450386e6140c531858315b2479a0d9c1b30649140e58f90e714d112b625a850286e723ac1b984ad11da1bec31c860b125e12c4482877d14e123ae47684ad06e6164447548ed9baa1e862c889d2895b49a44b287a1095a23b24c6c591131912b697184ad195123b61b989650f4220343c3863911da0b9c89f895091db1e3c3a487870e661c7c31c913f11d925963d08b1f25c619dc6c38589095e3e5440647bd8b2a342a3d0c7a121222c7c3d087bd093a44123d0c9650f42053a4c2c1511c7925961b989650c5a26145b1880c930b1e1c38f8639227e2ce24b2c037163e1ef4155843b0bc613ec2ca81a9093a45d43bb437386e61ef65f08dd486e725941b9860b130a0b9c7b589510f7a053a4c2c51d13e637524bdc1b109fd259628e83730c1625944bd814f1c32184432286390c860de437784b113d525ee1b989650a3a27cc308863906f212c452e496585562c7c322843b12f645fc56683b90bdb487497243738c722b944b282e71ed617b44a883010b220dca4b2cb1f15ca14743168acf1952184431c89d30b22097c4b287530f1a12a44064965963e0fe4573896513092b9658f864505563d4c5728fbd0b22184431c862d06f20fe45b14fbd93aa2c6c1808df39be61dda572cb1f0c8a0aac7a986110c7218b44e9859106f20fe45724f53806e10ec4bd8fbd035216c44304e839a6615046a94d8b9ea615047684b3993b22ce44ed4b9993b20d445cc4d67910235c248bc63d122d2f862c48be09a17444c9894cf58d4641cc3008013235d2f862c889e4835710ec8888e2503560c846c54bd58c161abc3a54b799e3a11324f7c09f14b925ee21d8fbd1d8236fc2f18acd0772351a476c8ed13e227b44f784ad12f638f40b48bdc959f0f042ac8ace96730d4459c4b1fa0f62c7c52b86170346074c5428ca10ea61e348514b1f8b1e068c0e984a9106520fe874883e95fb0ea411e857c942b18e450a473789c61cda490cdd5158117b64bc82e714c10a3605d828d2391068e490886503450a9631f8b1e8347024c15281a30bda29262588aac8bdb024c1528e050bda0de431f8a728bdb1824320862f202a1e1a152c4a9054a17ac30985ed150928ce3098ac4933f18fc53842a5a0f618bc3c382a5069e2f52490c1a31242267c0498a1901262e9460b8b26933f267c04989211505267e25481a30126248437d880d0b261e3c519874909ba452a490c4a9213a2a3492485ec8347068c432908891f30d4478748058a0e29222d5d09911f1147e5f0896e834749a40d180930a3e12a48bd8d870c5e1e1c50886090e9618fc53987870b120a94685835716f1147e934868d036213fc04981a30c5a155411b84470822103404981a30a3e284485089208b4f0d448f1451f94221bec77a862f0f0e2b4c28f85a71d860d3c5b7451f967620145a6423780d60aa411d41b385520a8c01b80c08347267c0d181b10366176c27f41b3806e06cc6b38324834708dc4cf81a3093a12d42d541a38362068c2ed8500834706c41928503006e0a540d18e82846f49a4155899f0b2a024c0d892e505fe0a5418d80a9012a4c1427f849d0bae1ddc11b8a190d16147c0038a40933f024c31690d1133e33d432b499fa4d24344049899e8b57024c2d586fb0a3e2bf24abc211066d16ae2d5895699eb0c7467a499f8b5612a44cf45ab85ce295c52c8a690b56297a868c2ab211241f432b5089836242fc934809321122b040498a190a3f2a34564851f1539422640687870e3e1bec1cc907b2112164c541509da0f61bea6b3c5b3006e36b46b38666a0fb2f6c2f184391b5927de28389f688f3117c23c4ee586be3b92675c46119d5)) (q (ReplayFast.packedGroup 6 0x3fac293850703cd103e6d38325081e08a415b912e92cb08a416e492f800647b435d823491f70bb48368fc6872338d4718839118ad23e67318e511c221bcc72c48f7831e35b48f28bfc917f18e431f8b20915f0aac91c86cc915b1d9c73340b9818207dc7bd80b8914f494c8f648a3a3123bb242ec3b90ac921366688eb11c0239147a180cf21751c1e05683bb086a2b32207c2a3063a08a40158f4a85e704d4170426986a21e7a0fec34f081e2a92076c0ed037a07f493f884a83fb03b405980a500fe01e4010800f0a3a09a488786270482112c1b683ed03f909a607681bd109503b6179927f01da06f41348a9b0cee147459987fd158e21743aa87251ff509a607682f310ca49fc0de851d17862cbc1348a9a892706c46d8849325c91a7679984ce84d30d4413442f3837a03b4179910f055622bc54d8b63165e2b1c87b859114720d4438345f38b1243da203c42d06a50bce0de80ed05e6101c8108627093a1a742f98ab28d3b1a74295c3510a551a76562869d0bef0d442fb469d86a21e7c56944078a3a12ec5b18555184214745e190f685e7219417943bd8c7e1b22179c60b152a2f845488a990d362a72174c639249d07f60de860b0a3a1ff41749021093a07f41a882f310ba1d543a88725169611ba179c51d037a0ba41a88627158a2abc00d8aaf0a3a06f43fe852b077907f628e81bd05d2189c3fe844306ce07f454a8a9114fe2a642168c0f0d3907f6305840703ce0bcc0fe86c916610bce179840685d3110c1b384bb05d11fd671c86f08bef0dec30f88670e461d742fb86508e0f1e7c56a45258e0e149234ac69520f11e8631c859b1d411e7e25587918c3217d61bd84dd201d17ce6778aae8a57162430587910dfa1c8438b87531c9217d489e446d88da17c42f98f090a551e462f885f319da44f2383c5f30f421d5234dc6390b36401a34ac76f01051576213869a884312ac22884dd20450ef6221851d06ce0ef431c8c0f23ea2eca1dec60b0e2e1bf43a9872110ba3fec5b943b19b5e2d8426e839285e70d441a78b31167610b426e879085d32ccc5b188751edd08de74f8ea3072a31a20fec63f1611079e28e834f166903b693480ec83bb04a46fb40ed837a03b40f382ab0f7222bc5fb851d05d207f40ee830f03fe158c0918fa683fb0aac3dc88af023a046c5fb8baf01461fc40fe823700d6048c6a49128846f028c0fe8c471bca2cbc1558239046a3a6c17f82370b2223ec5298a0918b628ba174c51d05561ee462388af17ee1ff46f287f485b300cc6e941f38aaa3e720f3c0ed037a083415e82ed0dba419436f870705b2079c4328bf70b7615d41e88bf7041a147415e855505d212f461a8f9107623e5c1de83b90f3a06d40fe8e211dfe36c40f982711e890b66076811b023a06f40f382f3172e028c6aa82d885e72fdc45182e883cf21940f342d983fa41720f3cbf7037a079a11bc8bf0469079e28e8bc3165e079a076c1bd0a3a03b411b82d900bf0aac3dc88af17ee017c0b181dd061e07fc17941dd9dd207749038d0a85e71ee48c48325090206b449741dd9dd203047c98acc80bf0aac3dc8bf708be1ec46f2867f03ba05841dc83e30046342c0f59207243a017c2b142d9855622bc34a4237837a2fdc28e80ed1e1621948d185550b7615d43cf87b1068a09a2076c1bd046e0aac3dc82f30d2a03b403581f70bc61b34774822b0d060c3c2b140ed85561ee467d8163109a03b40d6831f114e07dc2408223231103b615587b905e633ec0b1884d17ee1474192814101da0bfc09082d900921574210844f075209bc30588ad0b2233e455448a7835a0c7c49740ed8f720c940a0830f024e3ba40768f26909b1ee411a821303fa06b418f892f1c351a5628e87fd05561ee45fb8e6d0fe908de4328bf7037a08dc1fc82e8846f2fdc0de820d057a0bb436e86950a3a110c43a884d1cfe0c4c6dc85551f0e36947ad885f114e0d3c6fe8f71025220fc11b85b6909b110c0de851d10ea21342aa826f1f3921360de851d0ffa2132477c461068521d67d5910717611fd630587f5173a182c3bf87310d3a21d245fc1d30a4122b651c8a53094a42a2451cbaf175521de1bd8bd090eb2d0c58889231e062cfa42fc37b16a1148630587170ea6328456341e784d2079c30587170ea609a42908ca08feb1fd45d4484d8f620d1459782688a43148442f8a8a90672b548e98aa88ffb28448878aca8feb2e545a8842707f515760ee8d9c85d309bc56a8ad1156a2b1c216879084d3182c96d8ac683cf0d3c5a841bd84d202c40528079001e01f400f862d0a3a06f40f382e90fea068c76082b10ab91f0e43a84a710ee228c3e19069117d1ed63058c7c8f6747040a746c58df62ada134c51d05d206c40de81e5034609a42c88be10cca1b144f48313141622ba362c4a9101a1e1c38f8b9884d312a40de82e924d2219437d8268837b06f41748be10cee41ea285c1b125ca1ee4249c30f161906f617481b1217e219437d81bc86970f0480187fd235e004c83941bd85d249a410682bd03790ba631682e90696164443289e90a1620343c3871f0b222e620b4c1690d890d2e17490910696124c28e883325c2305c4ea434b8926147441992e103ae305c4b642e9915a164458d88ad0b220d2c43289e9101a0ba43c3873313b6277478189d48697124c456851d03ca) (ReplayFast.packedGroup 6 0x25dc0e884d70e0a058405c84cd0aca11947bd921d018236fc1e440b983da095c16a909f027a0fa4782921b168227cc6568927123e25048e3855c81471ee407686270482201c50a9021093a0c940ce8135027e059416e8183017e0a4c45584cd0712028c5608bbf01724b8450140b9977e386440940a3937e26f44dd8ff3136101a60178da70c4e028c191831d00d1028e076802f08ba189c1208a15221e40843dc81b705fe0c3c18f80b912ee074426b870502c2028c1d88cfb05c6385c90f85790026165408f8097056e24dc9708cac856f2b04403861b0c96399c3d6879b0731028e31380ed12ee074426b870504ae427c09e806705aa1b5c1718cb1056e0ea405189f3195a16ac493891f0e1224da16ad21f038f349c0e34257934a05040e388db1fc5074616a8137134906de8108627064a04d417984d71cf501a62ec8068805f21948108da70c4e00bc1208557074e3b4c0e882ff063a095c29d86010a2a135c90f8249026e13344d288a90722260430d877f203a399c7dd81b684af00bc0e8830f074e0bfc7698da72042155c0f38627048212741a2852f0e0a058412b84cd089e0e2c52683f11c561d2c4d78af116fe1964512440f92d2160c4e7438b868a0fc41c58d21148a11bc30c871d1f76371479d901709ba2d1a1f8c60d029e2a4454c869515290e2e7698e2b0c362bc473342579b4e40842ab852f068a3b4c3138241093a31841c5842483a30e9c6d390210aae079c31381d107620b8416f8257026a23548cb43b18c0a1ad212bcda72042155c29783451da6189c120849d05c20b7c303813503de465c227829704ae29347e942578762095c6908a4508de1c8c38e875d1f76151c1f8879f17590fc62c68942876316ec3068af11522137461142579da6095c71587950c362bc439283b084af3b4c715874b15e239d20e8c3a71da6369c810855703ce189c120849d09d60c9414b88b71afa16941a285631426103c1f88be30efe1dc439885a904ae2ff489c827303a1158e1c583070f160b7a275c627048240841d38ed31b4e155c24e813509ae0b8429d838b068a1096509840f07e22f8c3bf87710e6216a48c3825795e22cec12b8b64881f183440c43f18f2a1c9443383b78c362bc45ae8392874f369c2ab86270482096c288839f061e3d2c38282b7232a2eac90c439f9b4e40842ab85110c4e084c09a82f31cf50e464e3858d0b02258a1c5c35b06c63552109cda70c4e0c946be8fdb00d3286c4f591890b7100be810849d0c4e18b4076820d17ca2854120880700d21ff459287950f4e1c941c58425005e043c09888db19260e7c17f84eb241e113c34c8b6f15e23712017c20d17ca18b43fe80ed0c4e0904403838b084a28543ca87252042369c01782ff06220c74109822b026e0b8c36b86b5053e2d348cf8b6e853f186c76b402f8c5a083415e82ed0dc219d436e90650c4e09045f29021093a369c14f802e8717189c1208be5204212740768563081e0bfc188831d0716084c11a810f188e47b441484ea87170c3c8108da70c4e08ac09b86d725164a74001406981da2f943138241100e28541069021093a369c1c88ecf0f2a1c94212838b00d2043c098813d19260e7c17f8311063a311c11a84cd03de113c34c8b6f16d2272c5b5439f9b4e259419240698f2e0a7c187831d00d2084a14fc325053e08a4451438b841a2f941c88ecf084a18b415e82ed0dc219d436e906501da189c1208807204212746d383a7021e236c275839f05fe421c1c58324874f03b44038a151d9e1e54381802f061e0c4418e821300c601ac84f83f100d203041a283b7074e106c566402f9d9e03b4403820d057a0c9414f82290466491412486f3179623e40178c8b1f9e320a379ca150f2a1c942dd84eb192628f437985970b362f02212c0ed0c4e09044038a15057a408424e819d034e0c8c18f8135027e0b840c186b5106e2f2c2dd884d10262e945d38ba08723189c1208be5041a408415e8b9721ba158c207830f06220c740348213125e04c41cf8391188e10921c8c62d02c62f2c62588fb072113ae50a877f0f2a3eec3928c93147a3cec4a08b27174a2e442758b6e80d301a484f836d07e1158e191831f026a229c2b148078c1a2a4a379cd8f1b261bcc6bb47af88760c1a290c2151e81079e5e487b883af07dc2ef41bd8f5e1932076c1e701da06f44bf886513ce2b540eb863913ce1644290457b8fc20f0430085fb0b7215ea0f3d27f03cd1bfe697849885cb0d4440386ff05ca0e9a236c60b08d925862c890f8925325cc0eb89da8a47392c22141e790ca03b429186270482079c494859113b924a687c8a9083cf189c0f3859113d21644494835112b31e7c4f049298b2209044ec41e78c4e09040f386391251079e8108627048212740f34929a1f22a720f3c60b2386079c2938feb0f2a141428383450e7243dc4948b1316e23c0c1a58b5e8a4740843138241093a219428e92e1140e260431c8a090b22148c4b0879f12b1282687b8970940f14749708b8703ae278413489d88e0b189c01182050e090596313816505c1280e74b822118e128066798c7085e70adc17949a5934a31e46338c64934b086c108821f18e926764ce8de9134927ce1b388d71a32255c68b49eb863a15e450d802a939730c42a349c5816602c403f807d1add26660a88aa883cf))) (q (q (ReplayFast.packedGroup 6 0x185431787870dce1e3c0028385038a12ec1c582f9188a09ac049844316ee14d48dc42f985f22b4a1c5cb730f362f3a17cc4b10c2a18bc3c786fb0f363482135c511013a0f04351823d099e17f4302814b23da09ac16f82f91659071630a81c5012607840ef88a10a2219fc1e2802923da3d2c0938fd6870b0594139802b09621854317878f0e921e143938fbb0f0e1c7c002818f1f5a0af41c284bb09e2106c1c58f89070647ac1f5438ba3a20e344334385831e0a940a78ad3105a2b1215ecb4f16b247f459e402b89621854317878f0e921e143938fbb0f1a1d740768bc517722f6488d902523fa0dec7d683b5177a0bfc5c78b4903de00ac1354273857a09ca1a1c32702c100be0e2802e85af143426342bd90ca0af400280ed157e2b5426e89e7158e0bac0a7851106863d2454d82d70f3e2a2c1a2834a8687117c1a142eb8c360baa1a1cac706f6279c4878ad5188a1a8c5458d1305ae021c5f3432d8a221a8c04d809d02620f0423383632612385c14790d91c420c4677483ee85e7117c86987a5228a04a45f842eba2761b6c88d4129815204a418881a7031238840368e771bf2238495188d4857b21940028aa9094a2b54487884510920af453d81511b22460c4198281085e108c18290ab0dc60baa178c511041a0bc40218f2d1c423be41dd82151a8e3cf2178c3811d56086c1088f3d23e23be2176c511206e3cb402183c71c4202fc05682e38d764722170c531041a1ffc02183bb1c42351c6478c810bae10fc77480b7061e22f419242dd8b0e053a16cc59311690b5e2528593084e0ba216ac511103d02067e485730102485a017c54f055619b44579119240610440178e7901ca0b5c11c42d188a618f426142b986be09da15bd0d3012509e62c689e68427117c109426b9be61a8c04e82ff184905960b2826b04f10a7e05b814e84d7171c002829f0c2a2abc4ee84a9204e0dec2c6878d0eba020c0a78c4506f209ac25d8c12854b14441af90d3231a07846a1800d06861e72135c5c7054a09ac45f873d056712a41bc42a58c122194152874b0c7218f45c542a58f0e1cf4851429f81da35fc30a84a9054a0de213cc16504e7001455a426b8c5200bc1784213a28a457a0e2c35f231a1e5c63541839d4217342f885eb234d05964328165085a00140c1858d13ce27844f484b100d1060e0e286d903062b220e2c42d158e2b542cd861909ba40020dbc80d0f1a19ac0db9052830712c42168613204e0de43c6878f0cd61d242e685d509ee165414b819d064a0c3c0c141bf8a222eaa0dbc59b05fe45cc2e941839da62c7405b8cdd0d76024a0b2c865000a03b483f842d094a28540b2858d210a137486d8bc682cb290437b8a3e826b163436c41318a221f8205cc58d1c5a46c2034c4dd00d1028e1218f14811b1b548f58536810b183454c406989e2317c7f84043837e3e6a017c45f0a2238fc23c8d151aa900160178005221e11740f2400590ca00bc0428da700d2079429a8531206e40843138241093a023481d830f0d76000c021903b05fe40dc1c381e7064e058418e8e0f0262050405182c9149a11a4647841b099e001463f835322cd010e02181371b35028e1f882ff070e05041648469191e106c26783a9000a31fc051893b127e411c49c40a39da60d4c47e918b12990236042902100d240dc1c38da703ca14d40f383270c4e09040e9849d0c5a0af4192821302c20a5c6fc8da31afa16947ef90b51c1e3b4c1f8912f23121c2c1f983b109ce284c0468c7f112e028c09a83b7017211ca09ac949129a1a544a240b99322284c1db877f0dfa190c34c87310e421b4c4ae826504d609e486580c71c3a38f4462891b12660eac04c40a39262334c657408d85da23dc370877f0dfa23e433a87310e42071446f899a810b01a48108627026a021473f831305e647fc16e4085a042189c0348327022e369c09f8135035a067481b838703ca14d4120849d0c5a0af418f906706460e7c0c182e102ca148c2dd84cd056602fc18383cf010a023464a8221070a32bc24a8b450c8e3232046ca1307e23b4c0468813031e462c902408d997e204c26c8272810b284c1f8899d036e23ec0424069a042189c120849d1b4e18b40768be5044a08bc11888071c420ae40b08e0f01720c940a0841f05fe0c4c18782d1142a02340518f4700061d2c3b887a700d20a7c5e28bbb20f22f0214fc807142a1d2c3d3864d00d107163eb82d91a31028e30081c50f06133476292090146186c5df8d7f0ffa3d346d540b9a042189c24e80ed033a04d494582dd0dae0bfc189830f253a28547a380b884af325410d822118d1074665682111a2d06de5098ed311521d2c3bf87710dca1d7c4c5840f05f60cb412189a1248e26e2098ced3072222a438b877f0eca3eec207861b1382399a064ca03043e086c64c40b98efe3eec0348813201a2f62051c807053e2b02034cba517463cec5cf402f90ca189c017845d221e4084076824100d2028c191831d055e0a9c0b281290262092409b80b907620b7c04682050026024406492091e0a35b4493891f238e157449b40b9a042059409b8627048203b405c912f056606dc0e38bbf1581071e5008cf31a2106de4df89bd11ca263c4dd895f0a1226c42d188848173071c10240a380d203b4017845d0c4e090488790211b4e1ee4051830f063e) (ReplayFast.packedGroup 6 0x3c7a175c2b103c6269215cc0ed1062001213cc295016d07764969201162a288c69b41798b3611441bd861f10ce403c55887230e3a139421887010eba3eec39383a302f23cec7e5849a82db34643fc838d02da077470641e7885a34c20eec16d1a1e35ca0dbc63921b6458c25385c91ff9063e26e82ea82cb12d47e68d4313c5028e25a8360800b028c13c8165031e077425482b90146024c00281b709da0c9c0d886fb03ce3f7c1ac8d4702c21a7417690d483cf4b940f382ff101e2f6a0eec2b904f2028c0c78093000a059443281b709da06c44f48a9d03ba0ea479682bd054e3f7c1ac830a857b21948bf81e683bb2a340938910836f1c6c22081e7054e07720c7c0050cee059643280a309520be413c82b9014618b42ad82bd02ca028c15c80050362142c6be8fdb036e3ecc0c78380836f16340db89e0857b028c39e862d0572156c13c82f3040a2c741bc42798572001405182790362079488881a284f303b40518abd095221944ef858d04f10ae600282b9057a0aac88c844103cd0af605182bd0952219417cc73d0c5e1e1c58586090df649243a542bd800a06c485f800505720af443280a303620bcc5268a451f6606de83581b685e73b4c8e642b9800a219405180ed09520ae415592e505fe079c5ed85950eee2b0215cc0ed0146219450a84a9057228448f342b981460014076886512423b3c1818707092509e639e862f0f0e28548c2420587824832093c593233e0d3449e40a390ca028a062c0e3260d028e15c80a304f20014062812703ce0a9c0ee82051c4211344bd8004850b27444d189b50e6e2722102c28511aa0dbc10241dd8e3612d424381dd0899079e0d887a925ca0c3c17c4127814600140d88666818b028c33b80048147001413c82b924d20bcc05181b1141a156c09380c509fd049e7a48b2f25ca20ec17f8575115a2b52051c00504f20ae493482f30ab622040f380a309da1a44093844483cf024400880490d21028e00282b905e609e42ad888103ce028c42e80c1061e4b9447090f3064e46240b084cc814706c4934855b110202347908f49165e09dc1b193070282049c34884690d02432416482971afa3f6c158923f22b215d427f80a308361742164c2c925c90c2e22684fe85f3030421c84fe85e749fc00242f1846214ea168c383070e0cec2654279800a0b4415587a904f221943369119087211040fb85ec84f30b44887827885c343bc11d42d1800a0ae493f92691e92219459782e1141a2b441688b8116b621dc87a42d18ece1e5439282f10b360b42178cb75233e2d42170d27f10ca2cbc15e857515aa45647a4876715a20b460d887171cce19ac17f84ff25ca106c71b42bd90ca144438391ed1c42124a15cc00524fe09e60768abe8147293c5e68b2b17a60dec05142738c7a135407a426b8a22096c1e091da83ff127c26a82d0838b09e4568418f9b4602da0b2cad30b1a27a2094c5a30b0e0e4a091c57522b2468c3a5802f0f4e1bc2017cbd724220b5c5e8400584e600144328615155e12a4317878d0eba00bc0a7911b156d00be1398005005e12a443280ed155a2abc30a862f02461e1c3c2871f0e4e2a4466488b1233e0d145e5809b1501048e0768aad0c2a18bc3c2872713ba2adc8fe8a9f03fe2a042c986c4805f048c0948865005d04a600280ed1559048e002816515650016432800480bf153c8a392591e6900ae2888002800b09cc258873d0c5e1e3c09480050056017c4f485931519017e3a484dd0f363eb453f402b8df623c2002c18f0056048c139805f025212c439e862f0f0a3eec3c38609000a3b4c3a582b9029e161c83786f0800b001425d832c831f00ac091805f04e612c4135818f038909ae304873d0c5e1e1c58e874b04d60ae616e89e884d71cf431787851f76053c5e5858720de1f9a0c7c27300be048c01581290962311400284bb17960bc47c4837b12f104a6091805f04e6063c22f81ff01260c9c8a28129205507fe22f86a305e5063e13984b10056048c39e805f163a0de40c790d5038b09cc1768092831f017c091835f031e1e94869811d206e01ec84383cf015a40fa0c7c12306be017c015827309621cf431787851f761e1c3998511188a056c12d804311d63cb41d483bb1c420b846a3818f1f5e26da0c7c4dd0dee43c43f3412381da017c13984b1000a1cf42ac8123097630840c781c506ce32dc7b941c584d60de41918e190d460f042bd85fd0c0a15c4185418fa2ee3e8a091c27309621cf4317878f0e921e147dd87870e66017c07681e50056182400281a3142a048c22f86a31c321d2a091c18f177e13c43f3841b0f79017e015805f005f153c8a382ab0cda4464208802f05aa171490e81ff02464b52017c46b03c20aac88c9073005e153c92b866d228e020415c88af0a221f3202fc02b04e61cf402f81c5096218bc3c780ed142a0af41bc83990f36286215ec2ab04d703b450a83790f7233ec70c41c589621cf40e2405f805609ac155805f0f72335202fc2ab0f72379467d8c4700bd09ae139873d005612c40e2c0ed055618bc3c38733031e2efc3d1418f92822c9c7818b908057059413981c5000a156c015818f057a079c13542bd85f2144490683c10fa909ae61c8de50686024a0c7c4b10c2a18bc3c787490f0a1c9c0c78fad1f460af461c84ba838b0594139802b0962)) (q (ReplayFast.packedGroup 6 0xc922b1c92d21ca248a0d4c1a90bc5089e28592f1044e178c0d484ff044f005c288853b0096013c02282270a16024c563801324e23e6c29c80110fe20e242eb80b703620cb619684eb12b60582275c4eb0ff1150e002831a89f7164c37e432d91d20dec1074017865a4bc400b85d7010306a427f4017865a153c28585110fe21a942f180171fa20f1c81b853a802f02dc196854f2192005c2888f29096a42e200bc5110a161fc497884fd0102499c42a8017016d0206196854f09f6175c35284fd010202dc794885906d21444864853a865b0e0419687fe8a4732e42008cb2865b142c2f092f10bca11040fb85110a6e0cb497e8dc3245d142e779850b063a0cb2285c6a50a2217641c08da30af914260088025064e42e2187c30f016d04a630c812889d70dec56341c183820942273d13b0db6151a272d2ab12d5098e0078e8f04c50946128916f1e31135e15583250bca178418b82950c9e039466244c7800a29721fecae308562c12140ca61029e1a5453240d58c361374228849f0c721834857805b05d21e541c9901d02fe035439783fd05024c3c24c42e181b20b8224dc00514cd124e42b86471b15121e53281f112f9104e26384870e561c8424d8413158a124c54c81b10952467c628886706f6232c544810f068a0484440815b04b63f740a044c7890e1e2456284931f6e409a243ca790936104c0028a65056a090c55384931532121c251c7350dd22652243c1511219104e53c8243154e24340a8800514ca0ad430b814f09262a64229863d0c122794587834b8dd2121c3b4424393ca104c0a78a7904862434209814f0c760d2c24d809303a62a2430480e713c9104e24d834b01261ffc1d489e51512124c54c812712190d2e24d84130a22124c54c834b068a3c3a209c4931532128c53c800514ca0ad430b814f098e2b4c40686fb06021e1c2098776898f29e40a7863b09262a6430489e5212e090c5628a170a1a159422883a90add130e0028d86892724342498a8913ca021c0d190ef1616130c55984b1084e110c5f78a3306f1130e24d84931086024c0028d8703be07840b244938926126e1768abc89270d7c24d8ab30926026c15c8aa689370d7c31688430926056c051855a8927126c249835f096a303224dc4930f4a0d7c25a811d19d612568438091212601ea249c14f156612c430486150c5e1e1c82089e4857318545ff82b908360ea480244878a1a2b1223dc5e3202636fc21b8d6888e712842fb444da06a0fba0f5c027002a07aa222d379028510c61d78f7e852714342d18342844716f414982228687161c12182b5068510960028e5c8847053c56a8def13cd103e77b8fa10a823e1a1ebcf771ac60f5c7cb43f187ae1a4a1f7c5e51fbe14e2045c16b01150fb60028203226d0f162c084c680b31284458400b80b201dc005433d98120cf21dbcbfb02810ed690180e513e90ec626c87c11bb60e4a1d5c61b0b324582122c29304890cae0168035187d0b3e26e8da90de1022e19583d7059e19e404543a78c16201a1cbcce117110a861cb82a0873f001401b439992fe4ab44f3438b986e4bea1c2c34501350dde1d4859506c71a940a743598b1a46c21a1c30104f90cee03f83c518d50b8e2c290de83af03849834081800a020405690c3078d020608480810a62153c03f9037079a0f1c05f81cd817a0b8a040d22d04b60bcc084854d11a202b42a79307189e144404081cd24a2075c315847a83af234405e91f708ee48840a2410980fe042482d833b079a0f1c05680bd03ad0cee08485e502120cec2ef888f0fa90cee1a1833b0212177c44785371fbe0c8c12492a302810d0e0848539111e177a19dc8291bca1f52196c1091f89070e0e18542861f368c2f04109800a0c2c0ad840d0a220e0446892fd08be379408482f314a218aa084c6071fce04241bb430b8d4e45ac8ad42f3a1820bca181c54f05f214ec81a81150bc50be63418fdf0bc50bce92084150cad0bb600282028103020456f42eb8382093c6d1930124690ae6253909a84df2fa460286ba8377114425081ba84bb365c7f242019c2e08047cd41239a4e3f9a076d34709fd02ce2ed90fe815f02ac35c40a58522213c809407d8822170a010c023002207aa002c00505720084007801f00fa11740f180a51d82024c42540a590ca008415c8005016602bc05280b110e6003c00f81e301da117497888951096214c72b86fa81db117400280a5001e380c747809310ca01b43f6826f038d01f600282b925e221ec03e927f24d2212c4048615095218bc3c38f490e9501f600282b925e202c405985bf1cfe0084052800f01da01b41754021800a048c01092f100fa02cc0588e7f062616fc15592e480fb001401092f110f6048c0d882ed016602c42e2866d1012212c30a8079a17e0de2010c123000a0bb4010801d001e007c07688c3119207ac40081a31d822fcc2aa837b00f201f47898d5304ba3aa2091c00505720bb443292f110f602cc05885c50cda20241798f49112a479c09188ba85e702cc97880b10b8a19b4404887b1d1e212c30486150f860de2176c0050166029403f807900420074007801f01da189c7dc8be517ee443c45988c317e60db4463844b085a0dec1f68c73110d0bae05280b3089602c42df80af10e6003c03e801f05d61f7c3f187e90fde1f6c3e585a3085a) (q (ReplayFast.packedGroup 6 0x1534563803305a2153c01e8b55139219f452580871a5a07c40d4403d809a00542a68ac70c3e14342d185450eb21d8400780010cee005c8b48fee8067187c4918947129e446c3ac871f0ec2467c1718df512590006007804d002a15345638605036217f407680530c02119422f8677000242e429d804b002e153c1f4846724a2013c27f85dd065a13f424e9169068a113c8d181dc8003003c22f8677020243bc33b800f002a01342a6854f0a6a11940198605036217f4076845f158e13fc20d85d70bba1a0c2b180570002279c0508d451a961504695400181320634045803d000236546c48c3b042e2cda01ec9e7007a028469e8d2d185a346c0c082ca8143021c545405780ae02646a88e6f02de368204cd201069a217a02bcedb1eea15047b14053801e19dc026854f08be014c9288005040d014e026854f08490136026800f0cee00a4265404da0b600ca014c45f0d8d00560078677012600a42a790370066005427681b109fe15942678683032a3ed2019c6770362005c35384fe8053005c0078677005214dc30081b109960c2c27f40298cee024c2998535002a003c7fc86c70faa0ecc2664015985e003e0078017029d003e0148677002a153c007868d0c76001428f8ef50b0a0de2007c00f002a00cc002917a807329b48cf8a6a806700a400a863b0cee153c1bc8585000a147a00ac0290a9a2b1c1bd8014801f00a400781b1093a14042eb86510cae18a48314015805200cc01c85dd0cee153c6dc8017070e0e24013801503c60c8a01ccdb90052153c0d085e2806700a433b801700660fd41e5808b0bae026491383f71f0900ce014854d006649a42a7800f0cee005c01c85d90bae01340ed8053191e153c122925123fd014e29a919523fe083a026c1b1001e00a401c85d9009a19dc00b921b0bae00cc2a7854d09d23cac6598e6b1efa3de40c3839b01963d7476e8535042e09c475287eb0062370201cc1b109fe00a42a6803324d2153c33b8017083644cc2ee803900a63cac0ed80571c2e086475f40579e623c042b3805680a700e402981b1001e00a42ee804d002e44cc019854f0a9a19dc2e380a11cd639bc738807703b6061c13a821d042e42ac7238e4d0e7e40ec70b8e5f1caa191c3cc40a18072005c89980330052153c2a68677019a02847be40cd807200a400b9133083649a433b854d0066153c27481870142032c76e8217135a43ac4d140cb9c2e3c441ff86b30349028611081da807306c400780290bba013400b9133083600cc934854f0a9a19dc2748c5d197232f465980572242159c6438e17041e14d401c8ca680af2d548758b7a809b028462e80d3192100ce01481b1009a015c4bd85d70bba022c01980a1819e033472d408b811610042048f8081173df42018f8e806719dc049805712f6063401485dd009a014c2a781b109d200cc0658e6f1dc63cbc81d8f5102fe07a404540338cee024c02b897b031a013427481b1005214d42eb85dd02b200cc2e3818b0142061c73782db1e5d06360388077258235320c5c2cb049609fc7984187836206040c3818d0316382472f8db7020648ca125c2191b81032e27481b10cee024c014804d00ae25ec2eb85dd0a9e10940298edd1c9a3afc0658ee682b3014c7ae8f631e4a39947b380d30197060413a832901171ab40d240578362005c89984fe809b00a433b80930a9e005c0269037079901360d8800f18ba32e40c080290cee024c29a8ca7002e171c2748cb30a4601dc02685dd0bb246644d38df9196a32f46438c2d07b231ec065827b083101360078523196600a433b80930a6a329c65c81b118ba153c2e384e91922034c0268cb50bc60f4c122843318f61c6402b827102b1013633b8093001e32cc0d88c5d01a632e40148535194e49a4274803983024b04616803907e2022c61d8c53009a3c5a111c0050c56073a0b3cf611b4e088a014d0ed096a19dc36380290bf614e429b8ff9008a059c1b441dd9c5607720b3c00f0362059a014c67721da12d4363800f036200a429c8537008a3fe41b481679c1e050481b82ab25ca0b249bc414d8caa20e43034029801e06c40a681670051053687684b50cee053492a8515001e005c08f81e3003a0aac15e89f4805343b425a8677029a003c92a85150a261b1c125839f0051092e54389f503c505360d8800f0c061454008814d232214f40268f610092059c21882df0caa145400b82511ec243b436a8677049612e400781b109fe0c942ed8d6d07ae2424460849312910f5e48783d70a3d10c600781b102820a16002937882cf059c0a0414da1da12e433b805101262b1c0258513096a49dc36a80170496003c0d8814102ce13ac4a3893512460dec2184045a46e14e2007c6770362003c14285390a7a180c2fd80451b660532142c00f0362005c7ef85e10bca10e42208005064a00dc821400f8362003c34184fe801f15344bd85d7060617ec328854f206a3f5402092c30a0a004400780130bba110421c841b007e19dc0498ac70362005c002856f040e0c942b18285246607422b9c60d072515be1928d690a17053c2d18ad48343068481b869e8833015c33441a18d3e3f640d04323a45a106450786d50a75089e0028b06835300145814017a5e2005c21d822703520c8c113d111002f06c427f81b10a16144400b822700a214dc2eb80b7083e) (ReplayFast.packedGroup 6 0x162c21581b700fa167c2d0827501ea40743bf87950d0e13d418286e50e26067c1ba844301b2021c0b58e41049237ec02a9071219e002407b824705f503661e883e11aba0e7406c8cc684eb01341e8842b09d213742e3868880fb171c26e861b0c8a13a41c98c231832112403e41b78b8e19142af85990726308c2e08c18809b09d402981b7158e013416584dd0c360a34305858907261a1c2cc8bf715fd0a365db842d094a032a13ac053106a013416584dd0c3609d45b382db176d09d62e384dd0c361914305858907261a1c06a8af0809b0b7c14680530596137413a87a70eda0b8c1858b8d16ce10b4252804c861720d43058589040203545af42e385c6182c2c4820117ee2bba171cbf715f109d602982cb0c721ccc13a8f0317190a3614685c70c8a336c5d542df80a606dc56342db8b0216642b942cb851a13741648301000a10b402984a501960b3c27885950e861ccc7818aef02622bfa164c4a5080d0af625282e8836f13740db428d885a014c25283530602001456e401d8046007470d910c84f7153407342758c1643120b4c169108d09c68c083c884df127c3fa4251885a01a2125c97d0a9a127412584dd0c3625e41bd84b70c6625c42fd9057201d092e89589808147380c0514245869a1572113c00523e502c6058828c8447164c1ef41a9817a06a210fc54f0d8508767018c38842f1854580420f88262b42086c01d0219080631e906883d318e480341dd8b2635e20d4c0bf1955069628383572095068625c84fc831b130c4e6418b994a0864768417993ea01ac26b81a70cc5039e18783808087039c0028a5d03162abc0c680430a2217ec3008975039e4b840f281f10aae3a22021c04312ea039e0738ab502f21544556818b15662abc0738ab506f6068400c84b7156e23342968345181a2f2a0d0ccef152105e60c58ab3155e039c55a818d091e18dc55b849d14a22a446778aad02b60d140bc4043831a010c10681a525c2062c0d08c4310ca08020d0c18d041a010c0d292e104b6300c4ee818b15660a6c55781a1043e0dec75f80c518f5068602182110349010e0c58aaf041a06340f290371fd2010c0d485a51fbe06840e6cc290a6a2e6a0d4c18d041a079481b8fe913ba062c559829b155e00148938a5c834b062c55989dd053608340c681a91d3206942ab8005188506a6002820d03161694557818d14ba39840f881a91d12031412d8556835308340c58aaf031a09b42ab853b180600146378a5d03e23a041ca8c64834b27740c58ab305362abc73e81a183e2131a0c5c0e7156a06842a9818a834306340738ab503421444981838102b6369c2de818b1e5a0aac361823907c6388a0d0caaf155a141c4ee859101ce2ad40c692cf156e18e46e3852706a24b847e18a90831b2abc0c68ab3029e277453880d10ec61d6c041418d93ba053c0738ab5000a29740c58553091e2adc557829314e1062e0028a5d01ce2ad44ee8975155e0dec4fb8aad0a9a4b340c3c08d0b9505fe30f8f6882b339a464490ac823318f41d240e793ba0bb4556818b0c5a0bb4556800519520464557861313ba20ac07381590cda04c45598a9f0b1a18f41bc849d06c22d8a0acc2ed155a16542d688f5156616345388159030e026a0acc63f000a29744828609153e054432187750dde0a5c8ba928281cf046430489dd1502164c07385950b5a2acc538863f08523a82073c2ed155a024c0e98a81120a18244ee80b7047a267c0734119955e04645598ab70b3627742c686390c2618243bf8e670df60e4c002875714ba0b0c245854a823305fc08c81590a2245340c1418b8c5a1824482814f14e2161c31d86fd0c861e24377818b02a22a7c0028a5d0c2e18bc654849d16c6420c199418b961e131a0bfc2ed155905664ee815914e104664ee8ab70c5a05fc0a7858702320d7c5b186fa82b3053c2c38ab70c72182432186ef000a27ba08cc09303a62a044ee817f029e161c1a28ab70c2218e43168609120a04640738379075e159c2b48a9f02b22d8a0bfc34513ba2adc31c86090a2224140c38a810126074c0bf4187868a0d7c7878a9083070014654417f81ce2bf408c41598efe1d7c6fa856a815b144479690c3078e02fc05681cc821716343ca40ed86a22fe2075c7d504dd034e7418d62819f45b43d840cd9fea156a007c1b1019a219427e84ff019e41d432b83171b5a0c540b08881088203ac0728023001e1afc05b80ec819f13fc069888110d202a407280cf107a13f4432810b096a4b94327860708ce48841db410b81a602ac27f84411102039406784fd10ca03b625c85551ad608240f281a310d625fa069c0cf019a36f2067c4ff019a384c2ed80eb02aa285c8738446819b02f406684ff081a1592066c0bd0aca105438740cb8b320b3a050c4150cfd02666738ad08117219401b40578d62024a029c42d094a01a2027c5890b3620143b785cc809b261426c869680973d5482f8aa4807b33ac1c38f88806716cc6b8401783e217340c187730bd2124200ac76f2395003e5c1810a8003005c0d88677001e013400084ff10d20c6421c85d70606350432b8d3f032e311c0a04001809a153c00a854d0002088a00ac015009a1534563837b002e0054026854d007a19dc5ad854f13a2003c563803305a219f452980871a5a07c4113403d802e19dc0078015009a))))) (q (q (q (ReplayFast.packedGroup 6 0x16403b807100ea080c0e782ab037a218c2a7821f0cda451c6ef8d3b1e360f9417041bd80b2080c0de8617105e00047788042839f016415082e70f9d06f63c380050dce01cc03a88111bba205a093c00f1755042626a8faf08b2187c1bd84a522a9034e24f90fa80b301640d7884880b3034c0218849104a00f425b81090e6a1cac41084d500b220d2084c0771f5d034e0938849102e034c021885100121eea069c2cd01a6234c45c887d02120014436410980e601d415a830105fa1bbc0de40d38212369c0e7863304f642342fd930301a608242de82ab0559034e41a82a700e201d469d932501a50a9e03b80711ab1073e88b86a28213042401e85530c62073c1e08cdd0bae2b340548cfa839f07940398071000a09ec0e7868b054e117c1b382cb1a12340c4ab8d008597119c300832f0992045c2bb85d906490a9e95082a7015e3ce20e7c1e500e601dc03880751a0a34e469182490992139467b81cf058e34a213dc33118920b2c04a410984f611742a68beb0b62144429b82eb1e5a027408492fd1b860c6a166c841102e0b3403b80750d96053a166c2cd10a2117403b814f10220c048238834859b0b743f94127808621243f987bb0c4a01dc12086331042205c30681270c7e207403e884101f215340a783d5105d0a860028810810300dc04085e281c303940708e25059508de34a8ac8836f266453d4145846e31a41cd8ea681db242c10740bba12e053a02dc5071319013e3319012807b18dc027854d0aa605140768fe1017626044bb863906f606bc02184dd094a07f44a8896f0b2200f402d8970817706dc31c8637009e15342a981450c6a17ec2fe8fe1204206bc02184dd01760a8428384a51df207c44e992ab0b22149a150ca5f03e2129477c41b78c6e013c2a681451fc240845348ac106f627dc4f4404f8542051431b8fe1204206dc534859b009e297c2a8896b059a3fc43d5866b06b2274a166d0211fc20b34534404f85423f8481081b714d205140278fe1204229a40298144859b137416f40bb83de213c33d8207052208247308579004602ec192814f02c206c47b684e6836f06dc150814500a60b7a0dbc2a1028a18dc7f09021036e15444c081f105d20dec2528695029e31146218ee0836f05147f0837b054218d42fe8ac1036e010c21684a503fa1a54546814f0d462f2c7c492b51f3106de7f08ac1054205149348cef036d0a86150814f1fc22b4c0a2818f05d10a860a286350c1e17f47f09021059a299453c82a1157a141c876860b056a2b4c18086390086137440188230f4e116497f8aa70d462a22150c1450c6e3f848108551188a310c12d897d090e04540d782a10b4a2692166c2db05c60b34174c1af00850b360768fe1204229941668ad285c718dc7f0902124d22994569890d14f22af402182f70a6a303455342db8c6a17f47f090210c160b6c9348a6515a6243453c804305ee1a1c55386a310e10b6e0a285070c6a03b43078fe120420b6c16fd0ed00850b6e30582db160a2cb45bf863f056a138216dca65059b29e47868a9883af0e0c6dc8576837f166c2e385cd19be16342c589fd13fe06fc5024115822a075c98382cba07a0c9200ec01d1c3d0a361c38389004e37b20cfc3c9099505160cf814524d22a520cfc6371fc22b24021828d150a067c55c854d08862b1425284270b163054174419fa04229847f08ac9051a2a142c7860b033e010a146c0431fc22b240a28a952042298431a85fd1d8e2ae430589e10b22067e3438a74828b03b47f0902114c22b240d7804318aa0c0453a40ed81da067c54a8fe11592051456286390c6e128414685510be62ae2146c0ed021e067c54a84a1121205145628fe1159240841238043001229d2123c1b11106414469f8246828b03b40cf8a950c6e154c2a6897915720d447fd87230ea62882076c145021e18dc07692af0aa218d42fe8fe106f606dc25989830906010c5e591eb094a3e220dbca9d15322a4c029804f809e42dc02140ed828a067c4b88fe101da05140cf8a9d0c6e06bc54881b70a9a2a4c1bd89f713b1074669f9054836f014c54c4145828a03b431b8fe1035e010c0db898103a209d6228854d15820a0c88e913c83a3051431a8fe1035e010c24f85fd15a60dec21686951a6243ac0a791770d462a320dbcfe10c6e4abc2a88ad319de2b020a2c145035f06c40d04145836e010c26e849f08a203b431a810f0c1e17ec31b9021035e16542d1814f028a4b1424c82ff06021cac3a284f3033a050c0a483251a7e08cc7308a7912da240413d909f03ca07420a2c121028605140ce8c6d059a33041158e170af106be26e81af0de106de228810f0b36010c24f84dd235606be8f087ad02421d246868142833f18d42fe91d881db18d408785fd0902408408781b701da299452c81af033e34fc8108a610c6e014c67784a10086297c0d890510aa2091e01f87e481db18d4087860f0c6e40842a9854d14c225ac52f837b06e2296422884a106a211bc0768722836f3f848108a68835f408447f419f821e3f848108a5914d229840a18883033a010c26e849f09e61d143958420832706bc21e84ac821733ac3d2835f023a303424a40f7832613fa07ac6630182194c14385e281b318fc085407d8b1a1b2202ac8dd084e238a026c2ed158d002626e861b0c7213a42e3804d07a2) (ReplayFast.packedGroup 6 0x298426a81e6830f0134106818704ca09dc1f64265841a061c25a804d1536099413bc0010ab5099655f839912c2279a0e3c62300862b546d584f1058a1bfa0c3c20d01be010c25d806f0936135422c890f00c3061c0308ad4830f083424d80df030e02820bfc20d0936037c26a84591516109c13280a115aa0b3c8d9859507520ebc1b1406f800a0fb45ff82b90511018617b8a7a809b1274106806107da05fc1cc8abf13ce16440e3820d07da2ad455f849b0732037c31e845909aa188c037804c838f12d487c8a9a82ff12e42478bcb041a00140bf82911cba3984192813f0191048683f8cc281070a6c9534015802a41e2030c49d01be18f41068005038e1164041806104f645ec14f84b50362000452c820f1c763c3c08781bb0cbe0d1428f812125de09da14fc0050976060c10e8bff0513109c28f427b80c2071c24d40618106037c10681c708b2127400282e700c212ec55a821d1516109c13280a115aa05fc16791b3188216541d7829e84cb037c173818785fe061a10bc1b71111061e53d8889036e243a030c1c705ce020c25a800115360b9c06f890f036e07140304083841a071c06f800509c6061c04182e703b62b52041c0df041a135424e81cf096a020a0edc2910141020e002808314c1073e00281da830f071c0c381ce83b7060c57a41cf839e001453041cf85ce2b1a0c3c0df038e135424e8043096a0dec0c3808381be13540218001041e001452c849b204e3c3c3c683450eba056c0418a62838f083425c848f038e2f2c0bfcefd042205fc75741c78c6617ec0028e5d0a71037e1068005033e0b9c0e38aa9154200f425c8aa3008607c406f848f15562f2c0c78efd1886053a06fc19f05ce071c5548aa115460dec0f8803d0972010c25b8a8f104e0834002854d0c622a9c029842d0d2a2aac558814f0fee029489183451a3e0c5c6b48edf04b6058c0d680e501be240c091924d18fd071e0cf82e7155200f40978aab096e12e4547804306a21e7c551419f800a296a0cbc42d09560b920bfcccf1dfa3f7c290412f8c8a006c097864500360abc31290e310ca02940bf80e5032d05fe0bf8625239e191400d90e310ca0294494851d03ca00f47128241033e1d540cb8725007e04f47aa8cad1249067e43c8b93145639a44d9404f9b5a00dc027417f8c8a189400d90e30a3a079401e8865014a04fc44d817e832f14740f2817f934a25ca0b8c1970fed05561a885f10c82149200dc155154e2aac3128a8f00363ee4021415580322aaa097cfb11b5a1fda073c5ad01cd036681b819e8143036405087f702322aa409784d5156903663fb80d90232083c002812f156a028401b8a7b0cae213c4bf8171179235f4880828902aa16dc9aa80dd038e333c0f290370d7614d41f98ff682e306241928163033a2aa458c89e7121e06dc0e2829b00c22fd454d859d02e23b64409412f81b200140d88325006e2f2432b815509fd046606c80a1000a18242618119036201e41738ad713a6130405c40798c2a2544357858d00f1046606c84c30c1202840028183025e261c253862f0f1225cc08c8950825f060c00282e713a6028400282e714b618f406c84c30b1a436a06cc7f70142001410b81cf03b60fb40c184a702fe076c0028037039e028413080e9025e03620edc005006e076c130c0e9031236120edc0051cc21fdc4bf87f7014200140e78ab5158e085c55484d503b612940bf41db800a0e640f28a6703e23a1a0e7c1b114160c92037c9e7157e164473487b50e9a0b04037417f800200140bf818305ce29847ff8a5a82ff00040028ac7156a0dec554845909aa042481183a90e521cb494386cf0eba053c286817f0a9215842b3821503e2084413289f8831b23a44b38a8b03b6053c8148996825f302c32b40e9855e3852067cbc9031102860c680cf073e06b40d380e9025e0284891855a81d304fc7f081cf0ab615642fd8663060502860c681a7035a033c050800f000a04bc2ad8557007a189480980a51d7a03a444d8261134a14d464742618c4a25f4454904907221b24021412f831a069c1cf81ad1b09033e050818d091e06b400784bb025e2d8c06785fb0ca904be002840b064e13b40c840cf8a720fb41cc8eac8143063400c8261034e06b466c845f1d1e001432b80a10b6e213c26684cb1a7e04bc067800507da07941cb826d131109860d381ad1d1e36142ad41cf8ca600cc2ad41bd94be29642398a60831b06f40078005064a195c0e7848f097606320e7c1cf000a0c940de800f181602a471787f709750406002860108ce48840a0810117f64c24100c14516da13920e7c325037a003c07181cf097637ac24741cf864a00140c6d12d031906f6002832508be003c32b84cd05a215c469f818d037a038c09e8e76837b050423e8c470152302c449418d899a34fc0a390bd0285036624780d9034e06b40ce8183130e195c254862f006e1e3c3318749031a10b427b40d987da0c9432a86570bf614e429b804503a642d46d1832701b216b49068d7b17920c341af812b0fb1036614b89870952412413083790c5e0e443c385b30d9e1ccc183851f11ce32744aa40778b1e080203ac0d90e261a3a039ca8b121e021c4f34071829e2a2c4878aa914f640c44f3405980b20014038862d0c1201cc03a820f1022205c31f82b50fe616341bf4071800a)) (q (ReplayFast.packedGroup 6 0xf425c8043093a10b427b87450e8e1d04395866b1f7600d401e80190972010c0228061041a02842ab8063046e2b240a7837b188a31da031c019007a12e4021842d009a007425e849d041a028430e8063152a0b2426e911480c742c40df406180c208340228005019e04aa030c103020e133400e404194f600244874035808a006401a821504220b0c020806103163f7c7914061808a00d4108801905860104106832700c200d410a8019058e0a146ec4061808a00d400c82c7043208340028287179235f476a832105624d5406180dd189a30cc1be80350432318c61f832b02de018462c817b01e5018601a821900320b1c1248c4c80830834959826d1d3a0a1c8194035808a00d40318d99041a372400c8041072e00145e483270255010601a8063063a366201acc85041a00fc6998041007a04dc09f813d1b96394c6c6817d01e2031c0b7803520990106642800500c2010405580a9035a038c4304041841a321401f8d3300320b9c205806d010601047298d8d02de243a030c045041e0074642820d01420c5c0078315008610b477b80e51b021592027c01905ce2b5402184dd15362d8c22881c6808b0014058820d01420c5c02281e500c2013400e80a50c4a022418e804f134a00fc07280e100ce159444e8f3721650186022820d0ab20182058c06100320114106801d0ab200f4026849d09720e9c02180b1018a034c084859112b22762084ceb30ea63e7a069cac904ea2a72062c04500c2006400e820d0ab2013401e849d0972010c05883450b4e03140a78351153a2a540ac89d8818b400c2eb8cdc81632b0455c8a9309ba1e7c122818f1a620d143d98a8280c3083400292cd00c1020e13692b300320c84099839680c3006402282e7041a00740f28061073244945634061841a0794959826d018a0abc03680410f6200fc01e848f1a3a04fc021806115722b244f08a9522a6034a030c20d03e207947448d331b1a4b7c7294045808a15340418f4900320b9c0308ad5158e29ec180842300c202c400e801905ce01142a6808315362b5431c8001121e010c28789e705b22a2a058c0450a9a0064173806115aa083453d83010002020c5b18f49158e07c40028423188612ec7664083808a153400c82e700c22b5456381f1041a00144f38a7b05260c040a78c43211a020c1bd8ec88107007422f820d008a153400c82e714f6018456a8ac713ce0a4c0a785111a2a42340028c4303e2000481e831d00da02c44d281cd0636367c8dd4061803201142a682e7158e07c4106801d000a02841488061063a0b441bd9127043608847408c7b0426193c17c4061808a083400280a1052200642a682e7158e07c400e800100c214442d680f90a122fec18184bb0321018600c82e716c60834050922503da12ec75c4045803a0834030804d091e0112030c01905ce0834002806115aa028418a820901ce2b1c91281ed1ce5018600c82e713ce0074000890f0086018454d821d151601cc53d84270b26375c3868df507b9018600080430c72006417389e7041a0b645458205029e1efc53d4019803206bc0308639003208340028a6702120fb4934800114b2090c4e984af0b1a2034703878680c300145348019001e042200cc00500c2020c08d8a6514d2189424780190a9a06f208dc645010601841068005007a010c53284b7003a29640228a6104d2297a041c20d0936020c3088109039e12a43178787000a083424d83ed0c7218244e990410a7e053c28f81310b2a458a041c20d0936182403080050212090c25482270c2a18bc52a87870f1218fc37e8609000a274c2c990410a3e03e40a74061841a001403081cf085a126c3048a550c7e020c4e940dfa4f21dc2030c00514c2013452c837b00c243d452b406180c200140218a6900a62982030c5c7000a3f84021849d096e10b452c819714be29841408d3106f613545588385033d01162a686330bfa17ec7ac8537008a40dc0f190c906d2096426583b922d64332026c4b70079007606f804d007a04241738459121e007402184d500c10076106804d007a0424173801d1536128406f890f000a091c0878eb70e3a1cc4372818715aa138c0db84c4803b49a406f804d007a0424173820d0c46116402184d5094a046c0ce801d025a047456a8dff058a31b208ec0df05ce243c10680a105fe085c53d401d823a013401e8109008612941738005218e06440118011003a3b940bf411d841a013408482e701be010c26a84a519b2046e01e890f000a051c01f811b03a2050a08dc03f023a046c03680a9205e357a0a3c03d121e00147178147032a06dc721418781420bfc53d81b72505042602690ed009a00f406f820d000a073c084849717fe01bc1c68f0f14b10426026803d0935013606f849d030e12dc25c804d0212010c00284d514b229843e88a5e821301340c384b9096e127406f80430c46135422c81e704ca2ae40f8837b0212408c1d4872d0eba1a842a485950a0a14342bb814e84cb188c89e83510e46403c3a9837b23ba27820f3ca93152a0a0c8ef9022809b061c25c84b7009a127406f854d03ce010c22c84d50c46099454a8ac5085a13c43a2872b09320b1453a88d91211099631184d508b207c41bd810920460ea4396875d0d4215242ca850d06c5079e02681870a9a12e425b849d01be001452c804314ca) (ReplayFast.packedGroup 6 0x21bc02783c31b6208e409f8324811b11f41af841d0a6a12745098de5123212248e28f8280bf017c01e80110119012631c804880bf0aac02f40a7824a066c07e814080bf153400085e10bca029c5ef80ab01ca04f4901848f0c6604fc76585fd0bfe017c08683248157029c2a691470472059c11d40a78a9a17846d3884f007a18cc2fd8537089a3664046c0010b8e092c021408ba1a612ea037c06f011618fc53a408b800a45ec4f0918f158901be258804280cb053c4f085870c760004002801122f625e41bc854f0556087c24e8afb02160ed2024c74b21f500b6045806f009200a4000808d091e12ec3b59045002212ec3b58b630b8e333477d8d61014e00b403285db1e7d029e7c58efb1f4a15044bc408b8a7a40dc29b85fb201201bc0148001113e123c25d406f811614dc2fd806e811740d42f285df0b66038c6d680a080df14f429b86012551012666b8f6080530214024835f06ba029c01485fb011602ac037408b8a7200047ef8f8d07dd01be05380290bf614e4000804906be02148ab81c10c4a0d9404b806f0c5227d2014c08500920d7c1ae80ab0caa0c5c18980830116029c05d82af0bca03944fa804906ca029c014800106be02e404580830caa0c4c18b80bb018e473c8f5809722be024c12084eb121d031e15785e501ca0c4c23e90628177030433181a90bbd02e66ba80b1913617842f285b51ac900a61ae835f0c0218140148463066a11dc29c808b1fea035c82e844d0321029e04280b100920d7c8ab854f0a9a0d9404b852f1d0a015c37c80a6816301241af835d010a02ae33f90b3063a0bca024c08500923a3c606845f0f62132c8618d5724da02ac63590d302763f9c05883f3207e36fc32780e88163177421f8d69064902ae04280490f62117c26590c3043a355a024c0ab0626012405885d70a7a16cc6d685370c02039428a848513ea4932058c0ab009216cc000808501063d5c04583171a8e17942a6821f248602c405c80ba818b118433940bba50243bc03740b9815601242d98001010a020c7ab808b062e351c2f2854d043e490c05892cb00dd02c677490048157195402485fb0c9e453405040498002020c3368e7f010a3d5c01b90ff009202c42f190730cae0c5c77480aa81630c7432b4049809217ec3284049a1fe0004041866d010a3d5c29d889100921e94055d14100df01bc053c011031901be008818300de25ca042c5111856029c042928718560d7c17986bf004619c418e8de5245d02166158511010a029e8de853a810b000497885ad21fe4a1c67e80e718563a140428e25055e2aec92883bb1ad20282042c3e3015e46541274083862a16d432b407da42a024a036cbe113be16342094063a06e0c9c23440618976440a02ec4e322ca0eac1bb915080b315fc548404f8a22077c35f8317016e16dc47a864f00d60504911814c808b016406a404180b2370201cc05920c100d602c865c804f016432d401d8e3e1d2c23788f30b1a24aa00cc2770ab100562a7821c80230064173801500222b54022820f003a0102008c04d002100769348011802a083400280111882011400e8e610522082442782071cba0c9405580bf0026008c01381cb0af206c48278fe500da045c769804304ae0d141a0855b007a02ec24e84cd0192113c26e8fd2802b083400281db002301141068035002201342ad4011802a00e40a780190362004417f804505ce001400e800f03422b543e9820f187a16643d589e70cd60d6201cc019002a06c4008804505ce007400781a115aa2a6c31c850f041e06ec545401580ba0054106804f008600640088035008a001400e855b041a00f4318866104ba155c030803914da2a544ec863f03e20dec600807c807312943068867068a09ac58583bd00710186391871f0cd626ac87f850f0b2a0d644eb405d802a0044021801905fe00d4022820d153229e400e849f056a155c562805d0e461c743ae86e50d42029c17a405da33e219c1c28a88802b004400c82ff008a053c7778015153202144f28a7908a2188c15a834b247500560218011029e0bfc00c8015152a29d44f0860d2629013e021801105fe01140278ed3029e017411b8ad280bb02ec021864d05921e9c042874a809f00740278011008a00141e0903d211e112c566404f8086004417f8045009e00f424e805d00c20d4c56940618086013c02e80451616018454e89e9151a0a6c06f92c880c300f424e804300220bfc1a9404f8086011400c82e7041e0184027405d808a009621690808023001402e820d01421f4c008802500c501862158a8a804b017400c82e7041a028456a8639008a01840d8890f064a0a5c4f381c5019e29ec0b082b5060236d465d816b24d22a6c7a484511c0e0afc74987790f4e373c0a7401180ba0064173820d01422b5431c884b008a083c00287d300460044012808303623f341928a9b1e92279c0e2923d14f6114405c874b056a0c043bc85990f4e12340a7408380ba018e00c82e7041a028456a8045041e0106020804280bb0184106804500c6017400e83250022119c06784cd188e442c0a0405d806a00f4318801900c208340508045000a007402684b900c60c940678d7d0b4a0584266825d0c02040409e81151fbe427c0b6805d0a76235a031c03d003212e4021804500c20834050806315a6137411f4063833a))) (q (q (ReplayFast.packedGroup 6 0x18944d48085802225c203ec1e100f9012e00c8061001e1894554863d01162a2c042804b157e00040dd820e809718940458a8b158e012c042408b8162021403088a5003206ac3128ac701162afc677820e8117003c3128aa90c52299c2fd8001121e29ec0db82b509461c840d8808b1ff60d14046815a8163189400c80b1010a02dc55f40b18c4a279c0308625158e00043148a670132053c286800f121e06dc74a8a7a810b189400c8a9a80c300643128ac71e92010c54d8085041e018455f858903ea2a2c4f385cf029e02c40ff8aa8816317f4351409d8c7a1c5a030c625010a07141078a9b08a2010c0588ac7013a3d242fd80b914f618fc715834501ae3114030842d07f609ac55440b993ce083c0a780990a1a484c1e240858c4a2a6c3148a6701622b1c04e860f0bf602e455f8085229a053c1a2863b0a1a17e415a8a7a817318944f38a9b008602742c8815521ed02de1ea814e81631894008897e813b18945b14079980e307c2a08c1080cb093464b40598c4a0c7c32a402d8bae01aa010c415017100660028019015600dc010809d0a9e031a010c021003200b202bc01100f2130a016c4a922fa033a00cc0050952027400c825b068a144402b80850042185435784130c5e463c3c389d91936276a00cc05900420064091809d00b21444042802d03be18b4031c55b24b501660168b97013a021497885110c5a0164031925b08c60332031c02d013a14448ed83bb25e200646b38059004200b45cb8469020e027400c851104aa02dc48e862d097623d40a140598032027401685110c0e0aec07f8793064e070c8ed83bb25e218b46b8888109760a2a016c019013a00840498005005a14448ed833f113a3f9c12a8ff6805b0274016800100c500b604e8059005a00a4031c02122fa12a450991e680b3008404e8093237a006428891db1fee001444e402d8042006401680052336284c8be860900c60de42f7861700b246a452b405980b22ba2031c6091f6e12bc02c402d805a00640028037013a153c05880d4805b02740498019004201940318005005a14c400e40638042027404991bd206e3fdc8be801914260014304806280cb008404e8093237a40dc7fb917d003218240148a13000a018e0c1851f09861d2c4d5401d864e048c03191f88033019401085fd003a006404e80930bf6476c06480bb000218b43ea855b0142077c32786bf016d032625a818508fd02ee0d8801c803300740d88018814f077c0fd8234803318a400e809d006e00042fd862d0116006429b808d811a14ea050c22f0649006604e801d0c5200dc045835b003202841928ff505520a8c7ef838b014e030200cc09d003a18a401b808b0002183c00c84ff09fa195c20d849d0b2a062414b8c270825006604e801d0c5a17ec29c80190c5200dc04584ff186e06ca045c315062e2c3200ec60f0bf60274010862d00ca021405d8315062e193c0b186a5016e1aec127809300ae096c045802316c62fec1a283e7063e1f9448b801c8177027403280bb11ea195a05dc0bb00ca17ec04e80c901a6036429c822d06490366119832481af0bc40ad40c9813a008404991bd1af6032419240d38176027403285fb0bfa18b419280c901a60d7c25d40d39d8e052407d8bfa803b18244c8801d1ba103260ad822f0a7502ee04e8065010a34948de80b70c9e0462032c0bb0c1e12a43178787013a00a431480210c1245f4032874a817700848be80c8813b02ec00282031c0a02741f681b1095200dc06a862f0f0e01b406940d589ae27d205dc0050406381405d82971492035431783ed0f1a0aac3358abd085a01b42ea40d584062ab205dc005040629240028203155a027400282031c0a02ec1018021162e0de42f2806c817700141018e050c5e1e3c3a48021083613dc0ce80bb0649034e304830914e5027631685550ab2027400280210556080c702803704c202ee17f8a5f1542241c0218a7309620ad40a890110c5d02e644e83ce813b0aac0d892e520fa193c8eb406b8ca6013e6df8d6880432194027809d01721954330831719f6068c0f280211bce36b4707816100d606b42669221028102e604e80d30cae18b402785fb0bfa1a8c0d180b9001e07ac0ab80d51bca02ea06ac02103ca058408b9077064a08bc116883f1125034e04e85fb0c9e15e404e85fd0d46107c0d140bba61612ec2aa8443071d02e6860841f016902764328203009e386459180b8809f013c007862d0976027405d84a91dde033e06791e680cb1854304814f00ca161c28689d313aa332c4ec40cf8022053c2c3895081770274067854f015712a477780bb23cd0276027851101a6024c03e809d0262001414788f51bbe02ac011912d023e1112069c085019e003c31685350136110c2ad8231188a0572067c00f009e424402780cf0a220e048ed83c1070214443ea91da819f001401b8c21018e032605d80b8818f00b40bc86cc817718b407640b98c2a0aca055c6a304a5013e31682b7009e14d43d88c0d027602ac18b8bf0815700a4046c325045e156a027c00f0052087422182b708be023419980ab009e1ec409e84cb0672224a055c45f064e03645148de4811b0adc0ad8479011a0adc74781df009e1e744c1408da28a117c8af90c9016e193c050404f856e11f4299835d0a6a00a474781df1fea057c046800523b6) (ReplayFast.packedGroup 6 0x8e07c800f016a008c91e824f015e3892011d0c10046003c53780610ce2379200fc007029e16b407a801f14de17ec05a85772226020c74882d2803f001c0a788cf0b5a03d41559113010636fc21b8d8306e60622003c1190abe143406c80dd015a045c15a8587000e012c06d4007805241fc00180ad0b0e037406c82b50abe045c0078043006e03d415581190a1a001c54b81fd06f6006c071845f0a060b4400f92351f92444c26583e30025007e15a81190a1a3ad4161827d1e0e1654027401388fe121409e8234800f004c08480f5000e0894114822b023203dc001850720fe19ec0f7809f01da036406e80ad022e188415a828d06f615247468f01190e1d640ec81d51c161d3c3bd866f068e116c01340138cf602d42fd851921ad001e33d80f501ee000c0fc820b039602d40038013012e007c1b78117021a01cc69a401f800e03d40fc820b0026025c33d81cb016a072400f8e3f193e01c200fc0f503f2082c00382ab0d9a1794327800f2376007c0748662800f03d40fc820b003e001c1558eea800f02a407a81f90416004c2de867b01220aac00380ac81ef153c8a3903881eb004405140db8ca219542ca8de2801f003c08f811d220a10ec76084b50096022407b87af01ea036c888411d90b60474071411f823a216c07188cf03550476007801b10b60004001811d0b2a16b408c814f075e47a43b187511549047642d8001000604740a78a6f0bf6046468585770836270a08ec00f00360ebc42d8001000604643fd841b1a1501de30580bb01c602ac03b80dc8007000c55f40198006006200ec003003901c6001807080e7000c03940998006026208dc0030a1504660018ac6805f000c01741178006489208ac0030389043600192e88217000c43a410980062ca2083c0031419040e0018b2e8203000c56540ff800615d207ec00322d103ee0018f0a81e7000c44640f18006212a076c003108903ae00187c681cf000c17740e580062b82071c003151503860018b5681bf000c4a540dd800629ea06cc00314cd03560018a9a81a7000c52740cf8006202a066c003176103260018bb4818f000c43f40bb80062b5205bc00313f102b600189e68157000c48740a3800625fa050c0031225027e0018ac281270a7411c408d88be006a042c62b1139000e002800280fb1ec400d40798bc61ee40fb406f8996006a036cde50035017620b825c80af003c00d40198086243c7818a7a800701b402b80030002006424e90912106017200cc05700da000c2a78019043a017601480538002153c80f401980ae01b4001801900a6053a00cc0010a9e1b3410f8595083600640218ef5055618ec317878f0e9213dc0ce832505fe0de43bb858713d1000e055806d00ae4bc4288806f00ba024c03c8019036201f40508003083e09e203ec51101d501e60ef807d02c90176037805700da028c00c805d170a29a43168617041e29f44f4863f231d0176036806f0952104c308862f0f0a3eec3c3873300f2017400d40798a22049a037c413010a185c02184b1085a18bc3c687890cd601bc00c902d09ba27a4304858d0b9a165466e8ce5003501be0428617008612c4317878d0cd6104c216806d0a22015c0498443161617342ca86a5011a00643ea822500de0e0c2cd807904be2a72046c06d010a185c02184b10c5e1e343358413085a015c0498b0b0b9a165435281df088618bc3c4860906f2339460d801b0a6a0cea042c41300ae01b43048085093a12c4848908315b60064214858b15ee1e845794085810a006404689930df62bb47618ae2811b021403680190826023457689fb0b1a1f741a2809b143a3bd48c7408d901a1e3c37d858d13da1e6c4f8408580da4bc402b82a500da110c4c986fb132600644fd8af715c60ff46898915010e2fbc8e64057806e015c0a784a90032089c308862f0f1a1d743c380110c1225e42d185470eee0b0c820895280af12a400c82270c220044317878d0f0a19ac3938057010a02341fc801b23fa25e2046c62d00da0adc00c808d098618ac10980ac811b147c00c822700221cec4bc40578032089c308862f0f1e015c3cd818280af006411386110c5e1e1c38f806d000206c48cf851f00ae026c1a28cfe8103450c6ce406d810201b41018a5f0c2e12a431787850f0e006456086390c12381c7148a930036375c53940818952080c4ef83ed05560064560863914be1824046809f1572409c3c484fb150610ec040409f80322b040a7880d0f0e1b9c04f8a72811b277c00c8ac10c12010c046814f101a41043c3408d8556006456086390c122ae481387870f0a1e3c7dd87490a7e2a0c046801b17ba3c74932408d816e37ca001c6bb000500762cd8ac68037001400d8aa9003a276c2c6808d00322aac308863900361bd43a587870c5e12bc547408d80322aac00e9269008604d44ed401d8036296c5538aa90406007455040538a9e023200ec0010086006455584a709ba00743a484f10836087c8ce401d8f1e3a2a00dc03d097201340218a8f01762a9c216801b15422a8c1bd869500a62ac40a78aab068a14443128b53003a14ea00dcca3003502ee547805f15422a8c09783510f3e2aaa032c4b51c3614640118013260a064c3be85b700ca030205cc01112f902de1808a728163110c60e802500850236288853903be1b3416a821e8117)) (q (ReplayFast.packedGroup 6 0x1fc7bd8ce9011a011c00991130b6200b406080790312429c036402d835a2baa009c065015e46ec2a18e78801f004c28c85fb0c0203d41558027023200040808003006a01ac007802c806b0004040848500d61e7406380cf01d6341c07940138002000c07a8065055615dc2be85b11ab61aec34590e9002601dc04640278002145c0138035096a00fc03281d7006e15dc01c8b7d09f100e60328001082216bc085855500d601747ce40358002118423f800119d60194002862b1b7500b6080907f0139009e1df8065000a021200ec005029e143404b40018002171c00e80650096037200ec0dd000202ec7a48021000a007406c4001841e009c7a480070042046401a8001005900d608c820f000e02ec31c802703a600848a780028003083c06a80ad000e02ec7a4802100023cb4288804301560ea402b8eb300aa1c44071834d044500b60a7811702360b5a013c01101aa028c0168b63004d00b6051820f05564b9417f8f490071009e107802d00060d44003810300420244056846d1c5600ec0ea845508ae03b401a86df004d02460108474808b1834343804480eb0ea48d6805480e7406c433406f90ce20547d4406580ca027c27480dd0c7e038c06a8451012101661d9805880cb037404f84e90c7e026c003820f01c602ac054808d00ca393c03780ad00e61aa40ba807502960ea402c4065800e027c274810b00c902a6003809f01c602a4107406580e6011c03240a9894a09cc26a84590bce3aec3a2872b20320462052c10b1d410286221810b06f6353a04fc063008501be3ca8713021e0234242834502160f6c1d4806e8137001c083409980aa0faa041c0830141025e0a780d9015a02ec06e811b0685023e1bd900e80e30464047814e80cb110c5f64023804603c4032404b8046025c7a4804b00e2195204bc0ad004603c4032820f029e046430f837b013203442869148812303540108b632351023e07f82d68113054c2bc4083816e021c0724067820a181a031c1b1035e49a40338f4900c601c617f803880cf02ec06e92691e92001406c83010071007600e92d080a700140294061811a120202ec4e309aa032202bc6390efe1cc43b383b0807300e44bd805700c2019c05d802100b9019e21a888101e235a408c92b503620dec72f405d8c36017440d406192f601cc071841b00c200843e2926900cd015e20d80ad0156000421d800301c601cc713834f03ba1c54355817702e6043c0a5805706ce06c468c4057829601b40a880dc8073067427f80390002000c02b807301c60184010841b069e1f1201cc05700e6038c01c80bb00c202b40558021041e1c5c38884290f921a141d48067211601ae046806e80cf038c1a680d480af00e405d819d00c20084888820f0efe3eec79d81188073219406c8007041e015c0ce8061015a02ac01080f101da49a403180d500960c5418b84530ca203740a882b511b24a0c0c086eb0dda1b4435487390692100458680e300e63efc1d6806702ea053c11e8ddf022604442db8267036a030c14c803880cf0d241d4845300423efc0a78be90232000c31081a480c719546d9804a80c318e431e80570175017605d801d041d006e266801a80b3134400d40558782006a027d2f1054900fe28b88ee806f0d7406240338a22035a016c00708d5009e00880e6804304540138007017602b42c885930006038c0008043005a137401984f1083600841e08131013640142ca83450fea0352010c007017600840554033800e02ec05685910006046430c859301c6009c000804309ba02ac3a08fbb0c9216540988020805b12940214027805a053a010c01b004e083c06e80ad0b22000c0008021008500b62c380ac804f171c08a40238046045410780dd0c7e010c0138795005a1c9400d83f916c60354433834520061a8c20d860114ee3a82013c0271e9100b608a820f1986010a014c0430046009e08a820f01e20fe400d81210a220a940314023841e053c01185970231008e08b814f022a083c06e863f008610b475085cd0bd215b43b8402185ee001406c401f80e62fb2007c34519c5001e0028007009a001c3128089000e189401b800f004e008c00f808300be01ac2d680210bb2098418b8d6906220fac0478dbb06d9008e21b802c801f001c3128633003e001c31291cf21c6008c02f8059007a003c328805d0bae079401f8367027a05b446b8011066e015475140238052001c02f836700b2189487180a514de18cc852912300460c949bc81992442146c0a64029800e189487182af0c66302c18e9012803f001c00f90fe80470794100401f809e001c00f80290066189402f802308be22ac2684023800e1894319800700be189400f8029006643f40f280a50b6a013c044803701820d9c89180230bae01840a284e516da488469f84d280c30294033833d0995013e003801f005200cc0b884ce8067189444e82708053001c02f8263000e00a421f80b30c4a00cc23d40298046007c003862500be38cc01485e30bca154c05281e5006602a4027808f067a0182027c0290bc6001c3128e33006602a42f2803d0f2e017c2a981e5014a16d4011801f1e0a13bc027806191561332027c0a924420cf40339058805338cc00386250112009c2ec806a804f123c0034023803e001c31291d4803f4b3c003c007029e007c01185fb14dd) (q (ReplayFast.packedGroup 5 0x17ec29b40138c1a00444be898112f225442c6869b013d003e278816908360262004c00105d20004005803d093a002402f8ab90f222b02004c009001b000401e849d15a62b24216806e8013002c004826f000200f424e859511da01d43524009957a241c0048a728017000401e849d000614740058007001a0d440d78043001e438c0028553221e0aac2fe860f027a427c09f86c30d9a0c9420d8437052a0bfc853921d00362e5c36086bd1a322442007c001035e010c005800d000e00041a8803d093a219c3918753002627a426e800e80270d442c887b7130201144b6400f800200f424e89e913c2186c047400d8002002c17480010006001c54e86390c1600f424e8a9513b2016c2c889710aa60122005c0010c1600f424e8003035e010c005842d0b1214ac006848f153a01a454a400d8002000c216803d0c620af454e8a6d0c7e1ada005c001035e010c0018a9906a2002c01e849d08a211bc391875d0e021d4c28e8557158a083430f837b0a0e403c1d083a30a8a152429484db09be10bc018827f0081002e0008003153200f424e848f0c662b4c562860f0be90016000910f0002154c4fa4003809a0006000800f0232001c00e400180260004001802900c9000e07a8013001e00541e88005000641fc07d80ff0002046430f814f0a1a18ec03887950e9633c444591c30e721d641aa83a9037200642a2800b011a03bc02c400580020d7c70190d3231a0784006879d000a021403d40158026003c07f85bb029e18ec07e80b1005e02940f480cc802749a4000400f8002003c0098665000a00040078013000e03d400a907f004202ec02180d90d0e0372009c0f50002003c0278063004e0e1c01185550232004c02e84048027000402a806a801f00049348005001e042c2218027070e03d408c8013052e0aa40838095003e0dec050802b18222ff2015c0d301c2021c06f401380ca18ac007810b0886009c1c38119002602fc05e802d0aaa054c689802b0cf60dec0508edf01060b1c1618df11e9e4de49108066805b042c221802d0231004e007810b08860004013838700ca271408c801300660c943c080350cf60cbc207806d0aaa33a43524035823202242bc840f0a3212fa019c0f50002009c0d681a7027604fc060803300fa00d42aa836b00a208ea01ac0a710de024a009c0f50002009c0078065138a004c0d681a7018200cc046806108fe22643ce8139014d00ce085844300ca33a402e8c0503e5004e007810b088603d4013838702320c948318013005b0dec7c3401380ca1e040008555011200cc352832f1ec9003e07a80650002014c93480f5004e003c03280010556) (ReplayFast.packedGroup 4 0x206bc0218007001200140128003007a1274005800d14fe01bc5424005800206bc15580050aa64572006c001035e010c213800b000600f424e800d153201bc562400d800206bc00384430086109c0058009000600f424e8011001a18948918b5306ce26ac7af871f10ce003a006c001035e010c001800d1539004600081af0086002c001803d093a137403484f100e62a52005c001001206bc0218003000e00f424e83450016017c5a98551004a056c0a78011069a2a5454c8069153900460008043000e00f424e8a8901962a32004c0110011003e0019094801300040d78043000e25bc2138009000625c401e849d00de25e2005c0070006169c65b4009800e000c92540078002002c01e849d0006001c5498a9500be2a640048a9d04a2027a004c0010006022a003c001001618340048625001e26a4003801300222542003c00110b6010c003842d0171004e30680010c4a001c43286510b2a02e42c68ea10c7e25b452a801714e9003e000885b008618940038abd13be29cc2c683bc801300040058009068a004c02f89071572277c560861b06f60ba400084510c1a00f424e84dd1bc204a4394872b029e1c7c3998745001e11c2009c00100120d14005803d093a004c0318043002a2af455c82511581005600089a90aa2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32046 : (runProg 6 (evenMask 217) (s32046,get4 s32046 0) p32046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 23] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h36 h43 h46 h52 h64 h76 h94 h96 h100 h107 h111 h115
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s32046 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4232 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z954,(R (R Z5228 u86 86) u93 93),Z954,Z954⟩,⟨(R u7 Z1992 7),Z6421,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R Z7291 u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z247,Z4516,Z247,Z247⟩,⟨(R u7 Z1149 7),(R (R Z5366 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6814,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3378,Z7494,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4938 u26 26) u78 78) u90 90) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1566,(R Z5501 u115 115),Z1566,Z1566⟩,⟨(R (R Z2505 u111 111) u128 128),Z6918,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3656,Z7636,Z3656,Z3656⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5087 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u43 Z1782 43),Z5788,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u62 Z2774 62),Z7076,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3840,Z7822,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4275 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z987 28),(R Z5274 u86 86),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2033,(R Z6695 u52 52),Z2033,Z2033⟩,⟨(R u57 Z3033 57),(R Z7329 u111 111),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4584,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1207 u32 32),(R (R Z5391 u26 26) u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u43 (R u36 Z2244 36) 43),Z6850,(R u43 (R u36 Z2244 36) 43),(R u43 (R u36 Z2244 36) 43)⟩,⟨Z3443,Z7540,Z3443,Z3443⟩⟩,⟨⟨Z493,(R Z5009 u78 78),Z493,Z493⟩,⟨(R u96 Z1640 96),(R Z5571 u93 93),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2570,Z6942,Z2570,Z2570⟩,⟨Z3710,Z7699,Z3710,Z3710⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5144,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R (R u36 Z1839 36) u52 52),Z5839,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2834,(R Z7155 u111 111),Z2834,Z2834⟩,⟨Z3879,(R Z7848 u52 52),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4303 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1028,(R Z5302 u86 86),Z1028,Z1028⟩,⟨Z2076,Z6751,Z2076,Z2076⟩,⟨(R u62 Z3181 62),(R Z7389 u111 111),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4674 u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 Z1344 28),(R (R Z5407 u26 26) u90 90),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2313,(R Z6871 u111 111),Z2313,Z2313⟩,⟨Z3503,Z7582,Z3503,Z3503⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5046 u78 78),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u65 Z1704 65),Z5732,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,(R Z6990 u52 52),Z2632,Z2632⟩,⟨Z3758,(R (R Z7730 u52 52) u111 111),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z843 65),(R Z5183 u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1905,Z5859,Z1905,Z1905⟩,⟨Z2875,(R Z7212 u111 111),Z2875,Z2875⟩,(R Z4084 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4346,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1086,(R (R (R Z5322 u26 26) u90 90) u115 115),Z1086,Z1086⟩,⟨(R u121 Z2117 121),Z6788,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3323,Z7455,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z365 71),(R Z4913 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1390 u92 92),Z5462,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u43 Z2412 43),Z6890,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3585,Z7614,Z3585,Z3585⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5068 u86 86) u115 115),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1756,Z5771,Z1756,Z1756⟩,⟨Z2722,(R Z7032 u52 52),Z2722,Z2722⟩,⟨Z3803,Z7799,Z3803,Z3803⟩⟩,⟨⟨Z906,(R (R (R (R Z5203 u26 26) u86 86) u90 90) u115 115),Z906,Z906⟩,⟨(R Z1950 u46 46),Z6015,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z7262 u111 111),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,(R Z4170 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4244 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u115 115),(R (R Z5233 u86 86) u93 93),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R u7 Z1997 7),Z6469,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7300,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z268,Z4540,Z268,Z268⟩,⟨(R u71 Z1165 71),(R (R Z5370 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2193 43),Z6823,(R u43 Z2193 43),(R u43 Z2193 43)⟩,⟨Z3386,(R Z7499 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z4947 u26 26) u78 78) u90 90) u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1577 u32 32),(R Z5532 u93 93),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u57 Z2512 57),Z6924,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3666,Z7654,Z3666,Z3666⟩⟩,⟨⟨(R u7 Z722 7),Z5100,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z5821,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨(R u62 Z2783 62),Z7100,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3860,(R Z7827 u111 111),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4286 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1003,(R (R Z5287 u86 86) u115 115),Z1003,Z1003⟩,⟨(R u36 Z2042 36),Z6716,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z3057 121),Z7347,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4640,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u96 Z1225 96),(R (R Z5395 u26 26) u90 90),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u43 (R u36 Z2250 36) 43),Z6857,(R u43 (R u36 Z2250 36) 43),(R u43 (R u36 Z2250 36) 43)⟩,⟨Z3456,(R Z7550 u52 52),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5016 u78 78) u115 115),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u1 Z1663 1),(R Z5582 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2584 u52 52),Z6959,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3718,Z7707,Z3718,Z3718⟩⟩,⟨⟨(R u76 Z791 76),Z5151,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1871,(R Z5845 u115 115),Z1871,Z1871⟩,⟨Z2849,Z7175,Z2849,Z2849⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4307 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1047,(R Z5307 u86 86),Z1047,Z1047⟩,⟨Z2080,Z6759,Z2080,Z2080⟩,⟨(R Z3232 u64 64),Z7405,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4688,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1350 28),(R (R (R Z5411 u26 26) u90 90) u115 115),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2339,(R Z6876 u52 52),Z2339,Z2339⟩,⟨Z3521,Z7598,Z3521,Z3521⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5053 u78 78),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1717,Z5740,Z1717,Z1717⟩,⟨(R Z2637 u52 52),Z7011,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3762,Z7770,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z851 65),Z5188,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1920,(R Z5863 u115 115),Z1920,Z1920⟩,⟨Z2881,(R Z7224 u111 111),Z2881,Z2881⟩,(R Z4120 u78 78)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4356,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1101 u30 30),(R (R Z5326 u26 26) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2131 u107 107),Z6798,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3328,Z7463,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z369 71),(R Z4919 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R u28 (R (R Z1415 u12 12) u26 26) 28) u32 32),Z5470,(R (R u28 (R (R Z1415 u12 12) u26 26) 28) u32 32),(R (R u28 (R (R Z1415 u12 12) u26 26) 28) u32 32)⟩,⟨Z2454,Z6895,Z2454,Z2454⟩,⟨Z3593,Z7618,Z3593,Z3593⟩⟩,⟨⟨Z653,(R Z5072 u86 86),Z653,Z653⟩,⟨(R Z1760 u100 100),Z5775,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2738,Z7054,Z2738,Z2738⟩,⟨Z3823,Z7803,Z3823,Z3823⟩⟩,⟨⟨(R Z914 u90 90),(R (R (R Z5207 u26 26) u86 86) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1963,Z6077,Z1963,Z1963⟩,⟨(R u57 Z2935 57),Z7266,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4255 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z972 28),(R Z5262 u86 86),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2013 71),Z6635,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),(R Z7304 u111 111),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4560,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u71 Z1172 71),(R (R Z5375 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2200 43),Z6832,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3413,(R Z7510 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z447,(R (R (R Z4951 u26 26) u78 78) u90 90),Z447,Z447⟩,⟨(R u96 Z1585 96),(R Z5540 u93 93),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u121 Z2538 121),Z6928,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3675,Z7667,Z3675,Z3675⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5110 u93 93) u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1822 36),Z5827,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u62 Z2790 62),Z7112,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3866,(R Z7832 u52 52),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4292 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1012,(R Z5291 u86 86),Z1012,Z1012⟩,⟨(R u36 Z2049 36),Z6726,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3105,(R Z7374 u111 111),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z325 71),Z4650,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1231 u86 86),(R (R Z5399 u26 26) u90 90),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u36 Z2259 36),(R Z6861 u52 52),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3471,(R Z7565 u111 111),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z576 76),(R Z5029 u78 78),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1689 65),Z5710,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2590,(R Z6968 u111 111),Z2590,Z2590⟩,⟨Z3733,Z7717,Z3733,Z3733⟩⟩,⟨⟨(R u96 (R u76 Z803 76) 96),Z5166,(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨Z1893,Z5850,Z1893,Z1893⟩,⟨Z2855,(R Z7185 u111 111),Z2855,Z2855⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4311 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1072 u86 86),(R Z5311 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6764,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z7420 u111 111),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4720,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1379,(R (R Z5415 u26 26) u90 90),Z1379,Z1379⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6882 u111 111),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3531,(R Z7603 u52 52),Z3531,Z3531⟩⟩,⟨⟨Z609,(R (R (R Z5057 u26 26) u86 86) u90 90),Z609,Z609⟩,⟨(R u36 Z1726 36),(R Z5745 u115 115),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2707,(R Z7019 u111 111),Z2707,Z2707⟩,⟨Z3778,(R Z7779 u111 111),Z3778,Z3778⟩⟩,⟨⟨Z859,Z5192,Z859,Z859⟩,⟨Z1924,(R Z5868 u115 115),Z1924,Z1924⟩,⟨(R Z2902 u64 64),Z7234,(R Z2902 u64 64),(R Z2902 u64 64)⟩,Z4130⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4364,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5333 u26 26) u90 90) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2159 u46 46),(R Z6803 u111 111),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3352,Z7473,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4926 u78 78) u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,Z5487,Z1461,Z1461⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6899 u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3608,Z7622,Z3608,Z3608⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5078 u26 26) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1764 u100 100),(R Z5779 u115 115),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2757,Z7062,Z2757,Z2757⟩,⟨Z3827,(R Z7810 u52 52),Z3827,Z3827⟩⟩,⟨⟨Z926,(R Z5215 u86 86),Z926,Z926⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6095 u52 52),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2942 57),Z7273,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R (R Z4190 u26 26) u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4260 u26 26) u90 90) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z978 28),(R Z5267 u86 86),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2024 u111 111),(R Z6677 u111 111),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z3029 57),Z7320,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4568,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1186,(R (R Z5379 u26 26) u90 90),Z1186,Z1186⟩,⟨(R u43 Z2212 43),(R Z6836 u111 111),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3425,(R Z7520 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4975 u78 78) u93 93),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1598,(R Z5563 u93 93),Z1598,Z1598⟩,⟨(R u121 Z2551 121),Z6938,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3689,(R Z7675 u111 111),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z748 71),(R Z5114 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1829 36),Z5834,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2827,Z7139,Z2827,Z2827⟩,⟨Z3875,(R Z7843 u111 111),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4298 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1021 u92 92),(R Z5296 u86 86),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2064,Z6740,Z2064,Z2064⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7384,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4663,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5403 u26 26) u90 90) u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2287 76),(R Z6866 u111 111),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3491,Z7574,Z3491,Z3491⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5037 u78 78) u115 115),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1698 65),Z5715,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6976,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3739,(R Z7721 u52 52),Z3739,Z3739⟩⟩,⟨⟨(R u1 Z817 1),Z5174,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1899,(R Z5854 u115 115),Z1899,Z1899⟩,⟨Z2866,Z7196,Z2866,Z2866⟩,(R (R (R Z4058 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4332,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R (R Z5317 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6777 u52 52),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7431 u111 111),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4906 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1386,(R Z5427 u93 93),Z1386,Z1386⟩,⟨Z2404,Z6886,Z2404,Z2404⟩,⟨Z3547,Z7607,Z3547,Z3547⟩⟩,⟨⟨Z621,(R Z5063 u86 86),Z621,Z621⟩,⟨Z1743,Z5751,Z1743,Z1743⟩,⟨(R (R Z2716 u100 100) u115 115),(R Z7025 u52 52),(R (R Z2716 u100 100) u115 115),(R (R Z2716 u100 100) u115 115)⟩,⟨Z3786,(R Z7785 u52 52),Z3786,Z3786⟩⟩,⟨⟨Z883,(R (R (R Z5198 u26 26) u86 86) u90 90),Z883,Z883⟩,⟨Z1937,Z5872,Z1937,Z1937⟩,⟨Z2911,(R Z7246 u52 52),Z2911,Z2911⟩,Z4162⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4402 u93 93) u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5337 u26 26) u90 90) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2166,Z6810,Z2166,Z2166⟩,⟨Z3372,Z7478,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4931 u78 78) u86 86),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1471 u30 30),(R Z5494 u115 115),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2498,Z6909,Z2498,Z2498⟩,⟨Z3613,(R Z7627 u111 111),Z3613,Z3613⟩⟩,⟨⟨Z705,(R (R (R Z5083 u26 26) u90 90) u115 115),Z705,Z705⟩,⟨(R u36 Z1771 36),Z5783,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7068,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3833,Z7818,Z3833,Z3833⟩⟩,⟨⟨Z943,(R Z5220 u86 86),Z943,Z943⟩,⟨(R u7 Z1984 7),Z6271,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2948 57),(R Z7281 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4214 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4234 u86 86) u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z964,(R (R Z5229 u86 86) u93 93),Z964,Z964⟩,⟨(R u7 Z1993 7),Z6425,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z7293,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z263,Z4524,Z263,Z263⟩,⟨(R u71 Z1158 71),(R (R Z5367 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2186 u122 122),(R Z6815 u111 111),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3382,Z7495,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4944 u26 26) u78 78) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1568,Z5504,Z1568,Z1568⟩,⟨(R (R Z2506 u110 110) u128 128),Z6919,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3658,Z7637,Z3658,Z3658⟩⟩,⟨⟨(R u7 Z716 7),(R Z5088 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5817,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u62 Z2777 62),Z7077,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3854,Z7823,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4282 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z997,(R Z5275 u86 86),Z997,Z997⟩,⟨(R u36 Z2035 36),(R Z6705 u111 111),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7334,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4624,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 Z1213 96),(R (R (R Z5392 u26 26) u90 90) u115 115),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u43 Z2245 43),Z6851,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3445,Z7541,Z3445,Z3445⟩⟩,⟨⟨(R Z514 u12 12),(R Z5010 u78 78),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5573 u93 93),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2579,Z6947,Z2579,Z2579⟩,⟨Z3712,(R Z7703 u52 52),Z3712,Z3712⟩⟩,⟨⟨(R Z780 u12 12),Z5146,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R u36 Z1842 36) u52 52),Z5840,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2836,Z7158,Z2836,Z2836⟩,⟨Z3880,(R (R Z7849 u52 52) u111 111),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4304 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,(R (R Z5303 u86 86) u115 115),Z1032,Z1032⟩,⟨(R Z2077 u100 100),Z6756,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7392 u111 111),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z334,(R Z4676 u115 115),Z334,Z334⟩,⟨(R u28 Z1346 28),(R (R (R Z5408 u26 26) u90 90) u115 115),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2316 u46 46),(R Z6872 u52 52),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3505,Z7584,Z3505,Z3505⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z5048 u78 78) u115 115),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1706,Z5736,Z1706,Z1706⟩,⟨Z2633,Z7003,Z2633,Z2633⟩,⟨Z3759,(R Z7731 u111 111),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z845 65),(R Z5184 u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1911,Z5860,Z1911,Z1911⟩,⟨(R Z2876 u115 115),Z7220,(R Z2876 u115 115),(R Z2876 u115 115)⟩,(R Z4096 u78 78)⟩⟩,⟨⟨⟨Z141,Z4347,Z141,Z141⟩,⟨Z1088,(R (R Z5323 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u121 Z2119 121),(R Z6791 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3325,(R Z7458 u111 111),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z366 71),(R Z4914 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1391 u92 92),Z5463,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u43 Z2413 43),Z6892,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3586,(R Z7615 u111 111),Z3586,Z3586⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5069 u86 86),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1757,Z5772,Z1757,Z1757⟩,⟨Z2723,(R Z7036 u52 52),Z2723,Z2723⟩,⟨Z3805,(R Z7800 u111 111),Z3805,Z3805⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R (R Z5204 u26 26) u86 86) u90 90),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1951,Z6029,Z1951,Z1951⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7263 u52 52),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,(R Z4172 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4248 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z969 u115 115),(R Z5258 u86 86),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1998,Z6471,Z1998,Z1998⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7301,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z269,Z4544,Z269,Z269⟩,⟨(R u71 Z1167 71),(R (R Z5371 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2194 43),(R Z6826 u111 111),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3388,Z7504,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4948 u26 26) u78 78) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1578 u32 32),(R Z5534 u93 93),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u57 Z2515 57),Z6925,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3670,Z7661,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z723 7),(R Z5104 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1817 u107 107) u115 115),Z5822,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R u62 Z2786 62),Z7101,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3861,(R Z7828 u52 52),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4288 u26 26) u90 90),Z35,Z35⟩,⟨Z1006,(R Z5288 u86 86),Z1006,Z1006⟩,⟨Z2044,Z6723,Z2044,Z2044⟩,⟨(R (R Z3069 u107 107) u115 115),Z7364,(R (R Z3069 u107 107) u115 115),(R (R Z3069 u107 107) u115 115)⟩⟩,⟨⟨(R u71 Z321 71),Z4645,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u96 Z1226 96),(R (R Z5396 u26 26) u90 90),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u36 Z2253 36),Z6858,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3458,(R Z7561 u111 111),Z3458,Z3458⟩⟩,⟨⟨(R Z545 u107 107),(R Z5018 u78 78),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u1 Z1666 1),(R Z5584 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2585,Z6963,Z2585,Z2585⟩,⟨Z3719,Z7712,Z3719,Z3719⟩⟩,⟨⟨(R u96 Z794 96),Z5153,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1874,(R Z5846 u115 115),Z1874,Z1874⟩,⟨Z2851,Z7177,Z2851,Z2851⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4308 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,(R Z5308 u86 86),Z1049,Z1049⟩,⟨(R Z2081 u100 100),(R Z6761 u111 111),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z3233 u64 64),Z7414,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4698 u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1351 28),(R (R Z5412 u26 26) u90 90),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z6878 u111 111),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3522,Z7599,Z3522,Z3522⟩⟩,⟨⟨Z599,(R Z5054 u78 78),Z599,Z599⟩,⟨Z1720,Z5741,Z1720,Z1720⟩,⟨(R Z2638 u52 52),Z7015,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3763,Z7771,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z853 65),Z5189,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1921,(R Z5864 u115 115),Z1921,Z1921⟩,⟨Z2888,(R Z7225 u52 52),Z2888,Z2888⟩,(R Z4124 u86 86)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4358,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1102 u30 30),(R (R (R Z5329 u26 26) u90 90) u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2136,Z6799,Z2136,Z2136⟩,⟨Z3335,Z7468,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R (R Z4921 u26 26) u78 78) u86 86) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R u28 (R (R Z1417 u12 12) u26 26) 28) u32 32),Z5471,(R (R u28 (R (R Z1417 u12 12) u26 26) 28) u32 32),(R (R u28 (R (R Z1417 u12 12) u26 26) 28) u32 32)⟩,⟨Z2461,Z6896,Z2461,Z2461⟩,⟨Z3594,Z7619,Z3594,Z3594⟩⟩,⟨⟨Z654,(R (R Z5073 u26 26) u90 90),Z654,Z654⟩,⟨(R Z1761 u100 100),Z5776,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2740,Z7055,Z2740,Z2740⟩,⟨Z3824,Z7804,Z3824,Z3824⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5211 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6079,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2938 57),Z7267,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4256 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,(R Z5264 u86 86),Z973,Z973⟩,⟨(R u71 Z2016 71),Z6639,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),Z7308,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z295 u78 78),Z4562,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1174 71),(R (R Z5376 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2206 43),Z6833,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3415,Z7515,Z3415,Z3415⟩⟩,⟨⟨Z458,(R Z4964 u78 78),Z458,Z458⟩,⟨(R u96 Z1586 96),(R (R Z5546 u93 93) u115 115),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u121 Z2541 121),(R Z6929 u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3677,(R Z7671 u52 52),Z3677,Z3677⟩⟩,⟨⟨(R u71 Z739 71),(R Z5111 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1823 36),(R Z5828 u115 115),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u62 Z2792 62),Z7117,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3868,Z7833,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4294 u26 26) u90 90) u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1015,(R Z5292 u86 86),Z1015,Z1015⟩,⟨Z2054,(R Z6729 u52 52),Z2054,Z2054⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7377,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4652,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R (R Z5400 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2280,Z6863,Z2280,Z2280⟩,⟨Z3472,Z7569,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z577 76),(R Z5032 u78 78),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u65 Z1692 65),Z5711,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,(R Z6969 u52 52),Z2596,Z2596⟩,⟨Z3735,Z7718,Z3735,Z3735⟩⟩,⟨⟨(R u96 Z804 96),Z5168,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1895,Z5851,Z1895,Z1895⟩,⟨Z2859,Z7190,Z2859,Z2859⟩,(R (R Z4053 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4312 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5312 u86 86),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u57 Z2089 57),Z6772,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7421 u52 52),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4727,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1381,(R (R Z5416 u26 26) u90 90),Z1381,Z1381⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z6883 u52 52),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3534,Z7604,Z3534,Z3534⟩⟩,⟨⟨Z611,(R Z5058 u86 86),Z611,Z611⟩,⟨(R u36 Z1727 36),Z5747,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2710,(R Z7020 u52 52),Z2710,Z2710⟩,⟨Z3780,(R Z7780 u52 52),Z3780,Z3780⟩⟩,⟨⟨Z864,(R (R (R Z5193 u26 26) u86 86) u90 90),Z864,Z864⟩,⟨Z1925,Z5869,Z1925,Z1925⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7235 u111 111),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R Z4136 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4368,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5334 u26 26) u90 90) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2160,(R Z6804 u52 52),Z2160,Z2160⟩,⟨Z3353,Z7474,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4927 u78 78) u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1464,(R Z5489 u115 115),Z1464,Z1464⟩,⟨(R (R Z2477 u46 46) u64 64),Z6900,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3609,Z7623,Z3609,Z3609⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5080 u26 26) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u43 (R u36 Z1767 36) 43),(R Z5780 u115 115),(R u43 (R u36 Z1767 36) 43),(R u43 (R u36 Z1767 36) 43)⟩,⟨Z2758,Z7063,Z2758,Z2758⟩,⟨Z3828,(R Z7813 u52 52),Z3828,Z3828⟩⟩,⟨⟨Z938,(R Z5216 u86 86),Z938,Z938⟩,⟨(R (R Z1976 u110 110) u118 118),Z6245,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z2943 57),(R Z7275 u111 111),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R (R Z4191 u26 26) u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4270 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z981 28),(R Z5270 u86 86),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2030,(R Z6683 u52 52),Z2030,Z2030⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7323,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4570 u115 115),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1195,(R (R Z5380 u26 26) u90 90),Z1195,Z1195⟩,⟨(R u43 Z2213 43),(R Z6837 u52 52),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3427,Z7533,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z470 76),(R Z5004 u78 78),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1605 u93 93),(R Z5564 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2556 u115 115),Z6939,(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3696,(R Z7676 u52 52),Z3696,Z3696⟩⟩,⟨⟨(R Z754 u111 111),Z5138,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u36 Z1831 36),Z5836,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2830,Z7145,Z2830,Z2830⟩,⟨Z3876,(R Z7844 u52 52),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4299 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1022 u92 92),(R Z5297 u86 86),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2070,Z6741,Z2070,Z2070⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7385 u111 111),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4668,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5404 u26 26) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6867 u52 52),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3498,(R Z7575 u111 111),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z585 76),(R Z5038 u78 78),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1700 65),Z5716,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6980 u52 52),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3741,Z7722,Z3741,Z3741⟩⟩,⟨⟨(R u1 Z823 1),(R Z5178 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1900,(R Z5856 u115 115),Z1900,Z1900⟩,⟨(R Z2872 u115 115),Z7202,(R Z2872 u115 115),(R Z2872 u115 115)⟩,(R (R (R Z4059 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4340,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1080,(R (R Z5319 u26 26) u90 90),Z1080,Z1080⟩,⟨(R u57 (R u43 Z2099 43) 57),Z6785,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3317,Z7437,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4907 u78 78) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1387,Z5457,Z1387,Z1387⟩,⟨(R u43 Z2406 43),Z6887,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3550,(R Z7609 u111 111),Z3550,Z3550⟩⟩,⟨⟨Z623,(R Z5065 u86 86),Z623,Z623⟩,⟨Z1744,Z5752,Z1744,Z1744⟩,⟨(R (R Z2717 u100 100) u115 115),Z7026,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,⟨Z3787,(R Z7789 u52 52),Z3787,Z3787⟩⟩,⟨⟨(R Z885 u26 26),(R (R (R Z5200 u26 26) u86 86) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1945 u46 46),Z6003,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2914,Z7258,Z2914,Z2914⟩,Z4164⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4408 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5338 u26 26) u90 90) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,Z6811,Z2171,Z2171⟩,⟨Z3373,(R Z7483 u111 111),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4935 u78 78) u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1472 u30 30),Z5495,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z6911,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,⟨Z3620,(R Z7628 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5084 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u43 (R u36 Z1773 36) 43),Z5784,(R u43 (R u36 Z1773 36) 43),(R u43 (R u36 Z1773 36) 43)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7069,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3835,Z7819,Z3835,Z3835⟩⟩,⟨⟨Z944,(R Z5221 u86 86),Z944,Z944⟩,⟨(R u7 Z1986 7),(R Z6281 u111 111),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),(R Z7284 u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4216 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4236 u86 86) u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z966 u115 115),(R (R Z5231 u86 86) u93 93),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u7 Z1995 7),Z6427,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z7294,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z266,Z4528,Z266,Z266⟩,⟨(R u71 Z1161 71),(R (R (R Z5368 u26 26) u90 90) u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6816 u52 52),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3384,Z7496,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4945 u26 26) u78 78) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1569,Z5507,Z1569,Z1569⟩,⟨Z2507,Z6920,Z2507,Z2507⟩,⟨Z3661,(R Z7641 u52 52),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z719 7),Z5092,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5818 u115 115),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u62 Z2780 62),Z7078,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3858,(R Z7824 u111 111),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4283 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1000,(R Z5276 u86 86),Z1000,Z1000⟩,⟨Z2038,Z6713,Z2038,Z2038⟩,⟨(R u121 Z3045 121),Z7337,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4628,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1215,(R (R Z5393 u26 26) u90 90),Z1215,Z1215⟩,⟨(R u43 (R u36 Z2247 36) 43),(R Z6854 u52 52),(R u43 (R u36 Z2247 36) 43),(R u43 (R u36 Z2247 36) 43)⟩,⟨Z3446,Z7546,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z520 76),(R Z5013 u78 78),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5574 u93 93),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R Z2581 u52 52),Z6953,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3713,Z7705,Z3713,Z3713⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5147,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R (R u36 Z1843 36) u52 52),Z5842,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨Z2839,(R Z7165 u52 52),Z2839,Z2839⟩,⟨Z3881,(R Z7851 u52 52),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4305 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,(R (R Z5304 u86 86) u115 115),Z1044,Z1044⟩,⟨(R Z2078 u100 100),Z6757,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3211,(R Z7396 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z335 7),Z4680,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1347 28),(R (R (R Z5409 u26 26) u90 90) u115 115),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2318 u46 46),Z6874,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3517,(R Z7585 u111 111),Z3517,Z3517⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5050 u78 78) u115 115),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1712,Z5737,Z1712,Z1712⟩,⟨(R Z2634 u52 52),Z7009,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3760,(R Z7732 u52 52),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z847 65),(R Z5186 u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1914,Z5861,Z1914,Z1914⟩,⟨(R Z2877 u115 115),Z7221,(R Z2877 u115 115),(R Z2877 u115 115)⟩,(R Z4108 u78 78)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4348,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1098 u30 30),(R (R Z5324 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2126 121),Z6793,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,Z7461,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z367 71),(R Z4915 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1392 u92 92),Z5466,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u43 Z2420 43),Z6893,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3589,(R Z7616 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5070 u86 86),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1758,Z5773,Z1758,Z1758⟩,⟨Z2729,Z7041,Z2729,Z2729⟩,⟨Z3806,(R Z7801 u52 52),Z3806,Z3806⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R (R (R Z5205 u26 26) u86 86) u90 90),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1954,Z6031,Z1954,Z1954⟩,⟨(R (R Z2930 u118 118) u128 128),Z7264,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4252 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z970,(R Z5260 u86 86),Z970,Z970⟩,⟨(R u71 Z2007 71),Z6577,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7302,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z270,Z4548,Z270,Z270⟩,⟨(R u71 Z1169 71),(R (R Z5372 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2196 43),(R Z6827 u52 52),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3390,Z7505,Z3390,Z3390⟩⟩,⟨⟨Z436,(R (R (R Z4949 u26 26) u78 78) u90 90),Z436,Z436⟩,⟨Z1579,(R Z5538 u93 93),Z1579,Z1579⟩,⟨(R u57 Z2518 57),Z6926,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3671,Z7662,Z3671,Z3671⟩⟩,⟨⟨(R u7 Z725 7),(R Z5108 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1819 36),(R Z5823 u115 115),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u62 Z2787 62),(R Z7105 u52 52),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3862,(R (R Z7830 u52 52) u111 111),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4290 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1008,(R Z5289 u86 86),Z1008,Z1008⟩,⟨(R u36 Z2047 36),Z6724,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3071,Z7371,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z322 71),Z4646,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1227,(R (R Z5397 u26 26) u90 90),Z1227,Z1227⟩,⟨Z2254,Z6859,Z2254,Z2254⟩,⟨Z3469,(R Z7562 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z573 76),(R Z5019 u78 78),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u1 Z1672 1),(R Z5585 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2586 u52 52),Z6964,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3721,Z7713,Z3721,Z3721⟩⟩,⟨⟨(R u96 (R u76 Z801 76) 96),Z5155,(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨Z1876,Z5847,Z1876,Z1876⟩,⟨Z2853,Z7179,Z2853,Z2853⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4309 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1062,(R Z5309 u86 86),Z1062,Z1062⟩,⟨(R Z2082 u100 100),(R Z6762 u52 52),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R Z3234 u64 64),Z7416,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4706 u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,(R (R Z5413 u26 26) u90 90),Z1358,Z1358⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z6879 u52 52),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3524,Z7601,Z3524,Z3524⟩⟩,⟨⟨Z602,(R Z5055 u78 78),Z602,Z602⟩,⟨(R u36 Z1723 36),Z5742,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2703,Z7016,Z2703,Z2703⟩,⟨Z3775,Z7776,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z854 65),Z5190,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1922,(R Z5866 u115 115),Z1922,Z1922⟩,⟨(R (R Z2899 u52 52) u64 64),Z7229,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,(R (R Z4126 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4359,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1129,(R (R (R Z5330 u26 26) u90 90) u93 93),Z1129,Z1129⟩,⟨Z2145,Z6800,Z2145,Z2145⟩,⟨Z3337,Z7469,Z3337,Z3337⟩⟩,⟨⟨Z386,(R (R Z4922 u78 78) u86 86),Z386,Z386⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),Z5472,(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨Z2463,Z6897,Z2463,Z2463⟩,⟨Z3595,(R Z7620 u111 111),Z3595,Z3595⟩⟩,⟨⟨Z657,(R (R (R Z5074 u26 26) u90 90) u93 93),Z657,Z657⟩,⟨(R Z1762 u100 100),Z5777,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2741,Z7060,Z2741,Z2741⟩,⟨Z3825,(R Z7806 u52 52),Z3825,Z3825⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z5212 u86 86),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R Z1973 u118 118),Z6081,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2939 57),(R Z7269 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4258 u26 26) u90 90) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z975 28),(R Z5265 u86 86),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2019 71),Z6673,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7309,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4564,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u71 Z1175 71),(R (R (R Z5377 u26 26) u90 90) u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2207 43),Z6834,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3422,Z7516,Z3422,Z3422⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4965 u78 78),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u96 Z1588 96),(R Z5549 u93 93),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u121 Z2542 121),Z6932,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3679,Z7672,Z3679,Z3679⟩⟩,⟨⟨(R u71 Z742 71),(R Z5112 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1825 36),(R Z5830 u115 115),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2825,Z7121,Z2825,Z2825⟩,⟨Z3873,(R Z7834 u111 111),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4295 u26 26) u90 90) u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1017 u92 92),(R Z5294 u86 86),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2058,Z6732,Z2058,Z2058⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z7380 u111 111),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4654 u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),(R (R Z5401 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2281 76),Z6864,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3473,Z7571,Z3473,Z3473⟩⟩,⟨⟨(R u76 Z579 76),(R Z5034 u78 78),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u65 Z1694 65),(R Z5712 u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,Z6974,Z2602,Z2602⟩,⟨Z3737,Z7719,Z3737,Z3737⟩⟩,⟨⟨Z811,Z5170,Z811,Z811⟩,⟨Z1897,Z5852,Z1897,Z1897⟩,⟨Z2860,Z7193,Z2860,Z2860⟩,(R (R Z4055 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4328,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R (R Z5313 u26 26) u90 90) u93 93),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u57 Z2091 57),Z6773,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7427,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4730,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1384,(R (R Z5417 u26 26) u90 90),Z1384,Z1384⟩,⟨(R u43 Z2402 43),Z6884,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3545,Z7605,Z3545,Z3545⟩⟩,⟨⟨Z615,(R (R Z5059 u86 86) u93 93),Z615,Z615⟩,⟨(R u36 Z1728 36),Z5748,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R (R Z2713 u100 100) u115 115),Z7022,(R (R Z2713 u100 100) u115 115),(R (R Z2713 u100 100) u115 115)⟩,⟨Z3782,Z7782,Z3782,Z3782⟩⟩,⟨⟨Z871,(R (R (R (R Z5194 u26 26) u86 86) u90 90) u93 93),Z871,Z871⟩,⟨Z1928,Z5870,Z1928,Z1928⟩,⟨(R (R Z2904 u52 52) u64 64),Z7242,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z4148⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4392 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R (R Z5335 u26 26) u90 90) u93 93) u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2162 u46 46),Z6807,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3355,Z7475,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4929 u78 78) u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1469 u30 30),Z5492,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6901,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3610,(R Z7624 u111 111),Z3610,Z3610⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5081 u26 26) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u36 Z1768 36),(R Z5781 u115 115),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2761,Z7064,Z2761,Z2761⟩,⟨Z3829,(R Z7816 u111 111),Z3829,Z3829⟩⟩,⟨⟨Z940,(R Z5218 u86 86),Z940,Z940⟩,⟨Z1977,Z6249,Z1977,Z1977⟩,⟨(R u57 Z2945 57),Z7278,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4192 u26 26) u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4271 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z982,(R Z5271 u86 86),Z982,Z982⟩,⟨(R u36 Z2031 36),Z6685,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u57 Z3031 57),Z7325,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4576,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1203 u32 32),(R (R Z5381 u26 26) u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2242,Z6848,Z2242,Z2242⟩,⟨Z3428,(R Z7537 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z481 76),(R Z5005 u78 78),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5565 u93 93),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2560,Z6940,Z2560,Z2560⟩,⟨Z3707,Z7677,Z3707,Z3707⟩⟩,⟨⟨Z758,Z5141,Z758,Z758⟩,⟨(R u36 Z1833 36),Z5837,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2831,Z7146,Z2831,Z2831⟩,⟨Z3877,(R (R Z7846 u52 52) u111 111),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4300 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R Z5300 u86 86),Z1023,Z1023⟩,⟨Z2071,Z6742,Z2071,Z2071⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7386 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4670,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,(R (R Z5405 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2295,Z6868,Z2295,Z2295⟩,⟨Z3500,(R Z7576 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z587 76),(R Z5039 u78 78),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1701 65),Z5729,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2612 u118 118) u122 122),Z6985,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3754,(R Z7727 u111 111),Z3754,Z3754⟩⟩,⟨⟨(R u1 Z830 1),Z5179,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1902,Z5857,Z1902,Z1902⟩,⟨(R Z2873 u115 115),Z7206,(R Z2873 u115 115),(R Z2873 u115 115)⟩,(R (R (R Z4060 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4342,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R (R Z5320 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u57 Z2100 57),Z6786,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3319,Z7438,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z363 71),(R Z4910 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1388 u92 92),(R Z5459 u115 115),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u43 Z2407 43),Z6888,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3581,Z7612,Z3581,Z3581⟩⟩,⟨⟨Z625,(R Z5066 u86 86),Z625,Z625⟩,⟨Z1746,Z5761,Z1746,Z1746⟩,⟨(R Z2718 u100 100),(R Z7028 u111 111),(R Z2718 u100 100),(R Z2718 u100 100)⟩,⟨Z3789,Z7797,Z3789,Z3789⟩⟩,⟨⟨(R Z888 u26 26),(R (R (R Z5201 u26 26) u86 86) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1948 u46 46),Z6005,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2923,Z7259,Z2923,Z2923⟩,Z4166⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4411 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5339 u26 26) u90 90) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,Z6812,Z2177,Z2177⟩,⟨Z3375,Z7490,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4936 u78 78) u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1473,Z5498,Z1473,Z1473⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z6912,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,⟨Z3627,(R (R Z7630 u52 52) u111 111),Z3627,Z3627⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5085 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u43 Z1776 43),Z5785,(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7074,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3837,(R Z7820 u111 111),Z3837,Z3837⟩⟩,⟨⟨Z945,(R (R Z5224 u86 86) u93 93),Z945,Z945⟩,⟨(R u7 Z1987 7),Z6325,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),(R Z7285 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4224 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4240 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u115 115),(R (R Z5232 u86 86) u93 93),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u7 Z1996 7),Z6431,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7299,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z267,Z4532,Z267,Z267⟩,⟨(R u71 Z1163 71),(R (R Z5369 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6822,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3385,(R Z7498 u111 111),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4946 u26 26) u78 78) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1574 u32 32),Z5508,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2509 57),Z6921,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,Z7653,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z720 7),(R Z5097 u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z5820,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨(R u62 Z2781 62),Z7089,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3859,(R Z7825 u52 52),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4284 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1002,(R Z5285 u86 86),Z1002,Z1002⟩,⟨(R u36 Z2041 36),Z6715,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z3048 121),(R Z7340 u111 111),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4636,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u96 Z1217 96),(R (R Z5394 u26 26) u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u43 Z2248 43),Z6856,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3447,Z7547,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z522 76),(R Z5015 u78 78),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1659,(R Z5576 u93 93),Z1659,Z1659⟩,⟨(R Z2582 u52 52),(R Z6957 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3716,Z7706,Z3716,Z3716⟩⟩,⟨⟨(R u96 (R u76 Z790 76) 96),Z5149,(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5844 u115 115),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2842,Z7174,Z2842,Z2842⟩,⟨Z3882,(R (R Z7852 u52 52) u111 111),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4306 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,(R (R Z5306 u86 86) u115 115),Z1046,Z1046⟩,⟨(R Z2079 u100 100),Z6758,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3231,Z7404,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z336 7),Z4684,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1349 28),(R (R (R Z5410 u26 26) u90 90) u115 115),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2320 u46 46),(R Z6875 u111 111),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3519,(R Z7586 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5052 u78 78),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u36 Z1715 36),(R Z5738 u115 115),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R Z2635 u52 52),Z7010,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3761,Z7769,Z3761,Z3761⟩⟩,⟨⟨(R u65 Z849 65),Z5187,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1919,Z5862,Z1919,Z1919⟩,⟨Z2878,Z7223,Z2878,Z2878⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4350 u115 115),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1100 u30 30),(R (R Z5325 u26 26) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2128 121),Z6795,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3327,Z7462,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z368 71),(R Z4917 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1403 28),(R Z5468 u115 115),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2425,Z6894,Z2425,Z2425⟩,⟨Z3591,Z7617,Z3591,Z3591⟩⟩,⟨⟨(R Z651 u93 93),(R Z5071 u86 86),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1759 u100 100),(R Z5774 u115 115),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2735,Z7047,Z2735,Z2735⟩,⟨Z3822,Z7802,Z3822,Z3822⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R Z5206 u26 26) u86 86) u90 90),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1957,Z6073,Z1957,Z1957⟩,⟨(R u57 Z2933 57),Z7265,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4254 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z971,(R Z5261 u86 86),Z971,Z971⟩,⟨(R u71 Z2010 71),Z6611,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,Z7303,Z3018,Z3018⟩⟩,⟨⟨Z286,Z4552,Z286,Z286⟩,⟨(R u71 Z1171 71),(R (R Z5374 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2198 43),Z6831,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3412,Z7506,Z3412,Z3412⟩⟩,⟨⟨Z440,(R (R (R Z4950 u26 26) u78 78) u90 90),Z440,Z440⟩,⟨(R u96 Z1584 96),(R Z5539 u93 93),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u57 Z2521 57),Z6927,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3672,(R Z7665 u52 52),Z3672,Z3672⟩⟩,⟨⟨(R u71 Z733 71),(R Z5109 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1820 36),Z5825,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u62 Z2789 62),Z7106,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3863,(R Z7831 u111 111),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4291 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1009,(R Z5290 u86 86),Z1009,Z1009⟩,⟨(R u36 Z2048 36),Z6725,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7372,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4648,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u96 Z1228 96),(R (R (R Z5398 u26 26) u90 90) u115 115),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u36 Z2256 36),(R Z6860 u111 111),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3470,(R (R Z7564 u52 52) u111 111),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z574 76),(R Z5020 u78 78),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1680,(R Z5586 u93 93),Z1680,Z1680⟩,⟨Z2589,Z6965,Z2589,Z2589⟩,⟨Z3722,(R Z7715 u111 111),Z3722,Z3722⟩⟩,⟨⟨(R u76 Z802 76),Z5156,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1879,Z5849,Z1879,Z1879⟩,⟨Z2854,Z7182,Z2854,Z2854⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4310 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5310 u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2083,Z6763,Z2083,Z2083⟩,⟨Z3255,Z7417,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z340 7),Z4712,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1378,(R (R Z5414 u26 26) u90 90),Z1378,Z1378⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R Z6881 u52 52) u111 111),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3528,(R Z7602 u111 111),Z3528,Z3528⟩⟩,⟨⟨Z605,(R Z5056 u78 78),Z605,Z605⟩,⟨(R u36 Z1724 36),(R Z5744 u115 115),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2705,Z7017,Z2705,Z2705⟩,⟨Z3776,Z7777,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z856 65),Z5191,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1923,(R Z5867 u115 115),Z1923,Z1923⟩,⟨(R (R Z2900 u52 52) u64 64),Z7232,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,(R (R Z4127 u26 26) u90 90)⟩⟩,⟨⟨⟨Z194,Z4362,Z194,Z194⟩,⟨(R u7 Z1132 7),(R (R (R Z5332 u26 26) u90 90) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2157 u46 46),Z6801,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3351,(R Z7471 u111 111),Z3351,Z3351⟩⟩,⟨⟨Z387,(R (R (R Z4923 u78 78) u86 86) u93 93),Z387,Z387⟩,⟨(R (R u28 (R (R Z1420 u12 12) u26 26) 28) u32 32),(R Z5483 u115 115),(R (R u28 (R (R Z1420 u12 12) u26 26) 28) u32 32),(R (R u28 (R (R Z1420 u12 12) u26 26) 28) u32 32)⟩,⟨Z2472,(R Z6898 u111 111),Z2472,Z2472⟩,⟨Z3596,(R Z7621 u52 52),Z3596,Z3596⟩⟩,⟨⟨Z663,(R (R Z5077 u26 26) u90 90),Z663,Z663⟩,⟨Z1763,Z5778,Z1763,Z1763⟩,⟨Z2744,Z7061,Z2744,Z2744⟩,⟨Z3826,Z7808,Z3826,Z3826⟩⟩,⟨⟨Z917,(R Z5214 u86 86),Z917,Z917⟩,⟨(R (R Z1974 u110 110) u118 118),Z6083,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2940 57),Z7272,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4259 u26 26) u90 90) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,(R Z5266 u86 86),Z976,Z976⟩,⟨(R u71 Z2022 71),Z6675,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),Z7314,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4566,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1182,(R (R Z5378 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u43 Z2210 43),Z6835,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3424,(R Z7519 u111 111),Z3424,Z3424⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4971 u78 78) u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u96 Z1589 96),(R Z5560 u93 93),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u121 Z2550 121),Z6933,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3682,Z7673,Z3682,Z3682⟩⟩,⟨⟨(R u71 Z745 71),(R Z5113 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1827 36),(R Z5831 u115 115),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2826,Z7122,Z2826,Z2826⟩,⟨Z3874,(R Z7842 u52 52),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4297 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1018 u92 92),(R Z5295 u86 86),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2059,Z6733,Z2059,Z2059⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7383,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4662,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),(R (R Z5402 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2284 76),Z6865,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3489,Z7572,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z581 76),(R Z5036 u78 78),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1695 65),Z5714,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6975,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3738,(R Z7720 u111 111),Z3738,Z3738⟩⟩,⟨⟨(R u1 Z814 1),Z5171,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1898,(R Z5853 u115 115),Z1898,Z1898⟩,⟨Z2865,Z7195,Z2865,Z2865⟩,(R (R Z4056 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4330,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R (R Z5316 u26 26) u90 90),Z1077,Z1077⟩,⟨(R u57 Z2093 57),(R Z6776 u111 111),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7428,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4905 u26 26) u78 78) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1385,(R Z5423 u93 93),Z1385,Z1385⟩,⟨Z2403,Z6885,Z2403,Z2403⟩,⟨Z3546,Z7606,Z3546,Z3546⟩⟩,⟨⟨Z620,(R Z5062 u86 86),Z620,Z620⟩,⟨Z1729,Z5750,Z1729,Z1729⟩,⟨(R (R Z2715 u100 100) u115 115),Z7023,(R (R Z2715 u100 100) u115 115),(R (R Z2715 u100 100) u115 115)⟩,⟨Z3784,(R Z7784 u111 111),Z3784,Z3784⟩⟩,⟨⟨Z877,(R (R (R Z5197 u26 26) u86 86) u90 90),Z877,Z877⟩,⟨Z1931,Z5871,Z1931,Z1931⟩,⟨Z2910,(R Z7245 u111 111),Z2910,Z2910⟩,Z4150⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4396 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5336 u26 26) u90 90) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2164,Z6809,Z2164,Z2164⟩,⟨Z3357,(R Z7476 u111 111),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4930 u78 78) u86 86),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1470 u30 30),Z5493,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6905,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3611,(R Z7625 u52 52),Z3611,Z3611⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5082 u26 26) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u43 (R u36 Z1770 36) 43),(R Z5782 u115 115),(R u43 (R u36 Z1770 36) 43),(R u43 (R u36 Z1770 36) 43)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7067,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3830,(R Z7817 u52 52),Z3830,Z3830⟩⟩,⟨⟨Z942,(R Z5219 u86 86),Z942,Z942⟩,⟨(R u7 Z1981 7),Z6269,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z7279,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4196 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4274 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z984 28),(R Z5273 u86 86),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2032,Z6687,Z2032,Z2032⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7326,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4578,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1205,(R (R Z5390 u26 26) u90 90),Z1205,Z1205⟩,⟨(R u43 Z2243 43),Z6849,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3441,Z7539,Z3441,Z3441⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5006 u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5566 u93 93),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2566,Z6941,Z2566,Z2566⟩,⟨Z3708,Z7681,Z3708,Z3708⟩⟩,⟨⟨Z773,Z5142,Z773,Z773⟩,⟨(R u36 Z1836 36),(R Z5838 u115 115),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2833,Z7152,Z2833,Z2833⟩,⟨Z3878,(R Z7847 u111 111),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4302 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,(R Z5301 u86 86),Z1025,Z1025⟩,⟨Z2072,(R Z6746 u52 52),Z2072,Z2072⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7387,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4672,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1343 28),(R (R Z5406 u26 26) u90 90),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2310,Z6869,Z2310,Z2310⟩,⟨Z3501,Z7581,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z590 76),(R Z5041 u78 78),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1703 65),Z5730,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2629,Z6986,Z2629,Z2629⟩,⟨Z3756,(R Z7728 u52 52),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z840 65),Z5182,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1903,Z5858,Z1903,Z1903⟩,⟨(R Z2874 u115 115),Z7209,(R Z2874 u115 115),(R Z2874 u115 115)⟩,(R Z4064 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4344,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1083,(R (R Z5321 u26 26) u90 90),Z1083,Z1083⟩,⟨(R u121 Z2115 121),Z6787,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3321,Z7454,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z364 71),(R Z4911 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1389 u92 92),Z5461,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u43 Z2408 43),Z6889,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3582,Z7613,Z3582,Z3582⟩⟩,⟨⟨Z638,(R Z5067 u86 86),Z638,Z638⟩,⟨Z1755,(R Z5763 u115 115),Z1755,Z1755⟩,⟨Z2719,(R Z7031 u111 111),Z2719,Z2719⟩,⟨Z3801,Z7798,Z3801,Z3801⟩⟩,⟨⟨Z894,(R (R (R Z5202 u26 26) u86 86) u90 90),Z894,Z894⟩,⟨(R Z1949 u46 46),Z6007,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2925 u118 118) u128 128),Z7261,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,Z4168⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5363 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6813,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3376,Z7492,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4937 u26 26) u78 78) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1553,(R Z5499 u115 115),Z1553,Z1553⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),(R Z6914 u111 111),(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,⟨Z3653,(R Z7632 u52 52),Z3653,Z3653⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5086 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1777,Z5787,Z1777,Z1777⟩,⟨(R Z2771 u125 125),Z7075,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3839,(R Z7821 u52 52),Z3839,Z3839⟩⟩,⟨⟨Z948,(R (R Z5227 u86 86) u93 93),Z948,Z948⟩,⟨(R u7 Z1990 7),Z6327,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),(R Z7287 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4228 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32046 ok32046)
