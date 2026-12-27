import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s35842 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424633) (lf 855771894291660832) (lf 90117)) (node (lf 90068884478223274941366282) (lf 7084369473998944649260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314768067) (lf 9150666049822886068324) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192058031) (lf 882786895388639240) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 80999653353768227677749252) (lf 12080701492) (lf 7305793452179133595690) (lf 80999653353768227677749252)) (node (lf 12550856883) (lf 8043645206227906461748) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 1103500665357533196) (lf 1761367) (lf 1761367)) (node (lf 2056427) (lf 118753161773064) (lf 2056427) (lf 2056427))) (node (node (lf 1220629) (lf 1080987064931844192) (lf 1220629) (lf 1220629)) (node (lf 12685058221) (lf 8043645209526441345082) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 1130512368859136032) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 8781505939988143390732) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 900814488306286620) (lf 1302559) (lf 1302559)) (node (lf 55530236715013) (lf 126457259802696) (lf 55530236715013) (lf 55530236715013)) (node (lf 15504023753) (lf 138003205521456) (lf 15504023753) (lf 15504023753)) (node (lf 3227973) (lf 8781587009179482718228) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597573) (lf 100064618266635) (lf 7305766425083811184672) (lf 1597573)) (node (lf 26941055131661) (lf 8855301941074556616748) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 134700240912392) (lf 5436465227) (lf 5436465227)) (node (lf 16175177937) (lf 972859988789870600) (lf 16175177937) (lf 16175177937))) (node (node (lf 1187975) (lf 981886982677020730) (lf 972891874627551280) (lf 1187975)) (node (lf 30239992635415) (lf 8265123228703135580212) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430036119) (lf 1130517865612050452) (lf 14430036119) (lf 14430036119)) (node (lf 210015244632126) (lf 972888576092618760) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 10256777044239291965446) (lf 10201579548) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 69823216705567) (lf 128655343566906) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859683) (lf 138001863180324) (lf 1859683) (lf 1859683)) (node (lf 3227941) (lf 7674539170375017906196) (lf 3227941) (lf 3227941))) (node (node (lf 1564831) (lf 1080962874132037660) (lf 1564831) (lf 1564831)) (node (lf 98531217785703672605851654) (lf 125358687682646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 1103492972534120516) (lf 1925227) (lf 1925227)) (node (lf 3178833) (lf 972859988789985302) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409392645) (lf 117657945825366) (lf 108856349163556) (lf 1409392645)) (node (lf 3288719399) (lf 8486484153190006341676) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 134703328296968) (lf 1712209) (lf 1712209)) (node (lf 2056419) (lf 891800691847462920) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 13422878792) (lf 8781623064364780814404) (lf 2214731789)) (node (lf 2039991) (lf 105565330604086) (lf 2039991) (lf 2039991)) (node (lf 136903762043033) (lf 1130514567211335702) (lf 136903762043033) (lf 136903762043033)) (node (lf 3293443) (lf 7674512144379207122956) (lf 3293443) (lf 3293443))) (node (node (lf 14563877015) (lf 963875883574804544) (lf 14563877015) (lf 14563877015)) (node (lf 175926223028272) (lf 1053944575842664506) (lf 175926223028272) (lf 175926223028272)) (node (lf 8634112179769926238370) (lf 138001863180326) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522861) (lf 882786895388786708) (lf 3522861) (lf 3522861))) (node (node (lf 1008894837821472912) (lf 900825483422728220) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 48933703852103) (lf 131956428636256) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224435015574619766954) (lf 1130517869235929162) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3539297) (lf 7453376400973216923670) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1630343) (lf 128649974218763) (lf 891817184522125350) (lf 1630343)) (node (lf 62125695672337) (lf 7379517383576880857140) (lf 62125695672337) (lf 62125695672337)) (node (lf 16175079633) (lf 1103469879031496716) (lf 16175079633) (lf 16175079633)) (node (lf 8523800631) (lf 107756703236104) (lf 8523800631) (lf 8523800631))) (node (node (lf 5570207763) (lf 15435874315) (lf 5570207763) (lf 5570207763)) (node (lf 105016045559979) (lf 131953610063926) (lf 105016045559979) (lf 105016045559979)) (node (lf 794715) (lf 1103490770692259866) (lf 794715) (lf 794715)) (node (lf 3244301) (lf 7231844329804901122060) (lf 3244301) (lf 3244301))) (node (node (lf 120409073901723) (lf 1053962169773539418) (lf 120409073901723) (lf 120409073901723)) (node (lf 5570617411) (lf 8634103152771341254720) (lf 5570617411) (lf 5570617411)) (node (lf 65428391780391) (lf 1103496269324222506) (lf 65428391780391) (lf 65428391780391)) (node (lf 3391803) (lf 7305766418486741418004) (lf 3391803) (lf 3391803))) (node (node (lf 10773348927599370608674) (lf 15435874332) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14564335817) (lf 16107159664) (lf 14564335817) (lf 14564335817)) (node (lf 62129856929839) (lf 76968364179464) (lf 62129856929839) (lf 62129856929839)) (node (lf 3244399) (lf 972862187813257242) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 548871) (lf 3539321) (lf 972865486348124192) (lf 548871)) (node (lf 102815948431523) (lf 819749698637578284) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027415693) (lf 1053968765098475622) (lf 14027415693) (lf 14027415693)) (node (lf 8855513644349823500462) (lf 972858889278226440) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11611021453) (lf 98965375664180) (lf 7969885246033140170794) (lf 11611021453)) (node (lf 12550824083) (lf 109963242962996) (lf 12550824083) (lf 12550824083)) (node (lf 14564384979) (lf 1103469879568367636) (lf 14564384979) (lf 14564384979)) (node (lf 2056429) (lf 936853181466918920) (lf 2056429) (lf 2056429))) (node (node (lf 1243022085866012676) (lf 125352782102539) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 35738356244527) (lf 9150449853951027707962) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332287299617) (lf 1130517866417356832) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195163) (lf 7969885229540465754124) (lf 3195163) (lf 3195163))) (node (node (lf 2080595991) (lf 1035922479140667420) (lf 2080595991) (lf 2080595991)) (node (lf 15369543875) (lf 13422805064) (lf 15369543875) (lf 15369543875)) (node (lf 1974503) (lf 1130511271360757822) (lf 1974503) (lf 1974503)) (node (lf 3227975) (lf 7969687076654419230742) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 123154362793995) (lf 7453367399271520305184) (lf 1204363)) (node (lf 1351106279510458380) (lf 8043681230626878980140) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 134700912082952) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 84665616777224) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 1080966172666970123) (lf 7969876249829001691198) (lf 1302667)) (node (lf 11437512784544503578646) (lf 1053941277307781172) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348809) (lf 134700241027094) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248952545) (lf 1071975465952673800) (lf 17248952545) (lf 17248952545))) (node (node (lf 118208171548823) (lf 94568201568300) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115691405487) (lf 8265123232001670463546) (lf 106115691405487) (lf 106115691405487)) (node (lf 6778806307) (lf 138002265882660) (lf 6778806307) (lf 6778806307)) (node (lf 3227943) (lf 720657307461222420) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293663) (lf 864791188308672540) (lf 53330676293663) (lf 53330676293663)) (node (lf 127008023060679) (lf 136353804124246) (lf 127008023060679) (lf 127008023060679)) (node (lf 1630363545429098538) (lf 1130522266879852612) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3277139) (lf 972859988790001686) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630683653) (lf 136349643497592) (lf 936853181466918948) (lf 4630683653)) (node (lf 4228243499) (lf 8486511174787770613804) (lf 4228243499) (lf 4228243499)) (node (lf 53331750363153) (lf 134703730999304) (lf 53331750363153) (lf 53331750363153)) (node (lf 1859763) (lf 1071944679626637320) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 109959619084299) (lf 8781623065464292442182) (lf 3288473609)) (node (lf 1482905) (lf 8855301946572114755638) (lf 1482905) (lf 1482905)) (node (lf 1008925627905540248) (lf 1130534358420930582) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3449251) (lf 675616912335618060) (lf 3449251) (lf 3449251))) (node (node (lf 972865490711134356) (lf 105563317846080) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 106115691421857) (lf 8633977051981774651456) (lf 106115691421857) (lf 106115691421857)) (node (lf 195719848542244) (lf 138002265882662) (lf 195719848542244) (lf 195719848542244)) (node (lf 3260721) (lf 1071938082556919828) (lf 3260721) (lf 3260721))) (node (node (lf 2617548835) (lf 1053947873035026460) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 128658162139236) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941739) (lf 1130534361910591562) (lf 1941739) (lf 1941739)) (node (lf 3457381) (lf 7969903249436533407766) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1188989884648439812) (lf 819749699241558060) (lf 936856480001851430) (lf 1188989884648439812)) (node (lf 11216124826914795126800) (lf 8855256909476329340980) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353681) (lf 134699569954828) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712130775) (lf 118753161691144) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422773267) (lf 16107044875) (lf 3422773267) (lf 3422773267)) (node (lf 105015911276699) (lf 9150566945342316298294) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101288663) (lf 1130517866014703642) (lf 15101288663) (lf 15101288663)) (node (lf 3211535) (lf 7969714092754625363980) (lf 3211535) (lf 3211535))) (node (node (lf 981886983952621706) (lf 1053968766843306086) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 13356277955) (lf 8855473088855513284672) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219110) (lf 1130534359763107882) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3244351) (lf 7305793440084505690132) (lf 3244351) (lf 3244351))) (node (node (lf 30239724199971) (lf 1032220) (lf 30239724199971) (lf 30239724199971)) (node (lf 58829979639883) (lf 1117010363788755030) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324327) (lf 891789696731021320) (lf 69826438324327) (lf 69826438324327)) (node (lf 3408241) (lf 972862187813339162) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 286739) (lf 3359103) (lf 936836688792305696) (lf 286739)) (node (lf 129205167022243) (lf 8043618180232095678508) (lf 129205167022243) (lf 129205167022243)) (node (lf 15906513037) (lf 9150666053121420951658) (lf 15906513037) (lf 15906513037)) (node (lf 1974385) (lf 82465788182536) (lf 1974385) (lf 1974385))) (node (node (lf 647185) (lf 1053942375476805643) (lf 1071961172301299760) (lf 647185)) (node (lf 169328347856932) (lf 123157382692916) (lf 169328347856932) (lf 169328347856932)) (node (lf 16577667287) (lf 134700106907668) (lf 16577667287) (lf 16577667287)) (node (lf 2105533) (lf 909834881834975240) (lf 2105533) (lf 2105533))) (node (node (lf 810731505810817156) (lf 128651921178730) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35738356211743) (lf 8855337977568157040698) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272225) (lf 16441983012) (lf 15101272225) (lf 15101272225)) (node (lf 3178785) (lf 7453160227091591118868) (lf 3178785) (lf 3178785))) (node (node (lf 10805829783) (lf 819754091852234780) (lf 10805829783) (lf 10805829783)) (node (lf 1026930679425286276) (lf 8855473093253559795784) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175112393) (lf 1130514569895690302) (lf 16175112393) (lf 16175112393)) (node (lf 3408201) (lf 7305631311597431685142) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597587) (lf 9060728843) (lf 7674737335355692335136) (lf 1597587)) (node (lf 103365704237196) (lf 123156845821996) (lf 103365704237196) (lf 103365704237196)) (node (lf 1712335) (lf 16441982984) (lf 1712335) (lf 1712335)) (node (lf 2023669) (lf 936833390257324040) (lf 2023669) (lf 2023669))) (node (node (lf 1433735) (lf 1008911878707740736) (lf 7969903271426765963326) (lf 1433735)) (node (lf 12819292311) (lf 102266795671606) (lf 12819292311) (lf 12819292311)) (node (lf 1549291054346977352) (lf 134700241125398) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3162371) (lf 666609713080860684) (lf 3162371) (lf 3162371))) (node (node (lf 6715326495144419672198) (lf 12215058486) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7084410014100092207262) (lf 981886981804605498) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7181459523) (lf 134706147213348) (lf 7181459523) (lf 7181459523)) (node (lf 3162411) (lf 7969714097152671875092) (lf 3162411) (lf 3162411))) (node (node (lf 87046201075363972919820304) (lf 1116992771199516700) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8486430125394151096454) (lf 126458467762266) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407546245347) (lf 1130514570432561222) (lf 131407546245347) (lf 131407546245347)) (node (lf 3277145) (lf 936831191234248726) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221666949) (lf 102258473926667) (lf 936857579513495588) (lf 13221666949)) (node (lf 7449600047) (lf 9150620983040286703660) (lf 7449600047) (lf 7449600047)) (node (lf 12396716473473078771728) (lf 134704670638088) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007269) (lf 107756703219720) (lf 2007269) (lf 2007269))) (node (node (lf 5436219409) (lf 14630838362) (lf 5436219409) (lf 5436219409)) (node (lf 2039961) (lf 8043681236124437119030) (lf 2039961) (lf 2039961)) (node (lf 1794139) (lf 137999044345882) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 7969669056758351577100) (lf 3178761) (lf 3178761))) (node (node (lf 50029725442067) (lf 15033630816) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953559201) (lf 123158187999296) (lf 12953559201) (lf 12953559201)) (node (lf 15369789637) (lf 138003205521446) (lf 15369789637) (lf 15369789637)) (node (lf 3391797) (lf 7674611227969055965204) (lf 3391797) (lf 3391797))) (node (node (lf 6644097059) (lf 981894675969933340) (lf 6644097059) (lf 6644097059)) (node (lf 12101460473106039095304) (lf 128658296356966) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16175177901) (lf 1130534362313244752) (lf 16175177901) (lf 16175177901)) (node (lf 3424615) (lf 720660605325017114) (lf 3424615) (lf 3424615)))) (node (node (node (lf 221195) (lf 1053936879865249836) (lf 972886377069330470) (lf 221195)) (node (lf 3691421747) (lf 102266661453876) (lf 3691421747) (lf 3691421747)) (node (lf 5839151171) (lf 137998104920076) (lf 5839151171) (lf 5839151171)) (node (lf 1117028512710705334) (lf 891806189405683720) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12013707411) (lf 1032199) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150619963546) (lf 1035927978309894198) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101255839) (lf 137999446999072) (lf 15101255839) (lf 15101255839)) (node (lf 3326223) (lf 936825693676027916) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236557) (lf 128653062029418) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 9150639008433912496192) (lf 13624729795) (lf 13624729795)) (node (lf 16577847527) (lf 138001863180336) (lf 16577847527) (lf 16577847527)) (node (lf 3408193) (lf 8781532965983954173972) (lf 3408193) (lf 3408193))) (node (node (lf 10847144907794593103878) (lf 136347898544156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175328519692063694858) (lf 1035947769519194202) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 69826438291535) (lf 1071933684510195720) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539313) (lf 7453376403172240179226) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 882793492458635296) (lf 1106053)) (node (lf 8633913990596238000266) (lf 837764097147093036) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129756332376204) (lf 134699569741832) (lf 129756332376204) (lf 129756332376204)) (node (lf 202317723467824) (lf 882787994900283400) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 385055) (lf 12482723847) (lf 909835981346619440) (lf 385055)) (node (lf 12148170901) (lf 131953475846196) (lf 12148170901) (lf 12148170901)) (node (lf 135804250415255) (lf 1103489670777962516) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153058959936815292) (lf 936857579513495560) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 47832447049751) (lf 131950456062064) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638576148527) (lf 119859250413626) (lf 34638576148527) (lf 34638576148527)) (node (lf 141302345441489) (lf 16844718116) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293473) (lf 693635709025861652) (lf 3293473) (lf 3293473))) (node (node (lf 12819095707) (lf 12080021532) (lf 12819095707) (lf 12819095707)) (node (lf 47834058006599) (lf 1080973870188331080) (lf 47834058006599) (lf 47834058006599)) (node (lf 2040049) (lf 1130522266477199422) (lf 2040049) (lf 2040049)) (node (lf 3244363) (lf 82466593603606) (lf 3244363) (lf 3244363)))) (node (node (node (lf 872488965) (lf 109961364430920) (lf 7969930276531855818784) (lf 872488965)) (node (lf 1062952877763674252) (lf 131952938975276) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040714443) (lf 16442064904) (lf 16040714443) (lf 16040714443)) (node (lf 2056439) (lf 765699900402040840) (lf 2056439) (lf 2056439))) (node (node (lf 1695919) (lf 1080969472745799744) (lf 7969885260326791331908) (lf 1695919)) (node (lf 1499317) (lf 8633913996089433210934) (lf 1499317) (lf 1499317)) (node (lf 123709622509769) (lf 1130511268676403222) (lf 123709622509769) (lf 123709622509769)) (node (lf 3227907) (lf 7010429357724455305228) (lf 3227907) (lf 3227907))) (node (node (lf 10268893333) (lf 12483493946) (lf 10268893333) (lf 10268893333)) (node (lf 864796144030826654) (lf 9150620990736868098106) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007363) (lf 16844718118) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 936830091722522644) (lf 3309867) (lf 3309867))) (node (node (lf 106113677861009) (lf 12482723868) (lf 106113677861009) (lf 106113677861009)) (node (lf 1646665) (lf 14630764634) (lf 1646665) (lf 1646665)) (node (lf 131407411765419) (lf 1130522267014070342) (lf 131407411765419) (lf 131407411765419)) (node (lf 3342685) (lf 7305793441184017317910) (lf 3342685) (lf 3342685)))) (node (node (node (lf 188423) (lf 229387) (lf 1071975465952673828) (lf 188423)) (node (lf 130854635823274) (lf 1080958477025542188) (lf 130854635823274) (lf 130854635823274)) (node (lf 16174948559) (lf 1103463281961631756) (lf 16174948559) (lf 16174948559)) (node (lf 8121147479) (lf 118753161674760) (lf 8121147479) (lf 8121147479))) (node (node (lf 114359947894924) (lf 15033524320) (lf 114359947894924) (lf 114359947894924)) (node (lf 1414164371814629418) (lf 123157516910646) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14698569931) (lf 137999044444186) (lf 14698569931) (lf 14698569931)) (node (lf 3293449) (lf 7969687071156861091852) (lf 3293449) (lf 3293449))) (node (node (lf 85232590831888008332066826) (lf 16107372656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 131954281152576) (lf 4765294659) (lf 4765294659)) (node (lf 61029808365639) (lf 1130507971483648042) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359031) (lf 909808493555744788) (lf 3359031) (lf 3359031))) (node (node (lf 55528894275619) (lf 14362001436) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027399367) (lf 131957099724906) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 675616911396012040) (lf 1957999) (lf 1957999)) (node (lf 3441003) (lf 891797393312612378) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1269899) (lf 837768490630152203) (lf 1071975465952673830) (lf 1269899)) (node (lf 3959840803) (lf 8855274923874838855732) (lf 3959840803) (lf 3959840803)) (node (lf 14430134467) (lf 1130512367516958732) (lf 14430134467) (lf 14430134467)) (node (lf 206716307161176) (lf 107756703318024) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161207443) (lf 1117010364392734806) (lf 14161207443) (lf 14161207443)) (node (lf 12685107381) (lf 1080963974583681078) (lf 12685107381) (lf 12685107381)) (node (lf 123159933796510) (lf 137999447097376) (lf 123159933796510) (lf 123159933796510)) (node (lf 3277077) (lf 936825693676109836) (lf 3277077) (lf 3277077))) (node (node (lf 18143888187405) (lf 810742494416699420) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 117661166649416) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 138002265882672) (lf 135805726941383) (lf 135805726941383)) (node (lf 3547567) (lf 8781541973183208931348) (lf 3547567) (lf 3547567))) (node (node (lf 32438747504683) (lf 98967589650476) (lf 32438747504683) (lf 32438747504683)) (node (lf 15772278987) (lf 1080983765792981082) (lf 15772278987) (lf 15772278987)) (node (lf 110621361574202983892762670) (lf 81366276538376) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3473779) (lf 8781623041275036631066) (lf 3473779) (lf 3473779)))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 882793492458536992) (lf 155653)) (node (lf 90068884532267569981440010) (lf 100067101294636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478159274122) (lf 1080989263351119972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994831) (lf 891794094777597960) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 9887580933094851559428) (lf 12080021515) (lf 7969876238833885413418) (lf 9887580933094851559428)) (node (lf 12282388643) (lf 8486367063997741006900) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 1103512759985618956) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056411) (lf 882809985133166600) (lf 2056411) (lf 2056411))) (node (node (lf 29139004465171) (lf 1117015861950873696) (lf 29139004465171) (lf 29139004465171)) (node (lf 864795044787683500) (lf 8486367067296275890234) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 6510288977) (lf 1103492970118201376) (lf 6510288977) (lf 6510288977)) (node (lf 3293463) (lf 7305793435686459179020) (lf 3293463) (lf 3293463))) (node (node (lf 2214846491) (lf 11543085084) (lf 2214846491) (lf 2214846491)) (node (lf 1459205866317692932) (lf 128656283091016) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1892581) (lf 134706147213360) (lf 1892581) (lf 1892581)) (node (lf 3342661) (lf 8781623037976501747732) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204359) (lf 105562176487435) (lf 7674701306558673305632) (lf 1204359)) (node (lf 24741897609229) (lf 9150449846254446313516) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 137998775795720) (lf 5436465223) (lf 5436465223)) (node (lf 17248952529) (lf 1071939182068416520) (lf 17248952529) (lf 17248952529))) (node (node (lf 1302673) (lf 1008908580172857402) (lf 1071975465952673840) (lf 1302673)) (node (lf 34638307581975) (lf 9150566944242804670516) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577650839) (lf 1130534358286712852) (lf 16577650839) (lf 16577650839)) (node (lf 17249018097) (lf 1071967769371164680) (lf 17249018097) (lf 17249018097))) (node (node (lf 84023517546408279781031942) (lf 11543969836) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 96111964126363120197550110) (lf 131953878499386) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 134703462531108) (lf 6913040483) (lf 6913040483)) (node (lf 3309861) (lf 7969687075554907602964) (lf 3309861) (lf 3309861))) (node (node (lf 1318945) (lf 1116991671687872540) (lf 1318945) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 126458199326806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076604459) (lf 1103496271069052996) (lf 61030076604459) (lf 61030076604459)) (node (lf 3211601) (lf 882787994900414486) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483134469) (lf 123155503964256) (lf 114354578391076) (lf 2483134469)) (node (lf 4228259887) (lf 8634058105779951190060) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412361) (lf 138001863180296) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056403) (lf 909815090625380360) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 13422362635) (lf 7969903275824812474438) (lf 3288473613)) (node (lf 16711606425) (lf 8043645207327418089526) (lf 16711606425) (lf 16711606425)) (node (lf 123709622395033) (lf 1103496267982045206) (lf 123709622395033) (lf 123709622395033)) (node (lf 3318163) (lf 7969660049559096819724) (lf 3318163) (lf 3318163))) (node (node (lf 10805780629) (lf 981890282084319296) (lf 10805780629) (lf 10805780629)) (node (lf 175926223028256) (lf 1080966173606936634) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876069) (lf 134703462531110) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 891794094777745428) (lf 3178801) (lf 3178801))) (node (node (lf 1008911880453079184) (lf 12885426204) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535120453641) (lf 136354475212896) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444022773874507946) (lf 1103500669518282826) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3375461) (lf 7674737329858134196246) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1188959098322862084) (lf 131948911755275) (lf 972881979022753830) (lf 1188959098322862084)) (node (lf 62126769446929) (lf 100067638165556) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101206673) (lf 1130491476795719692) (lf 15101206673) (lf 15101206673)) (node (lf 7986798679) (lf 108856349081608) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 15704580202) (lf 1812127763) (lf 1812127763)) (node (lf 105016045559963) (lf 136351656640566) (lf 105016045559963) (lf 105016045559963)) (node (lf 745501) (lf 1130512368456482842) (lf 745501) (lf 745501)) (node (lf 3260685) (lf 7305631306099873546252) (lf 3260685) (lf 3260685))) (node (node (lf 120409073868947) (lf 1053965468308422752) (lf 120409073868947) (lf 120409073868947)) (node (lf 6644359235) (lf 8855464081656258527296) (lf 6644359235) (lf 6644359235)) (node (lf 61029808136231) (lf 1130517867088445482) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440955) (lf 7674701299961603538964) (lf 3440955) (lf 3440955))) (node (node (lf 10773348923200854310916) (lf 15704342556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 972891882211819716) (lf 16644030584) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 69826572574823) (lf 765688905285599240) (lf 69826572574823) (lf 69826572574823)) (node (lf 3285391) (lf 7305676349792728727578) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 87964151758880) (lf 155659)) (node (lf 129204227498147) (lf 7084387488397454164012) (lf 129204227498147) (lf 129204227498147)) (node (lf 13624713357) (lf 9150666050922397696102) (lf 13624713357) (lf 13624713357)) (node (lf 1080995317913600174) (lf 1071938082556772360) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 11610988677) (lf 837769590141796363) (lf 7969903260431649685546) (lf 11610988677)) (node (lf 6863008549520194945170) (lf 900818889976905780) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748167) (lf 134700106809364) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056381) (lf 972881979022753800) (lf 2056381) (lf 2056381))) (node (node (lf 810731505810817156) (lf 1053968763756265483) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35738356244511) (lf 864793391492759610) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401054597152) (lf 1103500666699710496) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244315) (lf 675621310516346900) (lf 3244315) (lf 3244315))) (node (node (lf 4228112411) (lf 1053936877918584860) (lf 4228112411) (lf 4228112411)) (node (lf 15369576645) (lf 9150566955237920948296) (lf 15369576645) (lf 15369576645)) (node (lf 2040039) (lf 1103490773108179006) (lf 2040039) (lf 2040039)) (node (lf 3260743) (lf 720658406167543830) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 126452897726475) (lf 7674728328156437577760) (lf 1335435)) (node (lf 1351104630041640972) (lf 900814491930394668) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731143) (lf 137999446966280) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 882790193923571720) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 12885426183) (lf 7453376422963449479230) (lf 1433739)) (node (lf 11437512780695877238806) (lf 1080962875072053300) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769431) (lf 137998775910422) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248952513) (lf 5534689831825006821388) (lf 17248952513) (lf 17248952513))) (node (node (lf 118209782161559) (lf 12080840756) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115691405471) (lf 8486484160886587736122) (lf 106115691405471) (lf 106115691405471)) (node (lf 7181492323) (lf 134704133701668) (lf 7181492323) (lf 7181492323)) (node (lf 3260711) (lf 7305631310497920057364) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293661) (lf 900819985864507420) (lf 53330676293661) (lf 53330676293661)) (node (lf 127008023044291) (lf 14362329174) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545428901930) (lf 1103512763743715396) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3359063) (lf 7674611229068567592982) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630814725) (lf 10201653374) (lf 972881979022753828) (lf 4630814725)) (node (lf 7449468971) (lf 9150593961442522431532) (lf 7449468971) (lf 7449468971)) (node (lf 62127843385361) (lf 138002265882632) (lf 62127843385361) (lf 62127843385361)) (node (lf 1728691) (lf 93461307228168) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 14362001415) (lf 8781623067663315697738) (lf 5435957257)) (node (lf 2039989) (lf 9150449851752004452406) (lf 2039989) (lf 2039989)) (node (lf 1117012018962432152) (lf 1103469879971020826) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3482023) (lf 675616912469835788) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 13423018056) (lf 1269787) (lf 1269787)) (node (lf 12953575585) (lf 900825487046672448) (lf 12953575585) (lf 12953575585)) (node (lf 1603336999258325028) (lf 134704133701670) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309873) (lf 765693303735009300) (lf 3309873) (lf 3309873))) (node (node (lf 2885984291) (lf 1080969471201902620) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 131956697071716) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726061) (lf 1103500669920936016) (lf 15906726061) (lf 15906726061)) (node (lf 3539301) (lf 7969930271034297679894) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1188989885118226438) (lf 864785695515344940) (lf 972885277557686310) (lf 1188989885118226438)) (node (lf 91882494649641645491191824) (lf 819754096684089396) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8855446076609906933904) (lf 137998104838156) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577781975) (lf 130849265991688) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570256915) (lf 16643981319) (lf 5570256915) (lf 5570256915)) (node (lf 105015911211163) (lf 981884782781349942) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101288655) (lf 1130522264061280282) (lf 15101288655) (lf 15101288655)) (node (lf 3244303) (lf 972854491231846412) (lf 3244303) (lf 3244303))) (node (node (lf 981886983751221386) (lf 1117019161626607718) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13624713411) (lf 9150620994035402981440) (lf 13624713411) (lf 13624713411)) (node (lf 13208400238163494748198) (lf 134702925594672) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3309887) (lf 7453367392674450538516) (lf 3309887) (lf 3309887))) (node (node (lf 56628540137507) (lf 981902372551442460) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829979607107) (lf 8634103167064992415834) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076833871) (lf 909804095508938760) (lf 61030076833871) (lf 61030076833871)) (node (lf 3441009) (lf 7969849208440028119066) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548883) (lf 3383707) (lf 972865486348140576) (lf 548883)) (node (lf 6862972516324592599178) (lf 8486340038001930223660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15906414733) (lf 1080992561886003306) (lf 15906414733) (lf 15906414733)) (node (lf 62129856716849) (lf 82465922400264) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 253963) (lf 1080963973643681803) (lf 891820483057057840) (lf 253963)) (node (lf 169328347856916) (lf 125356405981236) (lf 169328347856916) (lf 169328347856916)) (node (lf 14564384919) (lf 137998641790996) (lf 14564384919) (lf 14564384919)) (node (lf 2007277) (lf 936856480001851400) (lf 2007277) (lf 2007277))) (node (node (lf 98966046916740) (lf 128651317035019) (lf 98966046916740) (lf 98966046916740)) (node (lf 69823350956087) (lf 9150485882748046737466) (lf 69823350956087) (lf 69823350956087)) (node (lf 17248821457) (lf 16844636196) (lf 17248821457) (lf 17248821457)) (node (lf 3211553) (lf 7674521155976508391444) (lf 3211553) (lf 3211553))) (node (node (lf 12819112095) (lf 837768490630152220) (lf 12819112095) (lf 12819112095)) (node (lf 1630279) (lf 1035937873914544200) (lf 1630279) (lf 1630279)) (node (lf 1974501) (lf 1103496270666399806) (lf 1974501) (lf 1974501)) (node (lf 3457353) (lf 7674566193072293806102) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597603) (lf 10201653276) (lf 7969885240535582031904) (lf 1597603)) (node (lf 129754989961386) (lf 125355869110316) (lf 129754989961386) (lf 129754989961386)) (node (lf 16040730831) (lf 16844636168) (lf 16040730831) (lf 16040730831)) (node (lf 2007267) (lf 972862187813158920) (lf 2007267) (lf 2007267))) (node (node (lf 1695879) (lf 1008911876090232843) (lf 7969930293024530235454) (lf 1695879)) (node (lf 16577388695) (lf 7896044233139708969014) (lf 16577388695) (lf 16577388695)) (node (lf 1549304248956297302) (lf 137998776008726) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3187075) (lf 666609713215078412) (lf 3187075) (lf 3187075))) (node (node (lf 7895918115861830975622) (lf 981884784526180406) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864796144299327662) (lf 1008908579568877626) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15772459235) (lf 138004682096676) (lf 15772459235) (lf 15772459235)) (node (lf 3195179) (lf 8781370836397368541204) (lf 3195179) (lf 3195179))) (node (node (lf 10625756967207516225552) (lf 100064014286876) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8486466154191170060422) (lf 128657491050586) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407546245323) (lf 1103496271203270726) (lf 131407546245323) (lf 131407546245323)) (node (lf 3342681) (lf 972859988790083606) (lf 3342681) (lf 3342681)))) (node (node (node (lf 107762072780933) (lf 105557411463179) (lf 972886377069330468) (lf 107762072780933)) (node (lf 12819226795) (lf 1035922480751755308) (lf 12819226795) (lf 12819226795)) (node (lf 101553901350691461298454544) (lf 138003205521416) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007221) (lf 108856349065224) (lf 2007221) (lf 2007221))) (node (node (lf 10805715085) (lf 14630469643) (lf 10805715085) (lf 10805715085)) (node (lf 1116998272919437464) (lf 900819989488533558) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 6107586635) (lf 137999044362266) (lf 6107586635) (lf 6107586635)) (node (lf 3211529) (lf 8781325796003048243212) (lf 3211529) (lf 3211529))) (node (node (lf 50031738724379) (lf 15302066276) (lf 50031738724379) (lf 50031738724379)) (node (lf 17248559265) (lf 125357211287616) (lf 17248559265) (lf 17248559265)) (node (lf 15906676933) (lf 134706147213350) (lf 15906676933) (lf 15906676933)) (node (lf 3424565) (lf 7969759133148945661972) (lf 3424565) (lf 3424565))) (node (node (lf 12013887651) (lf 1035937872303685660) (lf 12013887651) (lf 12013887651)) (node (lf 114912455614661) (lf 131956831289446) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941733) (lf 1103512765085892696) (lf 1941733) (lf 1941733)) (node (lf 3457383) (lf 7231844337501482516506) (lf 3457383) (lf 3457383)))) (node (node (node (lf 352267) (lf 1053936880133685292) (lf 1071965570347876390) (lf 352267)) (node (lf 3959857203) (lf 7896044232040197341236) (lf 3959857203) (lf 3959857203)) (node (lf 5839151123) (lf 1130507969470382092) (lf 5839151123) (lf 5839151123)) (node (lf 2039929) (lf 936842186350477320) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 1106046) (lf 14161191059) (lf 14161191059)) (node (lf 9224218816401005428890) (lf 9150639002936354357302) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14698602703) (lf 134700912132128) (lf 14698602703) (lf 14698602703)) (node (lf 3178773) (lf 972854491231862796) (lf 3178773) (lf 3178773))) (node (node (lf 2214830107) (lf 1117024659184746608) (lf 2214830107) (lf 2214830107)) (node (lf 14161600707) (lf 1053947874377547840) (lf 14161600707) (lf 14161600707)) (node (lf 16040911047) (lf 134703462531120) (lf 16040911047) (lf 16040911047)) (node (lf 3440961) (lf 7453376399873705295892) (lf 3440961) (lf 3440961))) (node (node (lf 10847144912193109417990) (lf 6715425585324827770924) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12175328519691862294538) (lf 8855491117547673960538) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 110620845065368920025317422) (lf 675621309442588680) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3359091) (lf 7674737332057157451802) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 891800691847594016) (lf 1138821)) (node (lf 8633913991695749628042) (lf 7379562415175108132908) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129755929673868) (lf 137998104625160) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175194349) (lf 891795194289242120) (lf 16175194349) (lf 16175194349))) (node (node (lf 647199) (lf 12483354682) (lf 936857579513495600) (lf 647199)) (node (lf 12685058197) (lf 136351522422836) (lf 12685058197) (lf 12685058197)) (node (lf 14430134471) (lf 1103490770289606676) (lf 14430134471) (lf 14430134471)) (node (lf 210015244697710) (lf 972886377069330440) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 10256632915856606773254) (lf 1245212) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576148511) (lf 123157785346106) (lf 34638576148511) (lf 34638576148511)) (node (lf 123709622460577) (lf 134702925594660) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326241) (lf 693635709696950292) (lf 3326241) (lf 3326241))) (node (node (lf 1302683) (lf 981883680853491740) (lf 1302683) (lf 1302683)) (node (lf 56630151028807) (lf 1117002667207360584) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974473) (lf 1130534361105285182) (lf 1974473) (lf 1974473)) (node (lf 3260747) (lf 882787994900398102) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1409359877) (lf 1245319) (lf 8781623044573571514400) (lf 1409359877)) (node (lf 129754989961356) (lf 136350985551916) (lf 129754989961356) (lf 129754989961356)) (node (lf 1695943) (lf 16844718088) (lf 1695943) (lf 1695943)) (node (lf 2023651) (lf 87964151709704) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581133446) (lf 1080969471201902603) (lf 8781541999571487998020) (lf 7600842271574581133446)) (node (lf 1581239) (lf 8855274924974350483510) (lf 1581239) (lf 1581239)) (node (lf 136904298930391) (lf 1103490770423824406) (lf 136904298930391) (lf 136904298930391)) (node (lf 3252619) (lf 7231790286609372577804) (lf 3252619) (lf 3252619))) (node (node (lf 119307280507029) (lf 1053944577587494970) (lf 119307280507029) (lf 119307280507029)) (node (lf 860289795624386718) (lf 1035930177333149754) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007331) (lf 134702925594662) (lf 15504007331) (lf 15504007331)) (node (lf 3391789) (lf 972858889278357524) (lf 3391789) (lf 3391789))) (node (node (lf 123705863905425) (lf 981886979388424220) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535120453701) (lf 125359358771296) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444023324234498250) (lf 1103512763877933126) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3318163) (lf 7674728322658879438870) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 1138716) (lf 108856349163558) (lf 319495)) (node (lf 62126769446959) (lf 1116987274044571692) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085573321) (lf 1130484879725854732) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 93461307244552) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 15301927012) (lf 1204243) (lf 1204243)) (node (lf 1414164371814629402) (lf 125356540198966) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14698569883) (lf 1130507970409906202) (lf 14698569883) (lf 14698569883)) (node (lf 3326217) (lf 720652908609404940) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 16644243576) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 136352327729216) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365607) (lf 1130511270018580522) (lf 61029808365607) (lf 61029808365607)) (node (lf 3424567) (lf 936830091722620948) (lf 3424567) (lf 3424567))) (node (node (lf 55528894341157) (lf 14630469660) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270279) (lf 136355146301546) (lf 14564270279) (lf 14564270279)) (node (lf 62129856929895) (lf 693631310173929480) (lf 62129856929895) (lf 62129856929895)) (node (lf 3457387) (lf 972862187813240858) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1400971) (lf 837768496066019380) (lf 891806189405732906) (lf 1400971)) (node (lf 12550840499) (lf 837768495193604148) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 1103492968776024076) (lf 14430134419) (lf 14430134419)) (node (lf 25233924184) (lf 108856349163528) (lf 25233924184) (lf 25233924184))) (node (node (lf 12013756563) (lf 117656804900950) (lf 12013756563) (lf 12013756563)) (node (lf 12685107373) (lf 1116992771602710582) (lf 12685107373) (lf 12685107373)) (node (lf 123159933730974) (lf 1130507970812559392) (lf 123159933730974) (lf 123159933730974)) (node (lf 3162391) (lf 972854491231944716) (lf 3162391) (lf 3162391))) (node (node (lf 2214830101) (lf 819749693805658140) (lf 2214830101) (lf 2214830101)) (node (lf 8338874188302428700867) (lf 119860189937736) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720846534) (lf 134704133701680) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457347) (lf 7969903248337021779988) (lf 3457347) (lf 3457347))) (node (node (lf 58827831877675) (lf 8855247897879028072492) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698504387) (lf 1117012562812010586) (lf 14698504387) (lf 14698504387)) (node (lf 132507192090855) (lf 81366410756104) (lf 132507192090855) (lf 132507192090855)) (node (lf 3252619) (lf 87963480653856) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 891800691847495712) (lf 286725)) (node (lf 102816082665643) (lf 8264961094718503436332) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027415749) (lf 8855491124144743727206) (lf 14027415749) (lf 14027415749)) (node (lf 1080995317913796814) (lf 909808493555515400) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 9887652990688889487364) (lf 1008905281637974068) (lf 7453376411968333201450) (lf 9887652990688889487364)) (node (lf 12282388627) (lf 8633941016587685855284) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 1130534357749841932) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056379) (lf 891817184522125320) (lf 2056379) (lf 2056379))) (node (node (lf 29139004465157) (lf 1080989262411497483) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564735) (lf 8633941019886220738618) (lf 1564735) (lf 1564735)) (node (lf 6510288929) (lf 1130514567882424352) (lf 6510288929) (lf 6510288929)) (node (lf 3326231) (lf 7969876222341210996748) (lf 3326231) (lf 3326231))) (node (node (lf 2214846487) (lf 981879282806915100) (lf 2214846487) (lf 2214846487)) (node (lf 1459221259480481796) (lf 131954818023496) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712081639) (lf 138004682096688) (lf 16712081639) (lf 16712081639)) (node (lf 3162439) (lf 7305604289999667413014) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335431) (lf 109960223064075) (lf 7969849211738563002400) (lf 1335431)) (node (lf 26941055082509) (lf 864785694911365164) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 134700509380616) (lf 7449747535) (lf 7449747535)) (node (lf 1153054011731837136) (lf 720660604922314760) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1433745) (lf 1053944576446644282) (lf 7305793463174249873470) (lf 1433745)) (node (lf 65424633159703) (lf 981883683269722164) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 1130488178931875862) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249018081) (lf 972891874627551240) (lf 17249018081) (lf 17249018081))) (node (node (lf 100615582834835) (lf 1053936881006100524) (lf 100615582834835) (lf 100615582834835)) (node (lf 96114251522628260181950494) (lf 136351925076026) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181475939) (lf 138001997414436) (lf 7181475939) (lf 7181475939)) (node (lf 3162407) (lf 720657306790133780) (lf 3162407) (lf 3162407))) (node (node (lf 35736342749213) (lf 98964502642716) (lf 35736342749213) (lf 35736342749213)) (node (lf 98531217821735768226848774) (lf 128657222615126) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 58830516477995) (lf 1130517868833275972) (lf 58830516477995) (lf 58830516477995)) (node (lf 3244369) (lf 891795194289373206) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 126454038847590) (lf 118753161773092) (lf 4630618117)) (node (lf 7449485359) (lf 981879285223211052) (lf 7449485359) (lf 7449485359)) (node (lf 62127843434569) (lf 134703462531080) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056371) (lf 936836688792256520) (lf 2056371) (lf 2056371))) (node (node (lf 5435957261) (lf 963880280480464968) (lf 8781560015069509140550) (lf 5435957261)) (node (lf 1581237) (lf 8486367065097252634678) (lf 1581237) (lf 1581237)) (node (lf 136904298930329) (lf 1130517865746268182) (lf 136904298930329) (lf 136904298930329)) (node (lf 3326211) (lf 8781316788803793485836) (lf 3326211) (lf 3326211))) (node (node (lf 14563877013) (lf 1053947876122378304) (lf 14563877013) (lf 14563877013)) (node (lf 175926222913568) (lf 1116994970625966138) (lf 175926222913568) (lf 175926222913568)) (node (lf 55531981545509) (lf 138001997414438) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211569) (lf 909808493555662868) (lf 3211569) (lf 3211569))) (node (node (lf 8265006124671624741008) (lf 981890277923356700) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 48933166964745) (lf 15033417824) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177963) (lf 1130522267282505802) (lf 16175177963) (lf 16175177963)) (node (lf 3391845) (lf 7969885235038023893014) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9740205138888510980100) (lf 136348502523932) (lf 1071961172301299750) (lf 9740205138888510980100)) (node (lf 11215908654132681342992) (lf 8043600170231632674868) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16174948497) (lf 134699569938444) (lf 16174948497) (lf 16174948497)) (node (lf 7986798647) (lf 111055640772616) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422740499) (lf 15704342539) (lf 3422740499) (lf 3422740499)) (node (lf 103916399648939) (lf 12214845494) (lf 103916399648939) (lf 103916399648939)) (node (lf 794653) (lf 1103492969715548186) (lf 794653) (lf 794653)) (node (lf 3293453) (lf 7453205258689818394636) (lf 3293453) (lf 3293453))) (node (node (lf 837756402512576650) (lf 123155503890528) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5570650179) (lf 1026926276613275712) (lf 5570650179) (lf 5570650179)) (node (lf 65427854647335) (lf 1103500667370799146) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473723) (lf 7969849205141493235732) (lf 3473723) (lf 3473723))) (node (node (lf 10773348927598900822020) (lf 16107044892) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 9150621006130030886998) (lf 1663051) (lf 1663051)) (node (lf 62129856897103) (lf 76969035268104) (lf 62129856897103) (lf 62129856897103)) (node (lf 3309935) (lf 7969759136447480545306) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286731) (lf 3219847) (lf 882793492458553376) (lf 286731)) (node (lf 129205167038635) (lf 7379535393577343860780) (lf 129205167038635) (lf 129205167038635)) (node (lf 15906513093) (lf 1080990362862747750) (lf 15906513093) (lf 15906513093)) (node (lf 1080995317645164718) (lf 693636807732150280) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 774698310208405636) (lf 12214919222) (lf 891817184522125360) (lf 774698310208405636)) (node (lf 1482805) (lf 117659824472116) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 134700106825748) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105589) (lf 1071961172301299720) (lf 2105589) (lf 2105589))) (node (node (lf 83572884127876) (lf 1117019160485757030) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823350956091) (lf 109963645616186) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101272273) (lf 1103512761327796256) (lf 15101272273) (lf 15101272273)) (node (lf 3277083) (lf 6272568606372032331796) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 1080958476085461020) (lf 4228112407) (lf 4228112407)) (node (lf 13490495621) (lf 981894678385999944) (lf 13490495621) (lf 13490495621)) (node (lf 1892553) (lf 1130512370872401982) (lf 1892553) (lf 1892553)) (node (lf 3293511) (lf 720658406301761558) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 131950455947275) (lf 7969876233336327274528) (lf 1597579)) (node (lf 1351106279510409228) (lf 117659287601196) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027448523) (lf 16441966600) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 891797393312530440) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 12886007872) (lf 7674737351848366751806) (lf 1695883)) (node (lf 12819292339) (lf 7084387493895012302902) (lf 12819292339) (lf 12819292339)) (node (lf 66526426882121) (lf 137998775926806) (lf 66526426882121) (lf 66526426882121)) (node (lf 17248821441) (lf 5682263784414951669772) (lf 17248821441) (lf 17248821441))) (node (node (lf 100615985488019) (lf 1053941279052611636) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911309487) (lf 8634058113476532584506) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913024067) (lf 138002668584996) (lf 6913024067) (lf 6913024067)) (node (lf 3309863) (lf 7453205263087864905748) (lf 3309863) (lf 3309863))) (node (node (lf 10625612834976808796176) (lf 12214255644) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 127008023109831) (lf 123159932829786) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630361895557480490) (lf 1130534361507938372) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3178841) (lf 882787994900496406) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10000375941) (lf 98965106622492) (lf 1071961172301299748) (lf 10000375941)) (node (lf 4228243495) (lf 8634112148975479734316) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502259728) (lf 134704133701640) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9224480056518695862450) (lf 3221520392) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288604689) (lf 14362402902) (lf 8781623070961850581072) (lf 3288604689)) (node (lf 1581209) (lf 864791192469504054) (lf 1581209) (lf 1581209)) (node (lf 9150593986187843141784) (lf 1130491477735243802) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3547567) (lf 7305586270103599759372) (lf 3547567) (lf 3547567))) (node (node (lf 32437673631771) (lf 14362542166) (lf 32437673631771) (lf 32437673631771)) (node (lf 17248559295) (lf 117660629778496) (lf 17248559295) (lf 17248559295)) (node (lf 1603336999258325028) (lf 138002668584998) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3326257) (lf 7231889370199221420052) (lf 3326257) (lf 3326257))) (node (node (lf 2886000675) (lf 105561572507676) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852041) (lf 136354743648356) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177957) (lf 1130522267685158992) (lf 16175177957) (lf 16175177957)) (node (lf 3359079) (lf 8781623039076013375510) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1138699) (lf 11543830572) (lf 909835981346619430) (lf 1138699)) (node (lf 11216124835161333678096) (lf 7084387492795500675124) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1728595) (lf 1130496974353940492) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 93461709930504) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 16644104312) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029098) (lf 8855464076158700388406) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101288607) (lf 1130534358689366042) (lf 15101288607) (lf 15101288607)) (node (lf 3260687) (lf 765688905285812236) (lf 3260687) (lf 3260687))) (node (node (lf 8043618172539877081226) (lf 126454038773862) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161584323) (lf 1035933475868033088) (lf 14161584323) (lf 14161584323)) (node (lf 16040911075) (lf 138001460478000) (lf 16040911075) (lf 16040911075)) (node (lf 3350935) (lf 7674728321559367811092) (lf 3350935) (lf 3350935))) (node (node (lf 56628540203047) (lf 1035953265466703900) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175256455500754599946) (lf 8634112174264247173210) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 69826438324303) (lf 936825693675814920) (lf 69826438324303) (lf 69826438324303)) (node (lf 3457393) (lf 8781505947684724785178) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 548899) (lf 3408255) (lf 7305676353091263610912) (lf 548899)) (node (lf 8633859947400709554314) (lf 8633913990591875072044) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129756332376260) (lf 1117021358905032810) (lf 129756332376260) (lf 129756332376260)) (node (lf 202317723713616) (lf 765694402843820040) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 385035) (lf 100064014286859) (lf 936856480001851440) (lf 385035)) (node (lf 169328347742228) (lf 126455917625396) (lf 169328347742228) (lf 169328347742228)) (node (lf 135804250415303) (lf 1103486372243030036) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007229) (lf 972885277557686280) (lf 2007229) (lf 2007229))) (node (node (lf 98966248267908) (lf 128652189614186) (lf 98966248267908) (lf 98966248267908)) (node (lf 69823350956079) (lf 900822188511789114) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101206689) (lf 138000118136868) (lf 15101206689) (lf 15101206689)) (node (lf 3244321) (lf 7969669061156398088212) (lf 3244321) (lf 3244321))) (node (node (lf 1319071) (lf 864790088797028380) (lf 1319071) (lf 1319071)) (node (lf 47833655337027) (lf 8855491107652069310536) (lf 47833655337027) (lf 47833655337027)) (node (lf 2040037) (lf 1130517868430622782) (lf 2040037) (lf 2040037)) (node (lf 3162443) (lf 7969714098252183502870) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7158066364012550996100) (lf 94568201642028) (lf 7674755349754201849888) (lf 7158066364012550996100)) (node (lf 129753983303820) (lf 126455380754476) (lf 129753983303820) (lf 129753983303820)) (node (lf 13893198023) (lf 134701583253512) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 87963346403336) (lf 2007251) (lf 2007251))) (node (node (lf 1433759) (lf 1053947873035026443) (lf 7453376426261984362564) (lf 1433759)) (node (lf 135802505322647) (lf 8043618185729653817398) (lf 135802505322647) (lf 135802505322647)) (node (lf 1549304248486510664) (lf 1130507970141470742) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3195139) (lf 6272559594774731063308) (lf 3195139) (lf 3195139))) (node (node (lf 7896026205551489900678) (lf 1116992773347541046) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 864796144299327646) (lf 8634112156672061128762) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15369789603) (lf 138000118136870) (lf 15369789603) (lf 15369789603)) (node (lf 3244331) (lf 882786895388770324) (lf 3244331) (lf 3244331))) (node (node (lf 10625756967207516209168) (lf 864793387331960860) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 8486466157489772093574) (lf 131956025983066) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407411962059) (lf 1130517868967493702) (lf 131407411962059) (lf 131407411962059)) (node (lf 3178845) (lf 7305766419586253045782) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1105927) (lf 229383) (lf 1071965570347876388) (lf 1105927)) (node (lf 16040452267) (lf 8855491092258906521644) (lf 16040452267) (lf 16040452267)) (node (lf 14027448521) (lf 134706147213320) (lf 14027448521) (lf 14027448521)) (node (lf 8523817079) (lf 111055640756232) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940557) (lf 14630871130) (lf 14026940557) (lf 14026940557)) (node (lf 1531963) (lf 117659958689846) (lf 1531963) (lf 1531963)) (node (lf 6107586587) (lf 1130496975293464602) (lf 6107586587) (lf 6107586587)) (node (lf 3227913) (lf 693631310979350540) (lf 3227913) (lf 3227913))) (node (node (lf 50031738740763) (lf 15436284006) (lf 50031738740763) (lf 50031738740763)) (node (lf 1153027620231151776) (lf 126456722931776) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1099008066820260036) (lf 138004682096678) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473717) (lf 882786895388868628) (lf 3473717) (lf 3473717))) (node (node (lf 15235113123) (lf 1053952271081603100) (lf 15235113123) (lf 15235113123)) (node (lf 119310502125765) (lf 136354877866086) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676909) (lf 1130534362850115672) (lf 15906676909) (lf 15906676909)) (node (lf 3359083) (lf 7305631313796454940698) (lf 3359083) (lf 3359083)))) (node (node (node (lf 614411) (lf 1116987274648551468) (lf 972888576092618790) (lf 614411)) (node (lf 3557187603) (lf 8043618184630142189620) (lf 3557187603) (lf 3557187603)) (node (lf 12470404365078690807826) (lf 1103489670241091596) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 206716307161176) (lf 972870983906312200) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10403111059) (lf 1032203) (lf 10403111059) (lf 10403111059)) (node (lf 9224227823600260169882) (lf 1053942376819408950) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123159933796558) (lf 137999447015456) (lf 123159933796558) (lf 123159933796558)) (node (lf 3195157) (lf 7305676342096147333132) (lf 3195157) (lf 3195157))) (node (node (lf 15944730714125) (lf 131951596912752) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 1080969472141819968) (lf 15235342531) (lf 15235342531)) (node (lf 16577781959) (lf 138001997414448) (lf 16577781959) (lf 16577781959)) (node (lf 3473729) (lf 7674737328758622568468) (lf 3473729) (lf 3473729))) (node (node (lf 88859811120685952352403462) (lf 6862999537914772619308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 9150639022727563657306) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110621361578709332567638062) (lf 693635708220506120) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3391859) (lf 7969885237237047148570) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204357) (lf 10201653259) (lf 936836688792387616) (lf 1204357)) (node (lf 1417261) (lf 105564659515436) (lf 1417261) (lf 1417261)) (node (lf 129756332327052) (lf 134700106678280) (lf 129756332327052) (lf 129756332327052)) (node (lf 17248952559) (lf 909809593067159560) (lf 17248952559) (lf 17248952559))) (node (node (lf 647215) (lf 12482723851) (lf 972886377069330480) (lf 647215)) (node (lf 1098981675319574676) (lf 12080627764) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14430134423) (lf 1103492969312894996) (lf 14430134423) (lf 14430134423)) (node (lf 1720444884563640382) (lf 1071965570347876360) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10256777031044682629126) (lf 117657945423900) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 69823216705591) (lf 125356808634426) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345441441) (lf 138001460477988) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178789) (lf 7010456383720266088468) (lf 3178789) (lf 3178789))) (node (node (lf 12819095703) (lf 1008905279020367900) (lf 12819095703) (lf 12819095703)) (node (lf 56630687899719) (lf 119861129461846) (lf 56630687899719) (lf 56630687899719)) (node (lf 2040009) (lf 1103490773510832196) (lf 2040009) (lf 2040009)) (node (lf 3293515) (lf 891795194289356822) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483101701) (lf 1245195) (lf 108856349081636) (lf 2483101701)) (node (lf 1433647) (lf 11543756844) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 134702925594632) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 855771894291628040) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 1116998269764829248) (lf 7969903274725300846660) (lf 1187857)) (node (lf 12953510041) (lf 9150422830154240180278) (lf 12953510041) (lf 12953510041)) (node (lf 123709622509721) (lf 1130512368188047382) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260675) (lf 7305577262904345001996) (lf 3260675) (lf 3260675))) (node (node (lf 10805780631) (lf 102264782962746) (lf 10805780631) (lf 10805780631)) (node (lf 1581121) (lf 8855491099955487916090) (lf 1581121) (lf 1581121)) (node (lf 15772442819) (lf 138001460477990) (lf 15772442819) (lf 15772442819)) (node (lf 3440941) (lf 765693303332323348) (lf 3440941) (lf 3440941))) (node (node (lf 123708011454617) (lf 1008908577555300380) (lf 123708011454617) (lf 123708011454617)) (node (lf 48933166964805) (lf 126458870415456) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224444023324234498218) (lf 1130534361642156102) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3490145) (lf 7969876227838769135638) (lf 3490145) (lf 3490145)))) (node (node (node (lf 581639) (lf 123154362794012) (lf 114354578391078) (lf 581639)) (node (lf 35737416605713) (lf 6863008549512073887796) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206729) (lf 1103466580496564236) (lf 15101206729) (lf 15101206729)) (node (lf 8523800679) (lf 3221536776) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 15301640203) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371814563866) (lf 126456051843126) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14698504347) (lf 1103489671180615706) (lf 14698504347) (lf 14698504347)) (node (lf 3178765) (lf 720652908743622668) (lf 3178765) (lf 3178765))) (node (node (lf 102815008776339) (lf 1245310) (lf 102815008776339) (lf 102815008776339)) (node (lf 5570601027) (lf 12885934144) (lf 5570601027) (lf 5570601027)) (node (lf 56631493189671) (lf 1130512369530224682) (lf 56631493189671) (lf 56631493189671)) (node (lf 3522871) (lf 972858889278455828) (lf 3522871) (lf 3522871))) (node (node (lf 55528894275589) (lf 15033171996) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027399365) (lf 15704506474) (lf 14027399365) (lf 14027399365)) (node (lf 69826572574827) (lf 720652908340805640) (lf 69826572574827) (lf 69826572574827)) (node (lf 3539307) (lf 891797393312628762) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1663115) (lf 864790088797028363) (lf 972870983906361386) (lf 1663115)) (node (lf 12148170915) (lf 7379562419573154644020) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 1103496267310956556) (lf 14698569923) (lf 14698569923)) (node (lf 2105593) (lf 111055640854536) (lf 2105593) (lf 2105593))) (node (node (lf 14161240211) (lf 1026940568519524363) (lf 14161240211) (lf 14161240211)) (node (lf 12953559221) (lf 7379562422871689527354) (lf 12953559221) (lf 12953559221)) (node (lf 123159665295518) (lf 1103489671583268896) (lf 123159665295518) (lf 123159665295518)) (node (lf 3211543) (lf 7305766414088694906892) (lf 3211543) (lf 3211543))) (node (node (lf 2214830093) (lf 837764092583575580) (lf 2214830093) (lf 2214830093)) (node (lf 1613893) (lf 123158724870216) (lf 1613893) (lf 1613893)) (node (lf 16175128805) (lf 138002668585008) (lf 16175128805) (lf 16175128805)) (node (lf 3178821) (lf 8781559987581718446100) (lf 3178821) (lf 3178821))) (node (node (lf 58827831861283) (lf 810742499382820908) (lf 58827831861283) (lf 58827831861283)) (node (lf 15772246211) (lf 8855473108646722584676) (lf 15772246211) (lf 15772246211)) (node (lf 132507192090831) (lf 81367081844744) (lf 132507192090831) (lf 132507192090831)) (node (lf 3375481) (lf 765699900402073632) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 936836688792289312) (lf 548869)) (node (lf 129204361732267) (lf 8633895976193365557292) (lf 129204361732267) (lf 129204361732267)) (node (lf 15906513099) (lf 9150639029324633423974) (lf 15906513099) (lf 15906513099)) (node (lf 1080995317913796782) (lf 936830091722391560) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9731940485) (lf 1116991672695062580) (lf 7674737340853250474026) (lf 9731940485)) (node (lf 12550824099) (lf 864790092957876276) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713788998) (lf 1103464382010146836) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2105595) (lf 909831583300042760) (lf 2105595) (lf 2105595))) (node (node (lf 1243008891726479364) (lf 1117018060974129252) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 35738356244535) (lf 8855301948771138011194) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510223393) (lf 1103496268653133856) (lf 6510223393) (lf 6510223393)) (node (lf 3162395) (lf 7674737324360576057356) (lf 3162395) (lf 3162395))) (node (node (lf 4228128799) (lf 1008900880973791260) (lf 4228128799) (lf 4228128799)) (node (lf 13490495683) (lf 136352864600136) (lf 13490495683) (lf 13490495683)) (node (lf 16175128777) (lf 1103489673596534846) (lf 16175128777) (lf 16175128777)) (node (lf 3211591) (lf 7674539171474529533974) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 117656804573195) (lf 7305793446681575456800) (lf 1597575)) (node (lf 1351106279510458404) (lf 109962706092076) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5302214727) (lf 137999044263944) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 84664945688584) (lf 974947) (lf 974947))) (node (node (lf 1695889) (lf 1053944576715079738) (lf 7674728344649111994430) (lf 1695889)) (node (lf 11437512784544503578662) (lf 1035926878798266420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777753) (lf 1130491477466808342) (lf 1777753) (lf 1777753)) (node (lf 17249018049) (lf 1071971067906097160) (lf 17249018049) (lf 17249018049))) (node (node (lf 100615985504407) (lf 1116987275789402156) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115691405495) (lf 12483280954) (lf 106115691405495) (lf 106115691405495)) (node (lf 6778806339) (lf 134703730999332) (lf 6778806339) (lf 6778806339)) (node (lf 3211559) (lf 6272613642368306118676) (lf 3211559) (lf 3211559))) (node (node (lf 53328528793629) (lf 837769590141796380) (lf 53328528793629) (lf 53328528793629)) (node (lf 98531217821735768159698950) (lf 131955757547606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098570) (lf 1103500669115629636) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3342673) (lf 936831191234166806) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483200005) (lf 131951596797963) (lf 891817184522125348) (lf 2483200005)) (node (lf 3154468903) (lf 8412724198492798189612) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192777) (lf 138001997414408) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859795) (lf 972865486348091400) (lf 1859795) (lf 1859795))) (node (node (lf 2214731785) (lf 109959619084295) (lf 7969930297422576746566) (lf 2214731785)) (node (lf 12953493657) (lf 8633941017687197483062) (lf 12953493657) (lf 12953493657)) (node (lf 1117015867454570696) (lf 1103500666028621846) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3350935) (lf 5903633720499123699724) (lf 3350935) (lf 3350935))) (node (node (lf 14563942553) (lf 1080969473886650432) (lf 14563942553) (lf 14563942553)) (node (lf 12953575613) (lf 109964048269376) (lf 12953575613) (lf 12953575613)) (node (lf 195719848542276) (lf 134703730999334) (lf 195719848542276) (lf 195719848542276)) (node (lf 3244337) (lf 936830091722539028) (lf 3244337) (lf 3244337))) (node (node (lf 1335331) (lf 1035933474257109020) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 126459138850916) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726117) (lf 1103512764146368586) (lf 15906726117) (lf 15906726117)) (node (lf 3424613) (lf 7674755344256643710998) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9740205138888510980100) (lf 810742499986800684) (lf 891820483057057830) (lf 9740205138888510980100)) (node (lf 11216124835161333678124) (lf 8633895980591412068404) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 123709085524113) (lf 137998104821772) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986667575) (lf 114354578309128) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570224147) (lf 16107233392) (lf 5570224147) (lf 5570224147)) (node (lf 103916399583387) (lf 9150548930943806783542) (lf 103916399583387) (lf 103916399583387)) (node (lf 191321466421276) (lf 1130514567479771162) (lf 191321466421276) (lf 191321466421276)) (node (lf 3162383) (lf 7674566187574735667212) (lf 3162383) (lf 3162383))) (node (node (lf 981871590588432522) (lf 125354527146084) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97322144410151951708749891) (lf 8634112159970596012096) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13208400242012121219142) (lf 1130522265135022122) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522875) (lf 8781505944386189901844) (lf 3522875) (lf 3522875))) (node (node (lf 10773348927599370608644) (lf 16643981340) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 58829174300739) (lf 1035945570495938646) (lf 58829174300739) (lf 58829174300739)) (node (lf 69826572574799) (lf 882782497342062600) (lf 69826572574799) (lf 69826572574799)) (node (lf 3375473) (lf 891797393312710682) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548875) (lf 3416479) (lf 891800691847512096) (lf 548875)) (node (lf 102816082649251) (lf 102266124582956) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027366541) (lf 1117019159881777254) (lf 14027366541) (lf 14027366541)) (node (lf 1076488969238724782) (lf 720658405899026440) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 253969) (lf 1008906381149601846) (lf 972881979022753840) (lf 253969)) (node (lf 29140480991253) (lf 119858847760436) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564384967) (lf 137998641709076) (lf 14564384967) (lf 14564384967)) (node (lf 2105581) (lf 891820483057057800) (lf 2105581) (lf 2105581))) (node (node (lf 98966248267922) (lf 1117021359509012586) (lf 98966248267922) (lf 98966248267922)) (node (lf 35738356211759) (lf 8043681238323460374586) (lf 35738356211759) (lf 35738356211759)) (node (lf 17248821465) (lf 1130534359092019232) (lf 17248821465) (lf 17248821465)) (node (lf 3293467) (lf 7305586274501646270484) (lf 3293467) (lf 3293467))) (node (node (lf 10805829787) (lf 94566456066076) (lf 10805829787) (lf 10805829787)) (node (lf 15369543813) (lf 8634112164368642523208) (lf 15369543813) (lf 15369543813)) (node (lf 16712081637) (lf 1103492972131467326) (lf 16712081637) (lf 16712081637)) (node (lf 3342663) (lf 720658406972850198) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 136348502523915) (lf 8781532972581023940640) (lf 1335443)) (node (lf 103915460059277) (lf 119858310889516) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448519) (lf 16844619784) (lf 14027448519) (lf 14027448519)) (node (lf 1666396739890462770) (lf 909811792090447880) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302663) (lf 12885426187) (lf 7969885257028256448574) (lf 1302663)) (node (lf 12282388631) (lf 7379535399074901999670) (lf 12282388631) (lf 12282388631)) (node (lf 66526963769417) (lf 1130496975025029142) (lf 66526963769417) (lf 66526963769417)) (node (lf 1157561459784024256) (lf 5903624713299868942348) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 118209782145171) (lf 837769596450062390) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911309471) (lf 8855419042361449857082) (lf 105015911309471) (lf 105015911309471)) (node (lf 6913024035) (lf 134704670638116) (lf 6913024035) (lf 6913024035)) (node (lf 3326247) (lf 7674566191972782178324) (lf 3326247) (lf 3326247))) (node (node (lf 10625756950164884652048) (lf 981884780365135900) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7896134315035445444742) (lf 125358956118106) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13355938164155175485482) (lf 1103492972668338246) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3227993) (lf 891795194289455126) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221601413) (lf 98965375057948) (lf 936856480001851428) (lf 13221601413)) (node (lf 7449468967) (lf 8855473077860397006892) (lf 7449468967) (lf 7449468967)) (node (lf 12396716465226540187664) (lf 138002668584968) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2040053) (lf 104457765683208) (lf 2040053) (lf 2040053))) (node (node (lf 5436088337) (lf 14362001419) (lf 5436088337) (lf 5436088337)) (node (lf 2040001) (lf 109963377180726) (lf 2040001) (lf 2040001)) (node (lf 1117015867454455960) (lf 134700509462554) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3383707) (lf 7674521151578461880332) (lf 3383707) (lf 3383707))) (node (node (lf 32437539397651) (lf 14630977626) (lf 32437539397651) (lf 32437539397651)) (node (lf 141300197744801) (lf 119859653066816) (lf 141300197744801) (lf 141300197744801)) (node (lf 195719848296484) (lf 134704670638118) (lf 195719848296484) (lf 195719848296484)) (node (lf 3375413) (lf 7305676346494193844244) (lf 3375413) (lf 3375413))) (node (node (lf 3422871587) (lf 13422362652) (lf 3422871587) (lf 3422871587)) (node (lf 12101460473106039095364) (lf 15301853284) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1974509) (lf 1103512764549021776) (lf 1974509) (lf 1974509)) (node (lf 3408231) (lf 720660605190799386) (lf 3408231) (lf 3408231)))) (node (node (node (lf 106507) (lf 11543085067) (lf 936857579513495590) (lf 106507)) (node (lf 1466419) (lf 7379535397975390371892) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 134699570036748) (lf 6107619411) (lf 6107619411)) (node (lf 16577650871) (lf 882798990016725000) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 16643981323) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029082) (lf 9150620988537844842550) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101255887) (lf 134700912115744) (lf 15101255887) (lf 15101255887)) (node (lf 3293455) (lf 891789696731234316) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236565) (lf 1117021360649863274) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 8855491103254022799424) (lf 15235326147) (lf 15235326147)) (node (lf 15504007367) (lf 134703328297008) (lf 15504007367) (lf 15504007367)) (node (lf 3375425) (lf 7969876226739257507860) (lf 3375425) (lf 3375425))) (node (node (lf 10846928735012479320070) (lf 1080990361923141660) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175328513094792527882) (lf 8855473103149164445786) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 69826438324271) (lf 972854491231649800) (lf 69826438324271) (lf 69826438324271)) (node (lf 3482023) (lf 7305793443383040573466) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 7969759139746015428640) (lf 77978150488493595035746308)) (node (lf 8633913991695816810634) (lf 8855274919476792344620) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114362766885004) (lf 1117024657439916144) (lf 114362766885004) (lf 114362766885004)) (node (lf 202317723713584) (lf 82466593488904) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 253959) (lf 864793387331960843) (lf 972885277557686320) (lf 253959)) (node (lf 12685058227) (lf 128654940913716) (lf 12685058227) (lf 12685058227)) (node (lf 119311441649815) (lf 1130507970007253012) (lf 119311441649815) (lf 119311441649815)) (node (lf 1941693) (lf 909835981346619400) (lf 1941693) (lf 1941693))) (node (node (lf 1237015) (lf 1117024658043895920) (lf 1237015) (lf 1237015)) (node (lf 69823350956063) (lf 117660227125306) (lf 69823350956063) (lf 69823350956063)) (node (lf 17248821409) (lf 16442064932) (lf 17248821409) (lf 17248821409)) (node (lf 3277089) (lf 8781325800401094754324) (lf 3277089) (lf 3277089))) (node (node (lf 10671579287) (lf 900818886352863260) (lf 10671579287) (lf 10671579287)) (node (lf 56629748359235) (lf 1053952272424058952) (lf 56629748359235) (lf 56629748359235)) (node (lf 1876169) (lf 1103500668712976446) (lf 1876169) (lf 1876169)) (node (lf 3195211) (lf 82465922514966) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 105563317919808) (lf 7969903254934091546656) (lf 1089541)) (node (lf 1062952877763674252) (lf 128654404042796) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1695947) (lf 138000118136840) (lf 1695947) (lf 1695947)) (node (lf 2007219) (lf 87963480621064) (lf 2007219) (lf 2007219))) (node (node (lf 1695903) (lf 1053947875249963072) (lf 7674737355146901635140) (lf 1695903)) (node (lf 1107989974220161174) (lf 8486340043499488362550) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1549304248956297288) (lf 1103489670912180246) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3219847) (lf 666609713886167052) (lf 3219847) (lf 3219847))) (node (node (lf 7896026205551422750854) (lf 100065759707190) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864796144299262110) (lf 8855473085556978401338) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15772475619) (lf 16442064934) (lf 15772475619) (lf 15772475619)) (node (lf 3260715) (lf 891794094777729044) (lf 3260715) (lf 3260715))) (node (node (lf 123705863954585) (lf 900822184887795740) (lf 123705863954585) (lf 123705863954585)) (node (lf 8486466157489704943750) (lf 136354072559706) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411962027) (lf 1103500669249847366) (lf 131407411962027) (lf 131407411962027)) (node (lf 3277149) (lf 7969849206241004863510) (lf 3277149) (lf 3277149)))) (node (node (node (lf 73735) (lf 1105948) (lf 972891874627551268) (lf 73735)) (node (lf 16040583343) (lf 1053936879261270060) (lf 16040583343) (lf 16040583343)) (node (lf 15101206735) (lf 138004682096648) (lf 15101206735) (lf 15101206735)) (node (lf 8121147495) (lf 114354578292744) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027071633) (lf 15033491552) (lf 14027071633) (lf 14027071633)) (node (lf 34638576050203) (lf 119858981978166) (lf 34638576050203) (lf 34638576050203)) (node (lf 6107521051) (lf 134700509560858) (lf 6107521051) (lf 6107521051)) (node (lf 3260681) (lf 7305604284502109274124) (lf 3260681) (lf 3260681))) (node (node (lf 85231410240267290920763402) (lf 15704719466) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 128655746220096) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 138000118186026) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 891794094777827348) (lf 3522869) (lf 3522869))) (node (node (lf 124256760709283) (lf 109959619084316) (lf 124256760709283) (lf 124256760709283)) (node (lf 13490512069) (lf 15436071014) (lf 13490512069) (lf 13490512069)) (node (lf 1941677) (lf 666609712007053320) (lf 1941677) (lf 1941677)) (node (lf 3391851) (lf 7969714100451206758426) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1155211) (lf 94567060717612) (lf 972891874627551270) (lf 1155211)) (node (lf 3959873587) (lf 8486340042399976734772) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 1103490769752735756) (lf 14698602707) (lf 14698602707)) (node (lf 25233924214) (lf 104457765781512) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013723795) (lf 1008923973335646294) (lf 12013723795) (lf 12013723795)) (node (lf 12953559227) (lf 9150666024534118629430) (lf 12953559227) (lf 12953559227)) (node (lf 1008926177661403294) (lf 1130496975696117792) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3227925) (lf 891789696731316236) (lf 3227925) (lf 3227925))) (node (node (lf 1946378261) (lf 136349643423864) (lf 1946378261) (lf 1946378261)) (node (lf 14161633475) (lf 1116998269160849472) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 134703730999344) (lf 131407143526599) (lf 131407143526599)) (node (lf 3522881) (lf 7969885233938512265236) (lf 3522881) (lf 3522881))) (node (node (lf 1400875) (lf 7379508371979579588652) (lf 1400875) (lf 1400875)) (node (lf 14698537163) (lf 1053962168028708954) (lf 14698537163) (lf 14698537163)) (node (lf 110621361578709332299202606) (lf 720657306387382280) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3424627) (lf 7969903251635556663322) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1335429) (lf 94567060045835) (lf 972865486348222496) (lf 1335429)) (node (lf 26941055131685) (lf 8486367059599694495788) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 137998641561608) (lf 1695823) (lf 1695823)) (node (lf 16175194321) (lf 936831191234035720) (lf 16175194321) (lf 16175194321))) (node (node (lf 81605370723245044590002182) (lf 981886979388424203) (lf 972888576092618800) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 963869284760207412) (lf 1499191) (lf 1499191)) (node (lf 16577650887) (lf 1103496267847827476) (lf 16577650887) (lf 16577650887)) (node (lf 210015244697662) (lf 936859778536783880) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 10256777044238822162438) (lf 128653061865500) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 69823216705583) (lf 126456320278586) (lf 69823216705583) (lf 69823216705583)) (node (lf 1153045214162190496) (lf 134703328296996) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3195173) (lf 7305604288900155785236) (lf 3195173) (lf 3195173))) (node (node (lf 1302679) (lf 1035926877187244060) (lf 1302679) (lf 1302679)) (node (lf 98530627489893313900199942) (lf 123159664394326) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664420122824) (lf 1130512371275055172) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3342667) (lf 936831191234150422) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630585349) (lf 1245323) (lf 891806189405683748) (lf 4630585349)) (node (lf 3288719403) (lf 963864886713696300) (lf 3288719403) (lf 3288719403)) (node (lf 1958095) (lf 138001460477960) (lf 1958095) (lf 1958095)) (node (lf 2023603) (lf 882793492458504200) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 105562176995392) (lf 7969930296323065118788) (lf 1140957193)) (node (lf 1499289) (lf 7379562420672666271798) (lf 1499289) (lf 1499289)) (node (lf 119311441666201) (lf 1103492969447112726) (lf 119311441666201) (lf 119311441666201)) (node (lf 3285391) (lf 7453151215494289850380) (lf 3285391) (lf 3285391))) (node (node (lf 119307817394327) (lf 12886147136) (lf 119307817394327) (lf 119307817394327)) (node (lf 35738356162593) (lf 9150639005135377612858) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442787) (lf 134703328296998) (lf 15772442787) (lf 15772442787)) (node (lf 3457325) (lf 81367081992212) (lf 3457325) (lf 3457325))) (node (node (lf 864779649745617040) (lf 102263037575196) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 40136939708425) (lf 128657893703776) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 1103496271471706186) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3514795) (lf 8781532967083465801750) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 125351036682251) (lf 118753161773094) (lf 1237127)) (node (lf 62126769446957) (lf 7084369478396991160372) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027399313) (lf 1130488178260787212) (lf 14027399313) (lf 14027399313)) (node (lf 8523800663) (lf 104457765699592) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111379) (lf 15436144742) (lf 1812111379) (lf 1812111379)) (node (lf 1414162721943142426) (lf 128655075131446) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1126020317460381850) (lf 1130511268944838682) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195149) (lf 720652909414711308) (lf 3195149) (lf 3195149))) (node (node (lf 120407194820755) (lf 1008923974476496982) (lf 120407194820755) (lf 120407194820755)) (node (lf 5033746499) (lf 981890280339488832) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780423) (lf 1130514568553513002) (lf 65428391780423) (lf 65428391780423)) (node (lf 3359035) (lf 1071938082557001748) (lf 3359035) (lf 3359035))) (node (node (lf 10773132750418740527108) (lf 15301640220) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14564270277) (lf 136355548954736) (lf 14564270277) (lf 14564270277)) (node (lf 62129856929871) (lf 76968229961736) (lf 62129856929871) (lf 62129856929871)) (node (lf 3162479) (lf 936833390257422362) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1155085) (lf 864790093830291508) (lf 7969849217236121141290) (lf 1155085)) (node (lf 12148170899) (lf 105565196386356) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 1130517865075179532) (lf 14698569875) (lf 14698569875)) (node (lf 2040025) (lf 114354578391048) (lf 2040025) (lf 2040025))) (node (node (lf 7748434236364146507923) (lf 1035951068658057312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559213) (lf 105565599039546) (lf 12953559213) (lf 12953559213)) (node (lf 119861130412190) (lf 1103490771094913056) (lf 119861130412190) (lf 119861130412190)) (node (lf 3227927) (lf 7969849200743446724620) (lf 3227927) (lf 3227927))) (node (node (lf 1946329101) (lf 864785690750451740) (lf 1946329101) (lf 1946329101)) (node (lf 55530236715075) (lf 125357748158536) (lf 55530236715075) (lf 55530236715075)) (node (lf 16711999717) (lf 134704670638128) (lf 16711999717) (lf 16711999717)) (node (lf 3195205) (lf 7969930269934786052116) (lf 3195205) (lf 3195205))) (node (node (lf 90067113590792198824411146) (lf 6863008545114027376684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15772377291) (lf 9150621013826612281444) (lf 15772377291) (lf 15772377291)) (node (lf 132507192090799) (lf 855765297221763080) (lf 132507192090799) (lf 132507192090799)) (node (lf 3408249) (lf 87964151742496) (lf 3408249) (lf 3408249)))))))
set_option maxRecDepth 524288 in
private def p35842 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45948e051c580b61a1434081ef22b6071c6ab825304354596342829f22c929668a291cf1a72093c02d8685230231c48a5806f1aae29648e891d32392027c19d80ab017205b467c8a55039a093c02d868323ae35d42b181f121c647146be416d8306061466c816d1965475e34191d5894213fa8e9c1cd00de093c02d86830d021ba437586b70d761ccc39481f10ac635d488b8d790b4608041118d18a3a32964342833318e203041a58cf894b334e48c0914b1aae07346389145239e093c02d829f03de1ca435d86eb14b2472603781810326027c0608cf894b347246be8d392302452c6ab81cd049e016c14f81ef0e521aec3758c7100de473c52c809f0182472c67c51cf8d061a04214842b239b35e488b8d74a3971a0c8714a598d0629648e38cd90306438c67c51c99a7246048a58d57039a093c02d829f03de1ca435d86eb18e201bc0628425013e060452c91c719b2060c8e28cf8a38f01e40b651c580b601bc212824f0e521aec37580c5013e060439686c30f1a1c9c35b8797233e10dc21d8d791aea168c8e1c35f07dd467e212805b0d0613ec27f8511090212846c08d750782158c1d24a59830229568b0919e949f1a045278a550bd229628e0ccf91a3230ec8cb8cb2a37f018c001811aa353034421291a8a34f469c04f51aba356109462751bd810246ee13291b98dbe46de4068744a36b01f421680baa36746c404f51ada35a027a5bac7fb0dfd2da63408b7516de17a45b451b18dfe46be3fd86eaa35b1bb4885811aa35709148d08c4f2353027c30991a78dde09ac3a5c6c30e95469600383a0a34701c40398cd4a34303440648c4ea337466c8ce821f233f33640c48cb2a33b33540c48caea33732ac0c48cd0a333202c37d519780b200f4063919580c6454e04f91530da145fe3f1870c9a43348461783bf1a4945166998d550392016c8a2821d0d161a24342917f011e02640c08d850466094c19d8337230b0a7c19e918aa2ff36146998d550392461403b9145043a1a2c34486850d0208cc129821b005e45e4676807122fe464c066917b1a1d45fe34282530d02461403b821b004a45fc20f81a10175464e120805b0d0a027c8ac86eb067a1aec1998729053e07ba8c8d15b067a0a7c199518f890213fa8b1d1630e4946360c4811aa317099488981eea313202c3925187901a1c228c2d1812289460e0d08336a3031a2c344823aa2ff45143458689047602248a2479b90161e1235fc80d0dd100260ac87090e1a1adc35f86e90f36027c00483eca2fb027c8a98710a2f71a140c9834b066d45e60cc90daa28b45148a58d691b0a087c69951778e021f8c39551758236018c8b3c6fb22c7202c368515d901a1bd28a2d14b228a35a28a5c6850d0201ec8b15145a2ce0cf48a281a122ba1a0c0399175014a02ac05c823d1aaa361402d914aa2eb1a148b9c2b10675459e8b39144a2df37442048c84a28b06848ae86850d0633248b983370172094c27f8d69090245bc06d80e3228945ce664805903424574341833d22e6029405580b9047a094c6c28d6900e6452a8b9c1a10d0a45c2880c07d220145c615d833aa2df01643428333066e0a7c11e81231aaa1c0c0e681ef22db1b0c396516b902a1f5e40787d6a2d31cb404f86c30ddd459e34282b1066505b6342868302d9458e1298216a2bb4574687916319da06246648685056245961a58332a2c706048b0c6850d06457e03c8168a2bb06043428683030606146768cc900f205b204bc099012e456e0e681eea2a31a14341816882db03d40b6514ba296343c8a890e31ba145661329157813e45563a1915390161b9a8a8c6830d02034413287430d661b9c04f842108461fb28a5c6850d06033413287490d7e1c5c27d85010362452c0b48ceca29f1a148a6c1a10675452e0b78171194632148a4c04d01191fb66de91171b911b2e36587eca28f1954367869ca28b33b486dc6850d061d7603c816c866b195486d4333866a02d419946cd8d9a1d72895d12b0ebd450e89a86cf8d9e20428a0c6550d3d449e893875ea27f0a4c89ec7ff0ea3203c3a846c990021b243b983408d9f1b3c3fe8678a277198c1ce8486a273195433c51378d9e1dba89ac6610d3d44ce367876f068544c61a182a90ede1d664098758a25f06ac1a1512d902244ae409874ea25309c414947f78fee18ba893c8130ff94496364875b05511eae40987aaa247448c326475390061d4a891c02f00621502890c2530425447e1c180170efa202c358511d8b920ffc20a511b8d36185440888130fcd4466250849b01fd445e03e843506e2100a88ac0ed0215444e392880b0e850bce34282fb05e5444634282f2a21f10ec0cf84a109ed443617f8698a2171f8c38051098762441e2b785750c99441605680b30069440e0308435075d440621b8402a1ff19fc87ec147099d43ee21f80baa1f3108422850f7814202bc0e150f594460bec58450f38a2a43c6218846aa1df1a043428b40a1db1134875c78521d3202c3d050e78a261a62872c195037e0704356869889f310bc03083d306d20ec227ac4f9016e13d2871c1950a2a438621884faa1bf19dc2a490dd8ffe1f1640787c488b7116c23380baa1b719dc34e90d98ffa435e4098810a1ab03f40b350d3978212ac5d345e18cb619e22efc5df0bc2027a868c25f0c31433e13b830705b1) (ReplayFast.packedGroup 6 0x33dc61b8185232e3452900c685032645ec1a580a506660afc0df51fd833245828c0c68b0d1208cc8c08077043a47644929145085201d40b686850d02094c10d917b005e071c8bc91fd232647fe06680c9185547f60c28189199947664929145085201d40d3816d0d0a1a048ec8caf00f6094c10b821b22f6087401781c7194e45e40668ca50306464a8ecc075048a1a2c344868103ee168c0e68c23195608cc064821f18c6080452b85e323971ccc8db8268948700ec0314925a28a05b40d38a431a6a168c34586890d0a1a048e58cf506960ccc15f82331a26087c492513fa27e19da8e5d14502da069c656842900ea470e1229173830a30cc8cb8d12948732b42148075048a1a14340807b04a6086c01791791a26334c0c4917b19ea465c61941a78d0a06748b981a684cf35242b18db0834f069c0ce91c7228a05b412286890d0e1a0c34091a32386290c5fa82671a92445c8ec8d45085647e452a85db0bd2472c3128409080a31ac6a08221008a09a48fdd1b901091b7e40686dea3971a143418bf9168607ec0aa9157a2ae09a252ac16d23f2451452a91caa3f303440618d4d081231aa8e5d14502da09148fb82690e861acc8e551f7843e344a52ac6810c26178c6a68409230231ac1108a5684cf45140ce91c7034e290c5fa91c32346295413351f5843e34a2133d1450ac6073402d816d048a1a146d891f5148a080439887330d661adc3a1872722b60a7c199833d04ce099430980c318f336d42048c78948b45142b1816d0d0a1a0c2f585db0bd247e4204918118f2291450c80c323ed47e60b686890d0e1a1434186251b6a2fe45a180d123ef05548c951f5a28a158c0b6821f1a49479614f915a97eb1a0c3408cd319ce158c88b8ce2948706748e381a7228a290c669856317d729046714a43a28a470c0ce81a702da0c145fa8a411a8a15642d184d70d161a24341868117d6087c1198a42a3971cc410081cb1a252fd68a291c30b4606748e391a3034e05b4182855b2396087c26b8beb8d061a045fb85e317e616642c98bf517d615248a091e3a1ae1f0a8ebca411b69472e0e6805b0b46091434586890d0a1a0410087310e661acc35b87430e4e456c14f8333067a099c2f1823314ad470e0ce81a7228a34d42b18a411ab946be2f185db17ed069e0ce8a41034d469600a83ec98c701cc02d81cd22ca30261008727180b20343994a55833a2902527d1af0e51292602d9164948310ec8eb4a1380ee07f606a808c834f06748e3914502da091434486870c8218e42bd91e3034e07f410f8a41142618942048a490b4634a2524d1e923b21a0c3408bed0be61f8435d872922ca334c26b8d489483087c03991d9048a1a0c3408613166a09840fd8c0917da29042f384091492027c0aa8cd0949301cc8ec86e90dd61adc35d87970e5245946a291c31a91290603991d91a9a36d46749165085646943944a138d0a1a0452a8c0483fb1a2c34491e303ee08cc0fe49ef8bba2fc20fec1a723c618e4320857b033a471c8a286890d0e1a1434186811482284c5268a4f0b4618942048ce702a626220d3d1e300e6476431c86410af606748e3914502da091434486870d0a1a0c340918113de47946318221018629045098a4d149e26240fe862502a6472c6698ccd1492069c8c94c6380e631ac62f8c6322ca03340c19168a3cb1a0c20f8425085631e46da822109f6472e2308a4e98ff438c6da49efa302478c31c86410af606748e3816d228a1a2434391cb0c4a293c1108c5f18fe184c4f74a4f8d02293452985dd149d478e8ec819d238e45140b6824523c634d46ae8c37085603248f28c6d007247ac1e183c51ac6359c8fb80d723e947de6368cd5234647cc67b51f5833a04fc28d81c0a3e7060c0b891f1813e020c8f7c6e710161b728f2d1e3186e35748f283c3077e358c2078d5aa3db030c112826893db26244cf81db13d92cd634286811676177459a49ef8d0a1a0c5f78b3702a627ba8f5c0390d86019c0f886d1002a1acc3c283a0a3d310a42158db0a34b1aec0aa91e68d8f027c36386f08d871c9439686b30d861b443c691a4a3cb478c8ec86390c8215ec0ce91c7228a05b41228d351aba30dc21580c923ca10246af835f07421e143c686b30d861b443968067000a07c28f3c6eb013d479634486870c4a47828f1c19d0d0a45ce1299172a3c3468412286850d06468c66a8d5d1ac630dc215861317de2cdc0aa809f0dce1bac35986bb0da21e248d2d1a500cd477e3fd8788a3bb1cb43dd878ca3b71a143408c05166e07ec13451d980b601746a251d180e6091434286830d0247442128613180a2fbc59b81fb04d21d0c35986e70e4a027c8b2815519a547463418d4d1b6a4594215872d0d861e341d083a506be12046e0843709fd47260f891c1838e086a8b2c1cd03e105b68b2816ca33f158c1af83a6a2cb1a0c61d80c70196296667c90e31af929560fd8b3682db45148e78d39049e05b40c0819d0332064c66c8071238105b652c80771a7245148e491d11aae474c05c816d14aa45920b6c1cd049e016c0b681f10ac6475c6ba416da39e093c02d86830e521cb435d86c30dd61e3404f816d19f2438c8cf8d7ca3a71a148b851d18d0a094c8b8d171066d4726342868100e201cc66c8d5721b6094c017821aa2cb473c127805b013e1bac35d8729238a)) (q (ReplayFast.packedGroup 6 0x1a0434291eb150a0a7c18e8307122a24445b98c1319aa086410b802f016a334c15182cd02623292609c681122a087434291c71826470e10c8217005e02d486d4c13995e0a8c69a4a8584f21d7c40987fd18260c345424c13a3d60c1410e86810d0a24548ed91c719aa304c579c1c704312a163408a8505760b045b98a6716e12a163408af5158e0b3c5798a678caa19da13cd1c3060a47ac16f827904ee09cc60991c723b60c343408a670d022a1415c8ac69827087434186870d121a043428cd500f6086410b8033017208f412a840319a2334c66c8ced19ce089402d81ef00ea10a462f872d0f761bbc3ce83ef06b6337c2078ce90c4a0344309809f0642304a8f5d1eb19a2087c66c51eb860a1a2c343868123d60c7418391d916e547ae8e3830523b60c348f5416986aa063c0b451eba38e1a2c343868123d62b1c8ecd1d906a947ae3228639056d476e32286390d020adc57a51c385b60b7413b827303f2325e64b8c3f23fa309a64bd1c319b6325c67d91d9831e458264bc0c7192d471e0cb91c6992f325c02b80630da2202c392915b1a79325e03c86830d0a00ec64b80ef02d5470e34291c323061a04533c2bb058a299a8e1c2570089467613b831d05b5466e34082570866464e30f860a9023204c40891408deb1bd440686d2a32309cc16d917b8ebe204c3fe8676a2f333542d18ce6a2e3011412b9170a2e715cc3075171887e453e3408caaa29b10cc05d5149847e090469a4d21887e13ea68ac0a301524522678c68506760af419b4cb9816e32ae30785890c151ace13986b298f30804633c09f0d7e1cca398c80b0e612ff628684a496df1a0c3408d5f222e35725b3c07b04a61a143408217043608740e3919294ab156c526c0390105291602d915b03e6158c6ae4a438ff61ca235dc71504c31fec36a425d80b6290a0d3c6830d0210a42158d49222e35120b6c059013e46c40914045a28a1a14341868102da09140d3825d008a352465691f900fa445c02c8d450856098469a8073148a0ccc14f8a4d19ea064c8bd80b9080600c48bc8cd30312038c04f86eb0d761bfc8c78122949b01cc21591c2948b011412e8d49228a05b40d382611a6a01cc3408683222e35142158cad048a0d2c8b98cf48d670a4489582da8ac3204c3af426180fa1a14341868104a6086c0198403016e45c2022c05b04c209748a2816d048a1a0c3408045222e34a462581c9019200f42b08a4504d2176c3594a4580b6242e3a386bb0daa018a2b0c21d043e452c6af404580b609740d3914502da091434486870c8218e42bd8561008a34a46928c2f121610ac2b18a450c4a34b430983c317221b0c2cb859d03e207cc5fe8c0b03a20a9486f4a45985e349402d8409080a319c69091ea808b45140b6825d00b609140e480451896099c064803d0d6707c439286b30da2018a022c1c9228a05b412e920304c21a2434386830d0201f402285630bb617a44ba8625088210b42ad840300de08940188a4522f22fd2022c16d1216072431c86410af6016c8a28245008a07c24b4c0a5037d24961b5841c9217032406191a10812306a022c7250d661d0c36e816d1216249420484051836310c0378225008a0212492d14502da091434486870c4a313c309826923b608748a58c3692171c9435986d10fc300f403146b780de0894042456180b609146608cab184632f40e480c90856158c0f886c307860efc66284051971098612e81a7228a05b412286830d0224943f08261195a330488b8cbd1956158c10f8c6284c305b40d3825d124a1f840fb80730c721a14199829f228a1a2c34486830d02190402c890b222e15ec13082331a26087c52a8a4c84c31a04341914502da0974342892506660a7c0d387e100b2242c88b81f700e609140e6915b0e4e1adc3998201043e09840c98d25185e458421580c923361582485c073048a35240e6915b0e4e1adc39991f504011f8634289690fc2357c12991828fc301643428333053e451412286830d02190431c807d222e15ec5b780b904a6100c69a8d5d006210ac2b1917916ce242c0f9919d0e521aec37587e1013e098c2f94b6f8d0a460a4b4c6850d061a046608caf00fa094c10d8337006602dc2014925924a09748a286850d061a04320863916de01f488b857b12d234d4129821b0066100c15d80b7067525a63408683222e480c15d914f04a635742b1896896df1a146af825305764532492c34b04c1156e3418681222e31e2130c07304ba069c8a2816d048a1a0c34082611a9232b467a911722e610ac6a2426182da47fc039825d034e451412286830d02464410f8cab1a5233c488b81851a4a10ac2b0425d82da476406680c904ba0d2c615425da3b2249468a81cd228a168c02d842900ea05b412286850d020ccc14f82c122b61c9c39486b70d761ccc3f08201043e09741308b7116e62dbc2f986550b26156c86f8b60a3b3451468a85a323b22494214807502da09142b081810312464410f916119a12da63408b6716d2178c5b95191839a016c34282010e621ccc35986b70e861c9c8c88264a4071a141668aa9857e0cca2b0c1cd00b6091434286812326027c10f86e70dd61acc35d87430e5245948ad8561053e0a84199833d059e0b1413685e315523054900c291230344f433b4d15a3b24514214807502da09148c0914b2402) (ReplayFast.packedGroup 6 0xc6416b87e31a6a1d2410b821d04ca34e2371c19b19a601c444880c7030202d405480570d021a140b881ad149a1c5c16b87e31a6a1b8c10b821d00720202526c0e300e248540ab48918d0a0cf4905829f06662ccc36ac2a3149a224436a921b007a347290ed15300d5486e0cd8cdb01c601c40d180c7030202dc05780a900ae1a0c343868100ca1b4440586b10df6005c08e83570902100c27a8d910a3e0d6c1af8d891b1a0f541d746d5949a066c66d80e300e2031c0c080b70152015c341868124360194368880b0d621bec00b811d06ae120420184f51b22140436a521b807200fc90d8c728dab066c66d8071018e060402b80650da21b5440587fb0d621c5400b81af06b648846c44891816a02a43408685038e07344484a4d8d060ee490e8d95149a36241df83cb1b1a3664247850d09e948761e183cd243e36342478d98949b066c66d80e300e2031c0c08057243a047437d880b0dba48842078a4d18e548860b8840f18e5487605b80af0d06120427a850d1b32120c90e8d8ca43f0ee405b80af07860f246c68d89243b0da41d7521b881e362290cc0c7242f015c03552158d061c2c38487fb101a1bfc389811d035e484e240850109e92cce19e868524160a7c1998d3d060e0c4c49e819b19a6068c3438685137e05bc0b881ab191e31ac59981451aa2147c207845d1a820f2c58a520b818e066c0c080572416334c56386fb10161b44908c7e11a25483e063824122e948362ab860ea417015c0c0920b158e1bec40586d1018e060402b917500c6090401e8d18a417031c0cd818122ea48261208cd8a40f015c8ca5205849208fc6b6520384a235a28fec33f04d9470605a80a90d021a148ad81ef238232ba8dfc0b501521a04342915b03de470467b517580ae46fc3dd872d03de00440029174a37f015c36c8703237d293e52781f2a3df1a0c3428aeb061a2ad28eccd05222e34028e1cd6d054632ca8d4cb750e151afe00b809f0d7e1ad239cc7bb0e7145468a88ceca2e3017c0cf84930265454616b8d688f031fec3c051378eda1e3a387c7bb0e1d44ce8f7809ea1df1ba404f50e9889a43a43734c099aae0b5c6b64beb8ee60d125b9c6bb03592bd613086e0958f038c08d4a5785ae07fa50ac07303fd2296452809e940f0c341a04971902a1d864078760925b015c0638185035a046c5ba8714922b1f8c39b46e58f761b92488c1bd0a3d1dce40087728d8f1b1c3d348b78f761b02452c7e30dd91d7e899875e9003200c40048738dde027a2f8c273052505a60b485f1033621cc8a848918436356213cc33d0d021a1413c45f1a2e21a043428cdb114a17c419e8279925a09e487745f182d245c466d88a512221a2c34482330d0e1a2c8b88cdb114a22d41aa82cd0be233640b4868104aa334c676805b142a25c412186830d020c741908891235222da45ac6810d0a2452452c5f1016a33648b88cdb048605a432286390d020a7c66982b700b60aec15f88a504aa33b45038ccd030e0cfc06688b522b210ac5f54a0799da336412186830d0228545038b730642438c67488b5235128566768cd90d061a1c34486810d0a438c67486250c262cf2503c681061a25c2452c05b19aa468c0e68c0922b517c68b8868b0d0e334c2f888a5032a0d5248ac92d160924463408685140e2852452c16910e645c434586870be20cf41aa82bb059a2292439c68b0d121a0403d8077046e21ca452ccd922e2336c12181690d06229489b872510161d0c13280d1116f438c67448a5914a45c466d81690d161a243408685063a0a8c52b8911116d22968b88cdb02d21a2c34486810d0a28544528ab9054622de6528131005e086c11945f1a2e2336c0b4868b0d121a043428ac70be2333445b90ef142a2c141898ab9057e08ec489c0d3037d22de2f88ccd158e45c457a805f19a6336466d8169125a0afc45b80bd037d22de496829f00b6090c34088b7061a0c2c48a91370e5a1c943dd880b0dde1d0c13486112386244c04f51c38d02107c05d860b01ae33b42128ce8a26f016c3408685226d22de02d86810d0a22dc13287470ff61ca489bd15b03de470466a45f1a2e2334c02d8cd919b6090c0b486810d0a061c19f80cd160a22d45b9826522b20c743a3841f0ff61ca40f9914f0be233b2563d17115ea2b1c0c88ccc95eb334c66d86450c721a043428ca5056e0a8c4968ab8958f33648b88cdb0c8a18e43408685067e2c14496819f056d281e52b831d140d24b6340892d060e0c745b9492d8d022bd41868ac6914f0d0489b875e84f30c4c55c41f9886e10620b4c1f921de191431c86810d0a09e449691c702d235b445391fd1609229e345868723b105a63408685114e1a2c3418687238605a458251c3a38e43bc32286390d021a148e191fd86260adc55c51c3843a470c6ac8c5f843e3472496ccd903f21a0434288a7043a24b40528cd1043e089466a8c5f0432007c0464c9788c21892542c26d0c221812496c6850d0207e4453821d042e335410f8cd084f31a043429203127507e68b88a851ada24b45428cdb043a470c6ac81f904f21d7c409874f043e325c8fcc273052124b649691eb833645828edcd910852366a8e1c0790d021a148e14c1383320cea496c277053e2a1413c875f10261d3c10e86810d0a336c8a5833319aa480c1628cd9043e0a444964a85843a))) (q (q (ReplayFast.packedGroup 6 0x69c12480710316015c04f86eb0ff61e24374880d0e661c24373880b0f421d0c0fb830506321a0c34083eb125a31fc6b384ff09f60964240839f074e0f142ab86050c22187c6be8dcd0a2247f46844d678632015c341868118fe13fc27d8481073e0e9c1e285570c1e37442868dd498ff10c421f8dd0925b015c34183c3073e484c22641a7831601c434186810d0a069c1f2807d222e10dc201803306d624b46a09223043208746b387ed1aea367c212803f0ab647ec63f4d678d021a0c88b842b084636b48b791e9007e2bd40424d4180fa1a0c340843708060dac18c84fb07ca0c14345868716de356c21183bf1ac61024871845d18da33dc1aa81711aae0cfc4e0492d8d060c6421b84ff090201f4340840306d60d5c88b830500ae24b49118769013e1b9c375880b0ff61b443c491e91a4a015c1cf83a7077e158c6a0492d8d060c6421b84fb0a0201f4340840306d60d5c1f2805716de356c6b383bf0f0a1e2440587fb0f421bac226809f1ac608f491291ee834f062c18c8683247224b49219155084a10a45208dc1243e438c0d382a31a0a483c6bc4d678632015c34184ff09f612041cf83c50786359a921c92d04a201c40c58057013e1bac3fd86ff06321a0c6579247195a135c6d88a410876490c6604cad8632015c3418d45148210ec656924989fe038c240811ca387015c8e1812119653496373880b0da21b546924c7f84a21a0c1328269067e184c63f8d00a48f0944038818b00ae027c37587fb0e521b9c40586d1072649146a4826703e20014031524580e2015c04f9245242135466a8850d1a994846373880b0da2015c908524586be01ec02b809f0dd61fec3c483190d061a043428563074e120427f80b90436071c2ef523580ae48d2657c25100e2062c02b809f0dd61fec3c483190d06357c69a92451aba290421d9243195d491618c80570d060d7c2b183a7245612046b18ab9886213fa496d239060a0c6434186450c721a043428dc91aaa49148aa842107d229046e882b71992438c13c80e30546343c55c8153125949166aa83050ed2062c038831900ae1a0c04f86e710161b446998dbd148210ec664924389fe038c151848102d934ce18c86831a660f141e18dd51ba210c428684fa9a67015c033803d1a6548e618c843f031648ec91c923f148245cc69a8caf24830a8c8ba523fa47a36c46ae8421232636d291ec4270846357c8c98dc0a477090c1268d38a4730c6421f818b00e2015c340809f0dd61fec3c48729247248ec6ae91c904aa483291dc683087e13fc240818b00e229048b98d35246e32ba8b9c68104aa45ca8e4c0570d021a146a28d5d00f609548e452398d060c6421f84ff090213ec02b86811a520d7c1d3839f0aae0f141e1860f04aa359e6b1850d1acd34a66af91931a5148de07182a302d948d62b185de96871a1c34486810d0a11043098625168617a459e4d9ba28a366a8f4c0571b7a47a46d6523380720212918c2610e69489603e84390d061a042018027244a182a917c26d2226456a915c42100ae0d7c915522d80ae48ae1e183a0a44f1a0c34092269a2b088468a522580fa4892914c61104d9489e03e840308ca009c05d522588ca02ea911c68500f61a0412a821b00661a0c21c8402a42b155c2ef4d2980ae37040658d28a32710cc3408255232534a61e18d49049a34a404f803d242948866de8d0122aa10940b8855a8de31bc404f521f999210a466047ed8d061a043f6521b813e4856373880b0da2019a905c057023945e60b4917919d9480e2d183f4a3df092490151e9807e0efc03351d990161e8422751c182e226da1f5c24905ae004c00a815b07d6080a8dfc4d7165945568f48dbd084e372268ec6e7013d345619f82d7141533d60e685de96d345541364b5f8ae635d23b4c769049e094469e47699aaa09346cd46ef8ac645922efd16903e10c6618c819f034232d40ca8ca70bbe0cfc65945df8632067c65686ef034232d412681950c8a18e415b80570bbe07c465986ef033632940388ca7018e32d40c080570d161a1c1aa88b516be33242f58b688ddf02d405486810d0a071c0e6821b195d177e02b8319033e068465a819b194a32b40ca8ca7018e1da4038824d0c8a18e415b8181016e02d434586870d021cb439287bb10161bbc3a191c306aa09b445a86110bbe182c6644769849a060405a80a90d021a148e087250e52202c3fd87430ed20c8c16b8caf042e08741328cb2991f1a0c340842908564762635c21d042d2cce59981f296d3093c02b80c9013e1b9c375880b0ff61d0c394826d03e218442ed855716d12d7e12080b7016a1a04307860b0aae18440f88b33a22609b2448c5d900890c6618c8891032a068467d4ac38a3643fa485c80f0feb1fd4317489191220c640cd8ac312151b96372872c95870a8c126818100ae065456387010fc61cac8df490b832a3332448c319032a33d23f0c6830d0a47bc183831316611b8e341868515862d7c18e8b008633068418c46d580ae1f8218cc18106321b549078d6d03020c6436a80c7049a45d236ac319033622440638cd31a7a038c371892d121631aa18cc19b1122031c36a8cd31a7a1b8c6358319121705bc6478d15043a015c69c8d13048600f44858264949b09843a343198336334c44880c7030202d405480570d021a140d68a4d0e2e) (ReplayFast.packedGroup 6 0x19042bd86870d12189412c8d689a3334e468c8d85039248d2875c0b9015a1a04342821b042e071c10e918aa1d3091c69c4db9863202e4342833b053e02b48e28d389b6b166c5874da9886610f46da4da580fa10626ccc35f07d9359e0ad800300cd3546028810c99f71bac3fd87890dd22034384922b245a1cdc6c84a4f949e027a67cc24722b533d6341841f063213ec0a891551b6a1014871850d08ba367c9108db9079627421f5c3eb07d933163c38b5f901a1e5a3a6c05707861d32448c057013e1b9c40586d100ce00142ef474d87260e7c1d2835706be31fc1338dc88e6f062c0a8807100260d7c0ad82d71a5105460d3873711221cdc2ec874d02a21a0c3408d8d198a445c8ed473782a2366c39b8b119b36296612b831923a51cde0a88b110d060c6427f84fb14b21d34280848100e21a0469e8d8d1ada1e3c88b8a4122e645240c18d91196a35645af83e901c6073490586fb0e02202c3f187110e6e06bc0a9820294b3054452c8d9b084a0114662c76916bf1d343418319162213fc240815100e2015c6c68a41196a038c0c48b35813e46c408e4a598e9a2c443408a59047a183c2b98b5f0482351252cc15116221d3434186811666363452c911708423642599c31900ae1a043428257066e0cec305860f067a0a7c30885570ae62d7c5998d4494b31d343418319162213fc0a8807100ae3634520848f196a36640c483cd24391d3652c8b1102a201c402b874d1b3610ac5a1855b0f121fec375809f030601143c7c68316691d3652c868306322c4427d81510d022cf43c784270e9a0f141df8d67198a01f4201825706d6182c9138da48e9b2c4452c8b3d0f1e109c341831909fe120427d81510d161a243a6825704aa36546b68d911ab210248718c73046e33ec22e8171044226023a6cb3d0632015c34086850c16183c30885570c3e36546be8cf5066e0e8c19e874c967b1a0411e860b0c3e35341208d7c8f1f29643418319162213fc24084fb02a2015c3408685167a0f146628257066e182c307833d0c22155c30f8cf51afa0e9c3a6c78f04da1db43a64cf586ae0d7c63f8dc0998b36542868d98967b29643418319162213fc240807100ae2cf4650c09f0dce1bac40587fb0da21e2467a839e967b05443418183229e095c59acd9521c633ea52cc3c308461a0c18c8b1109f6140427f848102a201c402b8b411b36156c52c8155167a027a52cc639072619042bd8a5916692d061e1842300ae2d0411e825704aa356469e81cd19420e7c1ab835f18fe3642650c6810f0a1e3440587bb0f421cb422981f10c22155c3024b4188461a04305860f0c22155c5a04b4388560e4c341831909fe120427d805716860d5c1af8c7f04ce359c1d24c7f8d061a04638c07d08052d0e2158683063213fc24084fb00ae0e7c1d383c50ac6354259ac42b166a2d061d290eb08a52cf621590e89623054421d843f162201146c64b1182a210fc2188b11008a3652588c43f08621a1c344862502a2366c588824b078610dc21d841f00e2052c02b86410c721a04342857b1686168c59b809f02aa29545a085e316792d0e18c80571af2099c8e84b378dd61fec3c486e710161e841e180570d060d7c915839f0ac6120469c84f50c2631fa588c43f08621a1c3448625078605446cd84370876107c05c80ad0296190431c86810d0a15ec12c8217043a24b40aa8a5514b3158c5a18d3894ab1a1459a8b36925b156c0388057248a35e430991568ab709141278d3884b3015c6ab8d350ac647820a8c151034f031c06480cb0d0629620a8c1a705ae09640a8807d0d061a0421b840306d6445c6cf835703ee1a2c34486851aea24b42ad8db500fe088487182371a0205c44be492d807e015c1e480670da620343bf838282a3054412c81a7084609e603e86830d0210dc201836b06ae00c4013831909f60b5c0fb83050d161a1c344868504f21024871850d08c2117411b8355125a24ec5888a0d04be2bf249dc3c5077e36a2496c6851ae231c467c83bf238109e612480710632015c6a68da5039a00fc1df80670da2202c3588725002e456c06f80e3053e3284662813902610546341831904b210dc27d84ff090201f4340840306d60d5c0d38249031601c402b809f0dce1bac40587fb0f421e2437f8279195a096403e86830d0210dc201836b222e0c6427d835709fe12040d3824900e2062c02b809f0dce202c3d086eb0ff61e2413c8d9f007e1ba440686b50dba14040e68dc5002e32f40a8849314aa36e41e6844c84f3015c496839f078a0efc6d4850d1b4909660d3818b063209648f782791b62290466082492482352213cc1a704b247bc16b842107d21a0c18c841f09f60c1418c868b0c8a18e434386810d0a47ec52082b704f22c141aa81bd127547ee182868b0d061a1c34086851b6a35d48718d0106aa47d619f8b04a3df1a0c18c841f09f614040c58057084e108c6b38dc121c634146bc833f00d61aec0d94259834e09240c580710632015c341809f0dd61fec37f825909ae36c4520843b249233028b7d1d71989373602b92149b8b062c03892369acf0f141e18dc50a1a3702684c613089d33d6003806698ff1404229425984b20e4c0d3824900e2062c02b84d71a92099c67a4259834e0924038818b00ae027c374880d0e660b5c12c8d491af207348fa81fe84b3)) (q (ReplayFast.packedGroup 6 0x1a146b48a450ac62cac18e8bf087d7086c1f582168b4b18e432083930af61a0c34386890d0235343128dd10ac61d345f7455b81d21fd403886810e6e36a42ad92050b4a2a1469e81cd1b9a27ba542c07100ae027c374880d0e661c240748da904ce0544341868505ae2cc40ad801103fe087c6898057013e1bac3fd87290dce202c3a1868122b637341898a848b4b03a43fa807100ae156c902809f0dd61fec39486e710161d0c39b8da904ce05443408d4d1b2a07348ad8dcd053e18143f092288ab703a43fa87371b52156c6c691731ab1156e2ad80e90fea1cdc6d4826700e2015c121809f0dd61fec39485a516de34d430f807100ae027c374880d0f2e03a46d481510d0218148d28dcc8feb062c0c1878e8e6f1cdc3fa920504ce05440388057013e1ba440687090e662bcc69e82d702b600448fb81fe95e71bac3fd87290866015c34091650aae27be30f86048feb481413380e91a9a36540e6818b171a087c696473784ce03a40a8807100ae156c2199193167a35640c5809f166e1ba41df880d1ab61c243cb84050e6e0fb4694455b84ce03a434086851a9a358c6ca824d00f6095410d821703160fae0e3821d1719099e133804504ce03a48cd8d7c84cf03a46be807100ae35b40c582671b0a094404f86eb0ff61bfc1f58d75085e35b40c587f51a710fae6b6818b00e2015c1338d8504a2027c37587fb0f1203a46c28d7d08622d0a133c0e91afa10cc6b6818b02a201c402b923b013e1ba440687090e661e5c1338d7504b245cc1f58d5684cf35b40c580e91afa054403891931aae30245f9815b078a0efc06d80df01c636046b88c93196604ec6a840e982a20c6434186450c721a0434280e9083e0274211842508421fb45998267222e29046c88d490ab648e2133c267084a108c21087ed083e054434186810d0a36346d8807d0806488c6a0836b05ae367c1e48db484cf109421184210fda107c0a883190d06191431c86810d0a182c12a8b6f04ce445c5208d911a92156e15b8cc105ae0a8c55a42678842108c21287ed0d02107c305825516de18140a886830d0a363416b8b2f088a163458742598d061a048e640e981d2011462f89ef08821a1c34480e90c4a09640a883190d062e2c133818b0312156a133c0e90ed227bc22086870d12189412c815100e2015c34086851a32366c69e82670c262d0403d855722ae177c10e8af29a3303a43b4807100ae027c373880b0e8627bc22086870d1218940a886830d0a34643098bf9165e34ce186826c9a3303a43b4807100ae027c373880b0da2054412c84410d0e1a2431289ef1716018462f87ed1aaa33ec03383b9079a0f246ea8dad06d20ebc664c481092e37146644cfb80e2015c04f86e9101a1e5c0a8800707d9099e34186811b3636346ac8613222e099a62fc9ef08821a1c34480e90c4a09640a8843b17152e360388057013e1bac3fd872902a245640f7829f0fc12e2e32086391b7a15ec5a049ef81d2096403880571ada35d46c2818b04a2027c69c86eb0ff61bfc21d87f586321a0c27f84a10902470a074c25901d21fd421f8b33229209048b98d448feb35d421e9173166643a46ab40e984b20c64341843f01d2062c0c48d8d0ab7475465a40e984b2156c21f807100ae1a040748d8d1a7a45cc1208d59039a3734302861118be455a074c2590ab617640a8807100ae1a0c34086850486027c374880d0e121fd416b8b2d1662056c00880eb01d227bc595852b0cba159c48587ce93df15cc6e68d448feb01c402b82590ab6090c04f86eb0ff61ca421f85a51aba2cdc030857307720f241d883691ab51696340825522e6183c2ab91c88ab717640a8807100ae1a0c34086851ada35d40c59117087a45cc6bc8d57181234e491d81cd165a2cc46e6809f0b4a2cac374865d101a159c38487cf02b6203c07580e90fe9096622081510d06190431c86870d121a041c9855b0c4a09648a2857b168224b469c85630e9b27bc5f6425988821a1c344855b0c4a09641c9815100e2015c32086390ed215ec3a6809f0316366c5a08d6c8e9b0c6434186eb0ff61e248c7874c9683184c496455b84b20f0c0a886830d0217642ad830504ae182c30785870b0a2e3419a8b8a8ab7096418c86830ab6062c27f84fb090214045a0455b878601c402b855b240a4872035c80b0da201aa5f9c07100ae481404f86e9101a1c24373880b0da207dc0a88c091acd156e2ad8bf32476090469e4bf38ab609641e1807100ae1a0404f8b37244609549068cfa966f01c402b809f0dd61fec39486e9101a1c24373880b0e861b440a886811a6a356444880670aae000c002860502b607bc308830704d9156e6b68d57244648e2133cd910b462fca12cc3c3072611040a886410c721a1c344843f0c4a15ec2ad82590316366c496861304ce35b2496c6830d022fe45f985e917dd099e02b8d391b72158c3614259887e011421f855b04b207dc0388057013e0e4c31c86410af6110434386890c4a0f0c4968d3d1aaa10dc16b8b3704ce2952496c07100ae027c374880d0e121b9c40586d102a2052c44880670ac6000c6cd915102b5156e3b4855b22890966344868b0d0202e40568685029611041e1843f04b2085c11d821d00e2015c04f86e710161b443d08d19229e24b4699514f87860e4c205844f0c2647a212cc3930c72) (q (ReplayFast.packedGroup 6 0x19e37d809700fa01ac047809900ce03a418c86830d021a146698cd9038e335412983370676086c19e829f0066156c20141c781d23364669809700ce0114035808f0132019c18c86810d0a095c21c83370676182c19e829f0c2207f204bc6fb012d069e3f186f8812f01ac047809900ce03a418c80570d021a146698cd9012e01ec8a582530436087419b833b038e461204bc0e919ce01ac047809900ce0c6434086850e02335412b833706760cf414f81fd012e1844396860b0c0e1eec219843d0aae1e34674922b19c501ae37d806b00ce03a46698cd904820c84022406b834e0c64035916101d24824669406b8df6019c18280e919b2339c669806b08522c42035c0e919ce01d4033831900ae1a1404f8b670dd61c0466a87fb04ae1ca48f2833a80cf03a403386fb19b5019e340868300d6445c074831900ae0964047809b086e13fc63f84b909020d5c1b591c70926337c671893b007e09e40334259a4761a04341806b222e0f9407486e704b2338c6a280c9238e1e12373c06b0df648ec19083e501d2015c6768cd919a62fd421580c9086e31fc1b58cdf077e2244361800d03e10c863408683222e03a418c80570872488c63f803106d6436c66f8cd919c6334c8d18cd5007e0efc06480670da2202c3738725013e4594211855713de33a2035c06b0ed20c8437d80e9063233b43808cd919ce338c669807508521d340c68a4119491d36064807b01d205a402b86810d0a027c37587fb0e521e3c65282a3149e07bc2ed81c70e991e3e18c8a408e6f35e46ab85a31b090c8603587690df60e4c31c86410af6455407486830d0e1a246768cd919ce334c2b18737030e3334871862519d22954309832118191cde2b1807501d2336406480570bbe0724668406b80d610fc18c91610e6d1e169208cbc8e6f48ec07483190d0633646718cd3019213fc2508ca50e130634920406b8df601aa25cc3190d0618e4321818d030e329c27f84fb0a221292035c43f01d2339c1af842701d2336406483190d161a0c32286390d0e334c27f84fb00d633ac249850d0972144465282b719d20d5466682a307860cfc55f406b8d060c6427f848100ae0f141cf806b0f091c0607491788dff01cc0b646fb86324582377c09f23b21b9a13cc39f02a31e6c36840e9834e03a40a8804483fb015c917415183fa03a4340841f04ae32aa074c7370dde07f404d809d083e0c6402b868301d2054469e8d8d09fe12842408cb501c6482c37d870110161f8c368872b00c6459401f85570dfd054607487370e121bbc0a883190d161a0c32286390d0e1a1416b90e306aa1b8c58082b7067e290468040e98e6e1bbc0fe841f01d2054418c8683084e09e46c884fb0f1e1024202850d08ba31cc49d817113a109e60fe80e904f247ba39bc6ef01d2054418c86830c8a18e43428d9505ae353439b916f23ae0a8c15b8ab48e6f07f4074842704f23702384cd6d01d235f4377815106321a2c34186450c721a1c3848d7521c629041aa82b70dc71f84371470983fa03a421382791af11bbe0fe80e902a20c6434586830c8a18e434386810dde1c2439b8797085610a48718cf506aa323c88b8a41056e364419f86e28f2f1a2c34186871b36438c1aa8d0f067e1b8c15f89428e6f07f407486830d023744215842919ea445c6e04709a39e3612377c1fd04ce35643778b6f07ca48e2377cd412479099e20f922322e648fa0fec1fd04ce01122adc05721d5099e52c81fd81d21fd40a8807100ae1a0c340855b0ed2027c37386e90dd6202c40687fb0da21c243cb872903fa099c3778d951b1a34f46cd91171b224594901855706b61bfe27c8d888ddf03a43fa807102a20b5c0ad85a580060fae02b806284cf07f407487f500e2015c2ad8769013e1ba4406879702a21a0c34082671b2a363469e91171b220fac27c8d8906b60fb21f5c09f0dd220343cb8557234a177a133c1fd01d21fd403880570ab61da404f86eb0ff61bfc65681fd01d21fd403880570ab61da404f86e710161d0c13381510d061a0434286ef0e6e01ec1f585a5016202e42ab87ed1a4a22845fb85db17f2455c2cd821d076200cc10c48a18d061a0434285e90bc634cc59647ed80e2015c04f86e710161b443f68dbd19f613e40338dad07720f2c1da8cc91ba91cde0fe855b1ad22dbc1f28cae8ddf1a0c34386890d02358c3128dd10b4a155c8d7892c8b4b01ec04f86e710161d0c3408685149e177c14f81c70fc2086410e826487d701ec13386810d0a0faa0fec0e90fea01c402b855b0ed2027c37587fb0e521ba440687330e121b9c40586d104ce05441c985a50e6e07f416b8d3d0dde366a0fec6390c8215ec0a880710d061a043428b2d166222840ad8b2b0022037c2f481ff194647a410e822100a207f464247378c72156c32083930af61da407487f504ce054403880570d061a0434287371a7a35646cd807b0ac62fb42ef8bf1038e17743a6c219043a455a39bc0e90ab61fd403880570ed2027c908815101d2156c31c8641072615ec3fa807100ae1da404f86eb0ff61ca4373880b0e86099c34086850e6e01ec3a6861122ae09b410e87e104320a7c0e381ee8e9b18e432083930af605443418681148a158c3a6892c948b054407485a5072601c402b809f0dd220343cb86e710161b448f484051b32372239bc3930d06) (ReplayFast.packedGroup 6 0xf344f74a59819208fc10f8a58960b194c32782d2846b1ea43a74231846a1a5c1184b01847e472c1004af986d20f5c1c84af38b921a62563c2d5067a0cc2556c26107d52a160c1816f0076018a52cc1cb007a295e100923107d529562498134949f459c1f5436f8eee0d0a1b6c36f06da1932522c21d011929061f59167138927be3098425089d274612b83389027145c34c480f8e421cd2405c0c300860894405480da3ba0e82004c0750011202e03791bc812f01bc04b45df80b6177a401c05b149d1fee32d91908ff3018488446c380ba1b0a3fbc185232d1fce0398a568fdf090c8fe47e5849a371225cc18509711f8e0c2920a8fbf061490747db884648b23eac06f24651f4e1238c6280d3015c034406580ae01920abc07102ad07be02d81ee810b01bc042420180e608020acc07102b1056e038815a874701741d143a180ba0e82040c06f01010fbe03a83ee873f01741cf43a780ba0e9a1d2c05d074907d602d81f483e7016c0f9412380b2048a08ec0590239047e02c811e82430164090411b80b2046a1f6c07507d90fc603a83f087e701d41f9408380de020a101c07304050fd603a83f48fa3200c3fb47cd90061f423adc8030eb51f1e40187c68e77203c39d46b98ff61ae23d7c7fb0f5d1c863fd87208def1fec37b47bf90163472358c80b0d611e5640587de8ef3202c3ca47778ef21dda3b3c7790ecd1d5e3bc87568e831de43a047bd8f7e1ef21b3c7ef06cd1f263f787da8f771fbc3e947938fde1e4a3dcc7ef0f911ea640987a88f6f204c3ea477b90261f323b6c76d0ef51ece3b687b28f4f1db43d347838eda1e0a3dac7bb0fc91c8e3dd87228d8b1f8c36244758fc611d23d8c7e30f611c5e3f187168d6b203435a477f901a1dfa38fc80d0e3d18be3fc862e8f531fcc31744e78f6a139a3bdc7b909cd1b163db84e688eb1ea423a43678ef60d9a00bc6c5002d1b0636080168d7b1af400b46b98d72005a35ac6b5002d1ac6358801680c7031c02b80629393016c67c49c581c601648c6478583061e124a1c07b224124ee06b90f2853b194c14e45bd8d0216f210dc07b0435084e03d8212842b01ec10a421780f6085a10cc07b04310bbe34282ee8b831a042e044df8d06137a1d8c061076104c602f8130826b017c09a413780be04da046c077011904ce02f81328aab19442aa45bf8d0216fa2e1c6810b8516ee34085ba85eb1a1417a42f18d0a0bc2176c68505d924b603c90d482cf01e40b3416580f205920b5c07902d50ece03083b2876b01841da43af80c20eba48ac371220522de0338c52916b019c62748a580ce312a450c067188d1fd60338c228fdb019c60f47e180ce306a3cfc4110d311e5e12b914c8f1f174c34c478980be06443c4406396e6018a3c4c13d02611e1603880df02de055a3b5c53d00691d3602f874c8ed308ac3aa873f8fde1cfa3a6c19f02610976064825c8e6f0bfc11947338bae08ca396d1b70e651ca62eb84148e4b062c02d82a3158d1c3e87282ff037d1c3628d846a8e0f065428881c0876f01841db470189f613f423b84de8df7245438646f98f761daa376c70f0e591bae3b6879e8dd3202c38346e7a2d207d2371c4330831027e8f5809e8ab7005c45b872c8973037408d4403832202ea133c369072107fe6338202813f027c0338c26813f027c07441b184aa183a074c067187d027e0338c4b00ce30cc038818b247606c40ff868321c61a1c34486250972099c21483210806016c214868321c6019c32286390d0a4684627809f0c261bac3fd878901d2034c2ad82b718460a8c55d830d15f1156e033868321c6313c02d8429032a290409e8c47038a0d7c2b183a10a220f0462944b98d06438c91d818b00e20cf413384290642100e0338c332342313c02d83e9813e184c5b441ff836248ec0c580710d16191431c86870d021a141aa81ff015202d41f48d491af23724682805b067e03340cf82b7198222d41518aad159a0b5c2f685dd1abe31ac8d343e983fe067c3228639056e1a1c3458355080507fe0338c4b036207fc19083e900ce30aa201c4d70dc50fa691d80671866099c0c58071019a016c214809f0dd61fec3c4833f00ce1a0c1f484ff090237146118a41233e311a1f4c07b00ce1a0434280b90862085c10e91aa84cf019c62b41f180b607c20ffc6870d160d540d881ff00ce1a043428c57186e30ac2d182d723e907fe34186810d0a1cdc60491be836307fc34081b104aa32e20ffc6890d161a040d8807b04aa1a1410b821b047607fc069802521f507fe0d8868100f609543428217043a07dc91d818b00e2019c1338c3b00ce30cc61591ff00b60cfc8ac41b1836202dc34080b5195506c60338c4b0d0607fc871806718661a1c345835503fe10cc91d868309f613fc28084810362100c16b83210a1a019c34186810d0a30ac62991ff067e2c1458083e91b8a103c22e8c2318862bf452083bd188d100e0338c368363016c3458689046e06c419080670d0a30ac68a8c1a8643019c61d41b1831601c434186811aae31b467b817101860cfc0d889c9138a1c5c1f488a486331bb404f41ffa476062c03880671866313c61b8c3b00b6034421082d7039a027c374880d0e6607fc10f8c2e84f3010c12cc0c123e507f6261851e838f10c405d40e98d12106204bd133010901ae4d383131369))))) (q (q (q (ReplayFast.packedGroup 6 0x2840e0520597da11aa901c313226a47fe1a091fd8eee206a422c84510720e7442051fb8b2a0e428d5c0b3014246aa8fbc6d70f160f0c8fac39f000e0192191c187064547ce12085de8d871b0c0f851318312062c89851ef8c8e192c0eb51e985f60bba8f2c1c923c3093c0f851dd889a2c3e58787a48f0310841f683830f021e62882d1050761476e21e83b0a3b3403c1e19010a3af029c052860e8f3b091406191e689b7136c3ae45f387de17cc3da879ca3ab01cc0388e7305d638c28e9c0d301192d060c480e302de2d028e8cce90cf5473e5da84e313c91ede3db874ea39b1aa48e5c4610a3d472602f81bd0291471e3ff87c50a8d471634282f70d31470e356910ca38314942a34193832636a28dfc3ff083534a62928d290b4d46f62ed852b0b4d46e61898342a36f1f1c3f54d258a4a15243e5cd250f9546ce03b807b046131ae6358064a363091c3df51af86be1afa8d5c61f08d51886310846aa34f435c34e51a380fa01ec6068077005a006c2e491a2a34b176434e518f8b9e463a8d1c41b083211741c851a18cb6437a8cfc54923371ee43aa51978ffe19da8c9c2ff231701dc03d918aa3230c7419a518f80fa01dc2308418a31b15b4326518b8ba208da8c2c7c90ec945ce2928548a2e3124c09b48d5a2e62352366c65b0d9923560548029026e45c446a51799eca05d477f5125a24a205a366c2a90cf21b344044d0f8ca6343a8b9c4e310b545c603e807922df11dc26f516582ea3ba28b0d1670235456e313862b090d45560e981d50c994546039823f10e5453e28884fca297016c0e486b0989f0da4627514988520d7c2b183a6a28b158c1d2514381c62cd2899c0c3019a3772890c19905d60592884c5a10429440e32e869ca1f7064c05d50f3887a0ed2408c8110ff943ae86e86768a9b14942a650e999b616a2872c61721b71b2c40250d599d21782776ccaf073d37567a985a31f05374606b80d31d81373621183c3195e0e926e4c241048a3d226e2c23f04823bb24b4c34b032625a419c4dc18b460fba6dec18901c6055a062c0c50c2635a60218d689b732bd40404db581c60624527811c9b63417c83c80c908522cd26d6c049020d36a603d82530175367e2e485bc9b3703241f546f587961bd40324d9985d20cca6cac0dd01c63ab237ac6f5020d36461ad8d8d8d6a1b4a6c4c3eb0da61b7c3ea4d8580760faa59ac059166936061108d7d839a28526bcc5390cda19326bac35b06b24262396c23f04ca1cb450a4d718ba615526b6c23f0396087c1004d69844a02146b3d1b904d1358e309826c9abf065c07a81369abb123c6adc43b076934b621a8d2c9ab33c542478f0e9aaf06148d981209aab066417582530661250e17589429aa316a46a6c30503ee0bb26a4c31d2285351629185489a831a9c34c411581de0592087c115003a043a69ec5dd0d3934e612983389857193c3518c2a9a6b171434c4d33887e1832696c371076134a62a387c70fb134963ab82909a3b09ec88842dd861a0b7268ac6550a660ffc68a85ba9a331aa434c4d158bb21a6a689c27106260aa2687c2fd0d31341622e911c9a030ffc26f45ab8bba16aa67dc089083133e629985ba99ef094c19b478f8ca21e3a67ac37d0a8d33ae17d869899d31dcc1a1422984be08a216fc27305bd337e03a80731999336e40087d899b3200433c4cd1886211a405d4ccd8a4a16b2609c25305d6304a664c05b0f1a477c8b691e7001a07c2660c07508521efa65ec07701a602ea1eac36907aa0eba492c92518e12e2e06b8b8a997332bc1d041c7832a035c0e34cb582f20202191c243067e0c8a659c5370b7532be0a88064995b32ac84e83cb212532ae1df83c5212d329e6538e43017e3b92653c0c7018237aa652c02302cd328e0cb80f502c924b626d892c9687029c0528b430a6e182a60fc081183e06ba649c33f030e018a647c2bf026d29660c682a302351ace52c8247039a00ec12e80dd0da21b4c8c4873122ba272410182a30d66042252bc0c9048e073452b4bf786d212845fb4c0d8b8e3032580c21f03962c02642c6d100c931ce2ad81f08ed700f403245798a7e1daa2bbc5770af219321b9c0b5037d09261ba83730c9907fe039824905ae07fa636cc05040531ae8b181f098cf0a8c392917703dd318e15180dd139245dc08d4c3f854630fa62fc14122e1315e0e486d522c607ba629c43b076d313e1eb83b09897017c0ce80ba988f1e9c2294c438b921702596c247039a01cc02d91e710e6290c39c8b2c987f016c25c870322da2722201c05f080530ee05f8c3780720faa619c2d70316055a617c33905024442195c32b017530ae2e786989837068460d480f8396080440781e2984f183430585370b8117f62fe80ba8f2f067402f8796984706bc0418c1f8dbe1c4a1b6c36d072118be21f8b4286cf0d9c3174c1b84ae43ea606c5330b81302637b86e097f317142e046bb8d7606ba5fbc43b075d2fd613982d897e710bc1d74bf185221d443b8834097df442c35e4bed8c46188434c4b8d89be13fa5c5c51503852dce05280a3066d2dbe1e6921696d319fc2654b67823a46643794b4384ae18325a0c11d2352056259ec107166f069c35e4b3386d20eda597c1cd23121cc4596c1ef04060a7c595c2d50661295e110803914ad2c4619e8338961f098403249ef8192) (ReplayFast.packedGroup 6 0x15642af8d4f20ee41ac3108623080a1a6482f907505360914443884920be032402f8fa900aa050c80981851aae36c413880e7046a0a4a2f5d20f249621c47868449077248cc90780b301420184863846b2356432484e884d121a164c82985eb149e40ca2f5c03d00c241c441780c9049e017c7e280b1015e06143ef87f7109249041f5829f0bd60b3416490af0da2243c597890706620834844484d80c241c4863909d00be3f146db867b0ffe201c3a887bd0a161f7c27282a117da0a4c14d884c9e1b11241dc920f01660284030924b218e16242354f0b8772483c9234c998d564712438c4490772483c03088711eea46ac7bc924b193201847ab80c911da00f40308f43049e017c7878f7500aa19ec40387bd0a16061427286d50da21b4c66086df1ee6020c2048ebc9933018479b4871889221c252bcf47048203240e4805f1e2602bc52b8f2f030a1f7c36a9241053e1b447b1918913a207c42b18f8094af02bc050923e90e30f1491983b9077e1e742f98f7f1eda3d1c02f8f13241e009c00c8025098e43fc1c884811e5e150c79c80c7030a00f436a81c90da21b4c8cc871f02421f8c0f18f5b0546038c10e821f1ec63c844a18f508f3b009c00c8651072232622f9c0b3014211ac3118611235618843ce8f411ee23d5421588710be63dac20491c51d7601bc87b8f0b044a3cd22f9cf410ac6093c21580b3014211ac3088621016200941af85f30b42168c7a68ceb042921c67a08f710ac6093c2158611016200944388f6b06be17cc2d085a304363d32438cf411eaa03247b8824f0c2202c4012840917da3aec0378f1104263d341108a490dca1f523cec611080a103c5f68f0d10e2295c7bd8ebf1efa01bc2158f110f3a37560a3920894af3c34058802500ea109c78882130f3a48240a38f5d1d86375452b8f529e2302bc05080550046087417f816503863c2c7948eb71ebe3c6c01c824f04b13c2e02f8055019209048ab82690e8a1b7c3ea8eaf030a3aaa438c0af0142017c02a80231e7e3c2c7a28eb301923724213803910e2087417f809702ca070c0c481851fa121c67a48f450162009410985bf1e7a08842d188709e1b02bc050805f00aa0bec17b81c30f3a3c9479f8f0b1e8a3acc06381851b9201d42138039012e09641108f1905ce3cf23cec05f00aa1e7478b8f5f1e663df476280c90482061403a8427194f00e48ca479d80be01542158f0d194e3cb47888f591d7e061403780390f393c362b1824f085602c402f8055004a01d41af85f30b42168c10a8f0d1d6a3d2c7938039017e06143cec3eb04c21e7274bd20f249536661dc8d85a41e131a6acc241148a09a2604c17918112d065a08fd502ea3b8a5a0c17902de3b5a527c1432411112622480b3015e13f2224c4811d2e0f241e68b410886112422383b900c2017c0138019249e20ec6ac8391149d35666ac848107920f34030805f149f42e47b48fb9028e00ec06e8a4f204d35661e684812466018402f9259028e35647d2900f1e8600ec06e8a4f949e1f8a6acc1470aa219442a1806100be008c01282c71ab23e447ce803b092212240e486d50c9a1b4436986d90dd21c7c3a581e5051a36147da82ad05160b5417487851f093616030805f0fde3eba163c6510a86120403082c71b3208746c280610da21b4c8cc871f023a000c00880dd03c63cda6ccc0611b321b446c2c6d51b0a3cda6ccc06100aa00948cc811d0242002c06e80e305461efc78f8f61048e250c7a742c7828e01840118025013206340c48185204240147ea84910912315c326829f05d23664163828aa4b3018402f8fc520e23ddc0a4905301ba1b54368919914b242bc1a590f6a4af195434d525587fe16ea927ce9707920f345a0844308920ee4927883aa4a70a8c1268d56a49f12040308027003205140a190b920660e4402f80611f8a061483880250a86414c01e86d503921b4436991990e3e1f8c09081e30016038c151821d0fee3fd485782471286422274bd20f1d2e492e25788ec9d2f2d040308e97088611241dc920f1d36492c0a281471c06390492792518902131a927c06100be386c0c280dd1cc62cd41208e7a9d2f018403a80711d2e38b4926c4dd1949492e0308b41015e028428381c11c812d062238b4111cd07161a581c4a49307248f95247828a133a922c3b9098d48fe0a381c4998b0d7c8a48cc507d948e618691409683110c90792390776017c1e18e1907823a541dc84cf098e43fc0a284811c7e3da40c280dd023a1bf45af923f09a22d0471584dd1d22490e1af83eca47f02cc05784faa47b06248a14ca5815e329291dc027003248da91cc02700320ee491bc593072148d605880af068e0ce2919c0b3015e1a0c27d490790ea221c0ed8906a463148c2a3522f854646b2916d22d1bba05d4712522d82f205bc6ed522983b6153a604c0831812041a907c67f241d32e600a80051971489e3bf86d29ed3018491383c307923da2913c0611c060eec7005225804e00642a98390a4431b5436881ed0f7d2fc61388bf0a43f01841e083cd1cc548563e58d44a42729341345211815e018402f8fcb218e0a8c2b190b313a2433241cc843107212a4420511b8cba178c88d520f816602bc030805f09fa13ec33484770949483601180190219048e0fa91770245482e34c8621816602843105209815e)) (q (ReplayFast.packedGroup 6 0x470c17d8115021638ac15f8c6706623a0a434c0a1003221a4112808d1bcd21a641a82cd057e48d443b886b10d20c4c74148679cc2090472880b100aa009420385d70b92104474882151bce109c3ce8043012d207e0308c51188a0ef462047e58f3a025a373c0b3015e018402f86430c721a0c25284fe86430ee42f9840d081e101413c80e50aa214542898235015e018402f86e7238a207c19090e7068e045473b8e7b1cba3a0471d8e171cfa37947148483084e03043f2481f867a207c422c2ff0475207e42291330162018402f8055004a084c40f886710e2221c7298e111c6a39540c28875084e45f2443c0432376021243ac185036521c6120823f1cb5219e899806100be01546f48ddd1bd637646e28185084e4562422c0b1004a0874109879d1bbe087c6f1484190ce0b4415f887510d21fb632d918122511b9e07283b90be6103413c84050dce439c3c5c29b0f151e7611082251c951e2e011801902251b9e05880af0d0a0cdc04f45f3804e006432883908bd7088404b4565a2b6159a2a8c55101c9157681383c3205515460a2920c899b050c90644918ea244a2163c06120e2487c83741e5a0a60f3482840e583ca08d4421823501ca01842488f7503ca018470183cd1eee19fc0658f6900be3c3c7a187ed0772009c00c84c70722154416384450b2624020f2c0e500c2380c2488f75079a3ddc0658f691936017c7878f430fda08d41dc80a1004e0064288850f1e56061491283911e6e1a642a1803d03921b5436986d70e3e1c5c0f281e3035e06cc146821d067a0c0c0468ebd02e2088c78f82e71e9d124602f82790a1a14541b1c149107509e611a88d681cb03941e283bf046a0ee413c83630f3a1fb42f94363878a0f0c7bf88431e720b3452b8f5a84f30ee407283bf0f3a0f141e187ed046a028402f8027003209e41b18f131e8e3db47bf85110a1e3cbc0638185244a0e4479c86990a8600f40e486d50da61b5c38f871703ca078c0d781b3051a087419e808d06063b040b882231e420b9c7a8436380be143428a8f6f0292211401380190b060e4213cc48100be13a413c8f131efe144479c8ca51e5e3c8406380e30daa0d868b387e284f3017c28685151ede3cc40a4840f194a3b0c7918171106503960728361241e12ec70483c1077a157470382791c010d8611a80e506c2133441484811bf6017c6f98c1d0fda0ee405880af00aa009c00c855d06c6381c7b484230782382487f8391091212446fb85510c9a061406792531aae450c6ff829f1bea0ba419d44cd80be21c425e814886c712046fd806100be46ac3c58e0b1bee158c0a388ff0cd615ec32384a486c30d841e083bd1c0e38042ae884304f301542748871080a37dc7028df9081e329403a84271bae09e46fa4361890237ec02f8df3183a1fb41dc8e0906c213a4438850d0a1e37dc7038185019e3da4211855d244a329434c8df500e2038c3f2816d1bfe0a7c91a4361910e3822072c3b90dce03949078839099a3822072cdfb00be37cc4388df7030a2104704850d1c0e3da421180cf0cfe03941ce83630aba0d8403780751bae102c702455d9bf609046fe43639bf607246fc4361830a177a072cdfb00be37cc02a882711f20d842f5824d0546479c0b691df0026039407383a70aca157447b43618ac6093c8f391df074e004c1b1836102da0a9415088f78cea1ea43fe484189062102438c5110a2a38241e08e068dcf017c6f982350dce37dc0a38e090782120c703851511ed1b9e6fd805f1be630743f683b900c201540138019034606140a48d990a1a143c7038f690846033c1c892250aa237e434c81c910e2382c2b1824f11be15ec33692351bfe0a8c41086e690e3017c0d181490a1a381c7b483b9004e00641c880cf08461314438839d0b06237a438c5d91bf6017c6f98055104e23e492985eb866a23ea11ac3b90a02112411a920f10e217ac7048887028e37dc2638e070a020ee4240878b80be37cc0c28dfb00c2380c02a91ab1bfa382c6e480cd0856158c3c583a7001e004c59a478b8f16477c88591e700160472443c3b9099d17ae4388501241e08d41dc80610bd6491c74d48718a023a5a426c6470c7612922f5c3b9241e491c05980a1077208d42f5846b2356483c9258ea91cd2158c2c488de8bd711249078f0b24963a9211ac3b9241e21c4923887108920ee42f583bf078a08d433d87ff100e20243e287510f7a1ddc28584e109ca48cc4438063235621345278d2f052a2fb414d8880949f031c02f8055007a293c83590791f521014122818507d641d466086d0949f24347de8fcd080a10ac2b18fc923ca0d7c1f6890f96be1c9a486c1c9048200f406387df07d60a8436886d30526462438f81e5246207c2426c05f20be425c8518fb3208a1014215824f213e01d43fb4063818e017c7e5907720ae061401e81c907d6018c368833d231221341a08907849a4902443c0c70166028402f846b1f9641dc82b8185007a07241f580630da20cf48c490a1109b41dc02f8fcb04821f7c2afc1f1053e484211ac5eb078a11241dc920f0166028411a846b20ee415c01e81c921420324120884907d6315c16682bf0da248448c481f0846b17ac1e283bf10e211241dc920f004e00642c4890d046a48dc2acd0bf2356430211ac42b0bb2483c41783c5077e0ee4919839d0ac6) (q (ReplayFast.packedGroup 6 0x13a433ed20f2496235a11ac0e500c204041dc80af0142008c00c883912323a645278e9b095a0f1c747867d0a3e08d434b86f71d0a1fcc7168ca502ca137417d808d08311fce030805f1c3603747318a590dfa4574602824d0142006461b8de9011a08bc729821d1ce207243f94c37808205d408346f786a2018405880af184638b419b806100be386c06e80a100320b5417d808d1bd201040ba8dbd020e1bdc3854c23815e008c5b4c2e302c908d60308c45114208d233ec05f0cfa145c0a4884894af0d440df4a4f949e12041dc8b68949f051c52780e500c220e448c81471d323904067805f1c36061428080dd1cc6015461181af0e2a2dd425c8a59053e295a611c17b01c9295e2d28e84949f039403088390a02390448c8e99019e1b9c62288a10772028400c8699244a3a3c52781791bd2175c0464a4f81ca012403089191d32033c02f8e1b030a20e428080dd035e1c5437b81068dcf018402f8e1b030a037473180b1015e015437381af0e2a1c4c5ba91870972296414f8e85068e0cc416a82e30f0a38b2373c06102f237a405780a100c2008c00c816f0dce0232524c17918452466072805f10721454080850d06c5245e16884c6907320e41688061121a3a6c2409244921b12a425688fba41e240a41cc3b90902018441c84c91d3522fe0308e3f1c8a0eec72048b98776399a443cded0776379a43bce79077639fa3cfc5190f3d21d602f8e190776387a433c2a30fbd1aee35d83ea90970a7c40148419cce033c71b46c78d8e114241bc1c903dd1e2e2f185668bd7178c18991028b4b02c405786ad0671154606482410f7e2cd436885a4899b36dc1e58d9c8643158c8f24279839a177a072c2790aa20c84072878b0999144e0ed82952336153a266c3b9077e0f143c885130bd613323c8c5f31b4d17ae1e283bf00ce02c402f8055004a1a642068fbd20d632ac28a84070192090481690bd030a175c2e48411084e085478285eb210513361e283bf0786019c1dc8dcb217e08d6912869881cb039413c85510642144c11a84cc879f091c524423586421544030883704f2145481980c7046a0f3c85c803f07d6017c0308fc50a2a40cc0c280c720e202c405786d70e2e06cc19e909d0fbe0cfc14f8339215d0f3e2a8805f00c220dc7e2827906421454819907108820df41e790530f221f143a8890d213920de19083cb04f203942a885150a2608d40308837204e32b4030805f1f7206140638d9d20ce019c3ef829f05464294420833d068e06cc34c87150822098461b8f029083018483382411b3a019c05880af00aa009419889d12176210434c84070bae172420890b5042a3c0c21490810bd700e42f5484180c2008c00c829b05f60b840858867108242041108f02906f0ee413c85510642144c03385f3081a1e2c34c4831915a097c473478b8f160392417c0c900c240f4777803d0fcb08946c445138fca207c289806121360f3484e481f87860f1428990a08fcb1f941e183c5103e20b635680b1015e017c28b851320723f2c3ef829f05460ce4859481f8a2641da3f2c7e50a260b1a3f2c7e50482207c064806120a60f3438486a50d5a02c40578061105a0ce4417879d057e2122417c2bf10951f96120881f01921a9435680b1015e01843f2882f110e0f3462b829f05460ce4416482f8392090406487df106e1fdc417883114ce21ae86c9134903f018402f8fc5079a144c7e147e58482032435286a90d5a026c3f2886b10ea207a435c6ad016202bc0308877248221aa443c517206521de030805f0a2e3e4243ac24101921ab405880af00c20cfc435c82d10d30ce414f8c56905b144c856481f917222f445f8a670caa179c86c869a8fcb1a9435486ad00c20f3421284450a2e246445c891720660cfc19a43218aa209e4072806100be0c8440f82c71d32386c72981c9099a1ab435486a50a2e390473d80cf0fca20b419f8837088a22e2416c061016202bc74282bf0671207e40f8ea5084639642668e690392017c71080b1015e015435686a90d4a145c7238e81030a033c12088371d160ce414f81ef1486479c4178831105a184c8a348378482061402a82a3067e07bc4119168903f02c4057805f0782399c70f8483099a1ab435285171c8a39fc3f28869103e20dc45e4869816202bc45f8837867e0afc19c8e88903f033402a865514ce1ff486b869b0d3e10ac19f882324a51f9641b884b10920cfc3cec81114cd1336266851e8dcf38b41cdc2fb02c90c8613c80e50aa2145437380b1015e018402f805500460064190881f0f3a3a6c7108e691c8e396474a818500963a0412080cd0fca439c14d839b1bde10244338ea1021608748e182fb00ea109c15f915906620cfc745439b84820724112839a90cf028400c808c8737025c042839b0dc220d652181f08fcb39a412080611d3602c402a8025080e175c2e484111d4208546f784270fc91e7607282790aa20c8440f85130dce02c4030802510ce39ec43486990bae172420882151bd21e7441a82c9108121a60308e7b1cc6090472981c9053621a40308e7b0142008c00c810b011a37a4112884090d30a6c34b80611cc6017c70d80b1015e008c00c91c305f604540858e2d057e319c1988e8490cf145405880af00be008c00c83bd1cc2386471f8e510392061473c8241019a219c873829b10d2) (ReplayFast.packedGroup 6 0x39411a803b0772018402f80c706a60a84152809b030a3e947e18faf07920d9c12e8fb90da61b5c36d871f0e2e1e9c0da805f00c23e94013801907223e742a181c908a2097c0f142a5846a0394063803b0772018402f83e720de3f0c84d80dd04ba1b4435d91990a021f8c240890d054a431a1f3c23501ca031c01d86bb06cf140422442a5922e1322150c353046a039406380a100c2017c00c817902de0a847e18f071fe60614046821d004602bc0b282d500be01847e1906f213622c412e92410da242b439891211afa421a150c0e502f208d406380610142017c02a8019079222141508fa51d9a3ee4046840b043a3f047d788b100ea108412e86d10db21efc3a581a504c90a8601180af01ca08d41e4888502ca05e43928061014200641508eef20ce0234205841320b641b403a842104660bac81e906104861fda150c18501ca03740118235079222140b78179018e00ec030805508863bdc458825d0fbe490436886d3054a0a8477e919922421f8c77a80730d6623443df847107ce14c41b344438e4a0d4c11a80e5249a110a222c4dd02cd110e45880a1003202342eb80af004606140b283cd018e018445083b9082a17cc34c89191146110c2128421088a4314861850f0c3a240248cc07300ea42141759241215522c6030802304820934123908d224241ea451c185018e00ec02a9194910b05bc063806100be01545a08fdd1f0a3fbc0c2840b1fe201d42108fe704ba09048a9472586a608d407280610142017c00c88a30e4a05bc45883c9110a2d047ee8fef011a102c1178ff11fc63f6403a84211f0a091c3fb48b180c23c1c1cd8ff28e4b08d4072872506a61404063803b00c2017c44283eb0dae1c5c0d7818503063e12442c697194a0e6c44248a381ca05e442b488589ba1062392c353046a0394063803b016202bc0308b670e4a01fc0bc8919149e20cc224906f1fe60b3415f83eb14821b4415186e9215a2cac6de472586a62d9c11a80e5018e00ec05880af00c2017c02a83eb0da21b5c8cc86e90e2e2da4442906f1f863fcc25c816f1b7a2a14392829f05aa0cf419890ac910b08d407280c700760fac36886e900c2017c1e6844910860b3416482bf05a222c4442888f120609c44518f850d9a060c06f816f060e055a451c0c700760fac36891990142018400c80dd030a1aec0b7808d1fba0bec52c87fb11452da61a98b67046a0394063806112322d047838185089206ba5b3c235018e01841cd8919030a2d9c7838eef0892210c77b87df053e0b34171824124823bf2171c0b1015e0b8c1984b6781ca05e41cd8919030a08d4063803b015e01840118a4f089241bc0b282e705c6421c85682472481293e0c280c70d752466072806100be3f0c766840d889210321cdc0af0142008c00c839b011910360bc885c86a702bc030805f00460d4c0c28183030e3e147da8b6906a6061402f80e502022464286840d029220ca48cc05f00c232ec450870787721b9e05980a124090d4e11a80e5018e00ec1dc80b301420d4c23586e70e0e293c5b3891898c71fcc61bcaf504b92d9e030805f197631dc06e8c08949f02cc05083b908d6018402f8055081e102448c864f197636746d783cb00ea36dc263861f090235cc6dd84290aa1246603088a117d91c1e05980a1077211ac03088a11a862fb2373c3b9016602841a9846b046a039403086e70e0e20bc82d47078c22031c01d80b1015e018402f805507d61b4436986d923321ba436f874b0fe63b3477b84b90fde0904136829f1dfa0cf419882e305aa1e1476b46e7816602841dc835308d608d407280c70076103c20483eb0da21b643a58611018e00ec03080550c3e1b9c383906d20e609146604707818e028400c8d588dcf018484c807500c2017c82d8faf2126410406e8d7522950d4e11a80e5018e00ec1a98aad0e290d4e280823501ca031c057806100be008c0d7817906a63bbc5a08ecd02ca103417182e71dfa318c77a440d80c2039411a835302f21b9c2068f030796143478446e780c231dc45090e686a70184450840f081210441a986e71b3a439a373c06111420f2c373850d1b6d1b9e20890e686a7028400c808d02de031c01d80af00c2017c02a8023045e0bec0b28ff11fb23f8c7f78fdd1f0a0d6c36a80dd11a21b4a11ac06101ca017c70d80dd046a0d4c74d87071c82061408e8b750e2a24645278e990dce033473d46e78a02018402f8e1b030a311445081af0dce05e43cf8de8949f1404030805f1c36061406e811d16ea1c5462288a10142006406781af0dce05e46f4808d0bae143c34c491980c2017c70d80e5046a1c1c720818501ba04745ba87150e061d2c37e83b9149e3a640678449035e05e46f480cf00c2017c70d818501ba0474381874b2216398c02a8919088e111473d882904820c62527c0611c8202cc050846b0c22293c02080491bd2103c7474a4f8dbe01843f98de91233028400c808d043a01847318e7b0482033413447f382f21fca468c073039a1ad241cc0410fe70304041470780c20d4c74d8517828e0284383435380c202bc01186f706a6059c716435380c21bdc3f98de9188a22840508019011a20e442b85d711a2054c44d82fb0d320d4c28b90f69073018402f84a7020239040a4816f10651fce030805f1c3603746528e2d03122d9c61b46f7919a)))) (q (q (ReplayFast.packedGroup 6 0xcf405880af23aa0cc615f83308a1703749288b3489930214033823510ee09040318147117e03340c280e501ba01540378179073206bc0d6850106ce0cf419f8e931d120d640f282ad916a313405980b1015e10ac7538d3313a215c42b682ad09fa1226244864c87331c543888b750f7e0d461cc811c846b22e4730406780c6051c04280e507720efc11a84c906a2103c80c8067081e403467e80b301420154064825d04821b44286846b235610245f6902f20520e6c66081891fa50d4626480e50076018c0a383511dba02fc7fd87e520150d46264823500c6051c04280e50a160d4405f80c91dbd0d461dc8405028e02cc05083510a2e1844298c50d08d50d4601d80dd00aa3b7c1a88ffe8a2f00ec06e825d04821b4436c874b04d2145c772807506be452c76d451781ba0974368919914b21b4c36f803b00aa008c1a88083044205d48008ffd22423f3a285c4c9010a0efc072803b00c6051c06e80551dc202fc1a89002899b483c92844c9846a039403183b90a1a031c01d80dd0cfe133211ac08501ca018c0a38235099219fc06383b900760374266c3eb0da2466492887e286a301bc1a844c9877e0f0c01d80dd00c201542ae901109923b9c03780bf200e0d460e483510daa0e546c644c9a00e404401d80550392102c81a901d00ea0d7c6c6825c86a3072403780bf0daa1b448cc9189229604741cb809903e108d628083b9077e0f0c0a3823506a10d8e466839d11bd0d4601d80a1004e006480e909520ba031c0c283910a86410c36a81c90d761b4c0bc871f0a2e3be211ac2cd028e032401d83eb0da246248cc80dd07720d442f9823486a30f0c1df90692056413c1208350846b0374064803b07d61b448cc86d30dbe462428083c300ce0ee40309225046a47640c286bb0fe6143c0b78ef10d320e6c7ef423581920f0c1208a5906c608d414f87df18ae401a1b1c3c3204641241a8c7e303920e740f84235816202bc19c406380c6021411a83c3078a0d4483b80e506c6147c850907701ba032412e82410da246648c48a5920ae42cc62b81c90696157a1b1c08507860f14416881e86a303941a882a086a705e40b78ed886a31454031c08500c623ec11a83c501ca0f0c06e810100be483c42481490346142c3e0877706a20d4c83b82cd117a428412e86d1233229641a1435387720f141df879100ce1b9a1a8c0af01420d440e14063816602841dc806308d618440728235010a0f0c1df83c501ba0d4c655906b0ab20974120842b0ac61b448cc879514b21e742fb4353877202cc0508063247611aa031c235010a0f0c1df83c5077242fc1a9867b100e20243de877700c50d4e4219077004e00641c882cd057e160c447921111fd018e28584e500c508d611a867d010a08d41de83c106a63a4c1dc836311da009c00c91fa86c7021411a83c106a6399c0728483020202bc01186f7107623cc8e48e570f3a22b40b381c9062a319c718435381ca08d415085150cf90a86080805f06c508d607280dd010a0a847238185046a108c1cc84271d4a047475086fd080a1b7c74a80490fe610246f7423581ca040402f82a1029220747238e6906a60a7c1518e8b030a39a406e80b3015e01547408241019a0c6459a8717090213f405880af0a0208d21a9c81d030a037402a84cd235a0b1e0668e808543021407282c71d4a0eec2118e95099a0d4c2648531031a0a84745453181ba01548d6806f00ea37bc2058ea085430ee404282c71d4a0eec74a8531031238cc61182a086a702141638ea501ca037421183531cd202c4057829f05460ce47454531810a0b1c07280dd1d4a108c1a990f6899b39a41208e808993034474043539cd201541a58e811d16090406882a3031a46b440e82bd10410b1e62888b7077202cc050851508d60d4c355835124150a869128c51116e204a11acb1103650796020806f01ba06143f980c10dc21b745ba86b90f7e07a408d41b58e46078a042c23501ca018415084cd036a42741e6909b00c2103c77b80bf0076021436983ea810b02fc030805f1f5e416c01d80230dbe020c042817520823f9c11188b120f6315c89082a3211906d626683b9054206d407282350076018405080270032132420782c704ba1b4c38f81e503920e442a18517948a078a264c517019200ec0308531058e097436886d323321b7c2648f07079a3c22298c0dd019200ec03080af07d61b4436991990dbe20bc52c84c91dfa0d2c5c544c980c20094041808502ea1adc10e822109923f644a1903e8a2f032401d806100be3f141e68fc307d61b4c36f840f1d9a02141128f9c899b145c0da4081844a0202264c06100be3e7482380dd14b10f9e12080c90e110a860da823500c20f9c28b82a08887097c1a243e78a2a018422183b901660284310846b06a6188c1a883e68893051c28d920888870ee456184cc87cf0184450869886a7145487b42a185420f341e590b6854342e41e490c6836b01840da82a120350a960c6890685430394030805f036a3e4406e900f046a02bc011825d04821b44398919914b2408415082a51dc62d048908165202a0b546c042a581ca08d40da806100be3e4406e900f04ba1b448cc8a5920421b643a582410192028400c808d043a099419e8061201e401405880af10d10a86030805f1f220374807825d0da6457401d8106836b) (ReplayFast.packedGroup 6 0x1d40388e2f0a1e0e6c34c41e9819e061406e8055073205ec0d74095810a039406e8063094e019c0d682350106108c0f284bd098a0cc42428395019e06142808055012a090412783510e0a1c6c25c81af03d2005c08282c911010d4604280cf0a02108c07287a708a20d440bd886486a3439433a4331819e06142808055104e23e4198811c83cb0214072806300ce06b411a80830846051c25380dd00aa079424084c1055a06140678367023a20a4481833196ea494c59a8715048206cc171c6c90cf50ab621180dd016602c402a8e4300ea0d7c71a80470392005c89b86eb22920e9c1f78e490aae168430741e59b32018a041c14700aa0b8c0418e6703ca3912041c2e3028e010406e80831c6e03046044083808201fc06e83b900aa079471d8e4322660904213835f010606240c68e251c7a143490784c709020ab43c3914923563922156c055004623448908e38810701540f2804100fe01bc06e8023235a0ab415186df11a238f40418e39224248b20f2c04100de03740c280c103ca1fca171c14701ba02cc057805505c6103c6f58ddd1bc201d4213835f030a3794066824109920ab42408b5f07da143426884f685c70c8c0a38e451cfe0ee40c28e9f084e01d473385f301ba0154066824109920e648d68481053e0a8c7448d850a0216940d781b3244a05bc19e869905c638c20f2c6e10dbe2dd4156811d013a0e540f24235835a102c1dc8063080a019c0428027003208d40378ded06ce20a425e8391104e0e742c1882a846b06b42058063080a019c0a3808501ca02bc01182351c8a38ec6ee842301a20cc40c484451c490cc60208e370482015404b82251c6908d60d6840b00c61014033814701ca037404280af00aa008c0c282351bda37846f280cf06ce09041cc81af088a48b211ac18500ce039406e808500aa01040bc80c11072292436f8367055a399c1208e7e835b019c031814701ca03740428055035a08d41988351030a143420484111cc239e46f38241019a05e441c86df055910461dc8409030a037402a83590092483c208809d012210ac15686df0fe646ac6f84411881206142088de11bca0904066850a8823061402a80c103ca142c72e8245235639aa1a8c3b90a1a46ac2048e49085649342084331810a018c03381ad046a051c07280dd00aa0cc41a8842706be13347308e3f1cf23a0c1208185019a48ba266c0dd00aa01242668e371c7a296437e86b5039238d2266c04901ba01542668e771cba296437e86b503923932266c185009203741dc8055019a133472f867f067e090c2648399090206cc28084c6899b03340c280dd00aa09048f391ad0d720a8c0e48e4e86a30ee402a8e431cca39f47438185019a090419f82a3073206cc8d68501085646ac7514331810a018c03381ad046a051c07280dd00aa0cc47218e651d2239f40c283590092033412082ad0d6a072472a4331816202bc1a88347099a0cc428bc0a100320bec04644cd8d2e106a264c185019a2cd21a8c0850646018c03381ad046a051c1a880e4882338dc71d8e252266090433f81890a150d4606e850d077202cc050846b082206142648351019a30e45f644c997da30c41208c38882330a45f643518772109c2668b34864702c40578cf1013d08d6059802700ea08d463f88a4846b0c8c11a8075077202cc05084090822312434c879f0c4611aa191c23500ea01bc1dc80b3014230643f08deb17da101c235826b8a321a6211ac07100de01cc0578023046a376c6f182e702c908d603880750736102471741ad80ce02140d6823500de01c4443839b1c620eec7154235810a019c11a88770482018c0a388bf019a061407280dd00aa0e64156832300c6051c03388bf010a21dc066818508460d9c13581b30c221322191c0551d260d640248322835b0214033823510ee09040318147117e03340c280e501ba01540d6861104d63a4c1ac80490a2e0d440398071104639cc71886ab057a304c1aa4517846a090406680af00460cfc744851700ea01c48ea8e9f1c6213743ae45179d2601241ac8185046a037402a8351855a0c8e35a81c91cad0ab637e835121dd09ae0428067046a21dc1208063028e22fc066818501ca037402a80230776108c1b3826b067a0cfc741855f035e05bc71591211cde01cc363426b848203340c28055004a06cc38a871907322dd43a5807300e229641358e6f1c563a0c10e8942835b0214033823510ee09040318147117e03340c280e501ba015428b81ad06ce06cc1cc82cd104506b611a8241028e22fc066818501ba02bc01182ad14b20a8c3818b750df21c5419181ad05aa05bc0b28e30855b3a4c0248359028e22fc11a8e89059a061406e805510460e640d981ad0a0215641568e7311a243ba28bc067010a21dc0318147117e02cc058833d067e13242158423084e3a9c62688b51d123a7c156850f0c1616cc34c44c980ce021443b8063028e22fc19f833d0992221c11a8241019a061407280af0142015401180190a2e0eec1b38e830abe06bc0b7808d1c5608740b2912105aa39bc0e6856d942a1ce48a8455f830a037402a871507322dd40398071097239bc715855d853e355228bc147117e0cfc11a8241019a19fc0c280dd077201547498e8906b2012428b839921de23447398559035e14042854559804605bc8908e308a2f)) (q (ReplayFast.packedGroup 6 0x210e0a982de88bf117c05d48418c9e1a9434c483997d619d2419c66106261a72417c4610d521892416c30d14ce449c5fa482b8be244f453348298872095410d803318e1209e41187918f22205a411c65d0bc61a6a410cbd90bc62f4240fc5dd0bd22e4240ec5dd0bd22f4a409c4ab095e2de2408c0350512201e23d864c8feb0c3434e47f38c9e35023f7c2df225647e23f2c5db17ad1f8640886788fab0e742b345af8a5617a42d747c18bba0252191c32317291ef62ee91468f3f1f2440c869c8f2b0e3c2aa47919002299a3c5c5e322051e1e0c780ba8f03195486f472599b616aa390c4ab12991c6e18e919d0e3325c434e47118bc64642384c2550c151c1e32a865b14d51bf606591dc8def19846a446e78182307a372c5c91a2907fe0c581fe8dc3012408446cf8cba1e2a361c0cb23ed1aee1ad87808d6f03446b146b381963732050c5cb014119f602186b68c4310ac8a24607832a453a302c041196917de06687ee81cb066c0724445833611122f9c0410fe516ce18991348b4b06844e8455f832a2e2a2acc0bf0fa9130603886810d0601d4673911719c601cc66a8cd3244633b432086390981154e2e38cf88643066c190451d833624b228bc5890b360ec2285c5630731136e038807305bd133621f8255017513062b1857b11c10f5621d848f07a908ae0ed822a8973200433b4485803a00c41c844518c32436c33d441381920e62208c03b192510361ac83a2873710e412a85b90c110e6665c86c2872b10fc1b3c1a109f50d8e8bc8fea86a70d4c8b28fd686a3198c32c865f181d0d1e4a784e312350cc61918b930bb62e5a191c5e30bba2e3a0d6c03903590c8607e84da824345dc09042ad839209340f7411583360452150c53b0069025632a809484bb0da45f942598d56189211ac33b06720bdc88841e58ae6476a0d6c0bf1b720faa0abc2b11825039621b84dd09f502ce2e4853d07fa16ea058c03b1b3502be30280b90c0d02861068232810b178c34e88170eb61f34153862d0ad1020e8d4815a8103013c04640638cae148c8e38676804f158c8f0400980be0ee4072808500c6002401383c500760efc1e18fa91f7a3f2c2078ed11f6602fc04091ab1f9a158c7d086b70dca4792040c05f0012018c04280e5004e0f141e18fcb0a2a0a82013c05f1c420f041de8e1f1c32103c6ec867d00be040428a81491c1e05e4419400980be018c04280af0142009c0048081010602c4707408387720efc041805f0fea02cc05092050786017c05780a11f2602c60a381c081030024013805f00c6021407283b9010200ec1df83c3010602c40ab8fa71d9e1fcc61b8fb082af017c3fa86e681630ee41df808300be1fd405980a1240a0f0c02f80b3015e06b47d3840b1f8e3ec4213835f04ba1b443bc815707d90206031805f0012009c07280811c3e0d9c0bd885c8103017c61087f50e0d00260138063010a03941dc80b3015e017c6ea808106fa0efc02488751c26383c8d58e171c460334120842b01620e6c2048e0d1c3a037c0b781830012055e26884fa8163017c7098e170482383c0f2869700aa376420d8259249a3832040c0271baa017c031808501ca02c402a80250102384c70781e51c3208d470f840f080a376470e804102f2109c1af87f30dba1ba43bc83ed07de13442d08ca51c1a037c0c1825902ae091c16a821b1c2908d6031805f01ca0d9c11a8dd9073638340b7885c846b103407240819baa017c01d83c3046a3e7c7c980c70daa1b4436986df1f62462402f8fa7039209040f8839701023b3c1cd8f8700e2037c8a5408182f2020211ac03b00be0ee405980a108d611243088235081e0ab47c68ec7017e3e3c7c582250482359c35b42ad8772103c8d582ad018e00ec02f83eb0da21b4c8c486df0fe63b2c1908ed2855b00ec02f8ec91f2e318c7cc423580be3e8c8d58fad1f7e09742b186d1231247947cd408380be17cc65b40278a1a018c0418085035a0394013883a83d31b8439081e283cb02c402f802500e601bc0388e151bb2383411782e70425009e1dc805f004e00640a384bd1c1e0e442a18e111c2e017c70981c90482079402f8e130392011c05080190dba1c743f981e3148a37620f2d18903e2155c1b140838772021403181ad00be039405880270032009401d83c31f4e020c7c980c70722150c7cf81c90daa1b4436987790dbe1c7c3f981e31d9e08742058fb11f8e087c213835f07de44247d540838cfe017c7d385f30a3a3e7c0e48fb10192090404185cf0aa6167c20985571d9e07c437286b68107017c0a387f5010506b602f8875077e0f0c7dd406380c620ea04ac6cf0d35020e05780a114ae1a62033c72703dd018e072808500c6019c11a81ad0106025403f84410772489420c4095810a03940318067035a08d4041842308820c8c0a38095108239946f0836700ea39740a38e37030a037401181e5023a2cd45ba824310e21c5472f81af02de448471341e58772051c71b85f3016602c4057848103ca090c72f84fd0a1e489434c8517068e0cda0f2c18501ba02c40578055073246b40d9829f067a0cfc19c8e5e812b0394042806300ce06b411a8083028e037402a80951c860ab403a835f073a38d471d8047039209046394095877206b403181e501ca021403382350106110491284190a020c8c2f9809503d2) (q (ReplayFast.packedGroup 6 0x47276bc615236e151a769c31d0f393b3e3dd88189d9b17747334ecb8f16478c6a24e678f92399a764c2ff0d560d52209c24108253b1e3309125226934260688d089d4f0d6c02586bc9d47015c90d4e9f884e0d7c1cf421781be060c0ac41d5842e084c0ea85ba9d2f03d422246f580761bd21a7c18902390d261a783490d313a461ac83bd07051c262dc87089d0f14cc2de4e779cee1dc273fc0c900c90c2618483409cfb44b42f84e7b8b6647f47034e79885607244064e778ec239ce13982da9ce3436c33b4c85807a452c6424e6f88461bf2735c277060e0a9a733cd151ccb07dc119455b8392156c15646c388461b0a35bc2450d6d398e2eb8794905316e441440a185f6028233ec0c30cf939862e491be8c0b03043024e5f80b6488272ec0592359396e0c19130965f091c597480d8ac620340134e57830a385a72ac3c9007e0192729c72b0dae0fac00281f09ca31b0c1e1910b0fc6004c0018eec9c9f01c491e4e498bb21852721c3010d3138fe06b914c99d333a433b4e3d9b9a13a45dfcb83095e2efa71dc07700fa106a71cc07900fa137a6fccdf51bf138de03c807d01521c0270ac63d0c7e03fa29ac5350506075a705c53503ad371632a8dc49bbb3854571411180a2044266dce0b16ed19be3378cda86a30d446ee4e35a3ae1892718c5ff0c4938be2ff85bc844f07ec11347b78f6e16a2716c39d17d1201e33588069c5701e403d91109c3301f470c4e2983420bba713c313061a27fa711c30d05b5387e21884fc9c3b065c0994e1b832e03d40984e1986d600d270bc0dd0239385656c84af159d36260518d889b8b0d446e2460f84ae183a709cfe9067e3f5a708c43b076137ee6fd8a5a9a2719846894e0b968a0c1c57d4e07861a0d0a702c3fb082922c603a8429116137ce3368df50c992af655e8df29c070c345574e0186d237da6ffc4af161937f607c864c9bf730540fd8b449bf319bc4034df784fa09fc01a4df5850637d2157c2af0c9937d6142803496731a6c350865d16720c345b5455180b615426f9cb09063a2b2a6f8c46f22752f165e28be29bdb2c9c8fc8a9c95670c341898ab2986f30dc5ad4deb861a0b626f4caff063a2b0255ec313061a2af26f3cae5164e433c5ae40f3861a0b644b886a081e303c4079864c83ff07340ff4de1861a1e2a6eec65717cd376e3c8925686570c4c8a3432986520caa6a6cd4d1a79249649284189bb30c4c19a4dd5945a12b45134dcd970612b45d24dc9968e12b45a6474d8e9a12926e2c65d17c936f60648c5687670da41d94db98a4a169a6a6cd4d1a2936c618983409b37177487291388fab176c3ea4b9384be2e4a492c437124936668fe869c9b1b0c4c1b788329b13029c27f4d8588ba07f26c0c46308ae02ea6bec4ab17412d9e5b385488a7319ac32682a18a720a825d6c79117591f8632a87e08f9712ac516454d8f9615326bac25f21a2141c1a2476984e21da23e8c2710cc21f426b3c5cf0839358e068872c9ab31de436e456d847e15b26abc0d10c2609148ab48f78cb623da6a8c42907d9352633a90dd22e535061a18b5a9a73469c3f348b78626177445b4d3384be47fa692c4e1145d1da60ed87688f3f1e7c68ac5250b5133e6450919b22e533c61388ced83b63492671cce30681117e22a845e99d7013408848138cb2204a673c0a709f9338e365877499b711e43264cd98bba2e4266ac3e506fa1052669c5dd106533068888d3905dd32e612f8616996b1774330869a995b20143dd85689957072c35c8735142932968bf86bc8d93097c3644c7fa1d219da3b4c769052131ce330869c978b2f142578b88810b19840424c6784e2196c1534c37986e2d42631ca9b152212bc5444c37895e2d1a617c56323e5307e1fb8414902714ac2ed86788953307c40984a8841f2fc41764025804a075c10780ba983f2e7c5e184ad16f912a65d484a9170d304e32a865b0cae2bc2604c52b0bb616a25ffc2ef05e201ec5f8c287051200d25f5c25f06812eb62ee9256972b14ac2f48d5122052e4e8ff869c857b0c9c14082b7057a04ca5c8d0e514cd2e3e53387fd21ae24325c5cbbf09ca278a5b4c1db0caa22fc5334b678c521f2a595c5d110e92a862958bfe933b444417782530429266e4cd899d09c62a824cdc4e109ca266a588c64905d92b0e86e86748a7714ec0eb4a8f85020cb4176486b819a49222f0c3130bc214141a191fd22691786189886b0bc12a165d984e313c5295e2718a8e949f17a4447916b220529262e882588d931b2433b4a45969e290627189c293b72edc27189e693a317643124943975e138c4ef492d85020bd248cc91909c613844ee491f86262fc248ccbad09ca276a48bd0eb238124362f4865d0d3523de13888f692030854176488582ce22141784679873a12b4480867892071dec3fe4901900a1eec2b348ff83b6148c47dd19f114123e6291865721bd23ce13886650f5123462728bc2917f1ffc3a882910c5a437a45ec4e5152122e62728bc4916f47fc41948b58bde17b4458c0dd0991229632b86769147076c450c27105211fce17b87f2911f14ac2f485a68a830bdc140832705dd0de61bc8540910f1a141408d7886df0dbc40d488582ce30ba43bc281065e0bb243ac68519d521c605b833890d306ac48f48658ec6195466c485d85fe1fca424c31321a9) (ReplayFast.packedGroup 6 0x1b443cd86011d3e36cc28484210df918066d78dbf0a1239ba25accff185200ec03486d10f363a7c2058d02869f129c08081490d1a0f640efc51f0c6a12848878d5f06e2137a0d3cf33146104a61dc81090202129c15f81a7007601a436b87b10da21e6c0948149069e31846af84a1096a077c0bc850399fe3a7c68144b58d260df420d434f8d2a1a4c11d83b90ca2194c25a899913be07e6799898283bf0ee463a8c7b07ae3a7c63b41a78d2a1a4c6148c1902f230b411d8c39044a260a094c101094e04240a483b9007601a436986df1d2e3184094803b077201a4369915d01be041a094cccb18ba1814667822519ad042625386310c6a1ebc30081a70076069c3d783a9057e045c0d183b90ca2194c03486d30dae457438f87b1096a304c33b87ff10121f143bb8129152a2a6453f810915263514221801103bd04a608084a70f5e12841d482bf0772069c03486d70f6212d460981f90cee20243bb87fd0eb21ffc3a886d322ba1b448cc81a30f5a04a428180dd023e1b841a7450387b2140c66146e1831a385a1a7c2710ca21a5434982a901ba041c89781c305222d4c06981db047628720d3c7af09420afc08b81a3077230841eb83d901ba31046268c31185a30e406887cb034e442c3d886e114b20d3c08f84b5187a1fec6128ce91aaa1cb461a47cb81a2072412086510ca61cac3a481ef054630f42d28c550c262f2c54c81db04d11eb6327865115b22f0c5de8bbb16a212c467480630f5a1ec4188804923321b5c70b806918411ebe0fc864f173e194434a86930ca606545d48ba1151a3ccc3e581c301a608ea0fcc3b9094e1944329850103f202e428a88c507c6163425887ad0f5e1ec48cc87a50dae23341db8ba318c62e8454689d9119e232c1ab86570a46041408186bd03b2437a466c3e307720afc25088cd196e330c6108ab381963952466ce17031a023c04d9217189a30f461c84530b4a184c62a48c587ae0df4328858d118a2e8c63180631741231625386310c6a180609e84a483f3129c30081f9036e1a4c28a83e3087632f420e41f9894e18040db86510c66193c349837d03f232f4205858d09de10fc5d185bb17522e845d28657122d07e623381b70c021a4c28a8da503f202ea300cf3f1199045e166859b022e363425388c51e7e2acc27784f10c0202ea559c4a71e791806462811709d22acc15f8ddd0bb218047a38e2f0346193c7a58b3910361ddc3278f431a813d2e3278be29e8f3d1c6ed8f4989c62ee27a3cddb13d138be253868d239538ae31986931c5d377634686930c4a118408b4ab3894e231479f8ddd022e363431b86950d1a1a4c71582ed09e213bc05d8255192d23166ee86370d2a2acc177819b094e045c31b869505de23141768e2b1b1a040434686931e8e02ec668843f0c493d1e3468693057e09546af8f490c492ace6318bab022e0afc6e48ab3066a17647a34ddd822e129c34686931bba23147a5918304ae325a7a5c1170342363431b86951c560cb405d843f1e8d23160048f3f11893d2628a81489e8f1a343498c969e833d046ce83c518813d061de83cb1889377608b84a70d1a472c0db868d0d260ce412b85150c49318e3278ba8822f363425381010b36045c631814899d3196c6744c63859a06540e141178c9e045c1668c36822f193c254812b1bba045c19e864f186e194c63182711e813cf63188635005a02b428b84a5025623526c6c4a71e7a166c6c64f3d8d1a11a479e4d8d859a1a343278693057e37747a381a301ae18942ec864f186e36345e24f478ca6193c6318101094e0afc6ee8271059a30dc0a481171e833d045e24f458ca2099a7a1c64f15c62f8c18e8b24825304a40ca81489e830c4c7634f3f8c6218d402f8061094936963498da488cf1a342338f3d8376147a1f4c0d107d13ce633682b69e6f172c29b85bc98ff14ac2ed8c7e9ccb399486744d9891e24521bbc37709b231c279ac11509bd3cce0ed88be9e5f032436a4f2d8792425a6fccdf900693cae21f8437196538a60cd8e28944303247954a1f944a287c3c58a209e5703340688e449c1f06240c18e0e90170cfc121880a9e0b3c1436a4f298d061a62793c31d04ee0b62792c5dd0b51182e21f860a9e431c9c36f867c9e3f118420a4ed58bf632ca71fc07b04aa38fa5b6c17902de3b52581c24d03e52b165b68b03063a2b12285c42b0a153c6e0c380cf0de10ed621783b4914f433c18388a69e3347f48dc4f17833e13fa630cc61199605e462e4c6182ea05bc6304f119e223af2738ce711d653c4e7618f2302e23cc2788cf2b02e23c7a738cf1902e23c92406c1cd0856203230cce710c3107a6021822503d219f2305c2570c153c3e38b87489e1b038c08e4f0b81c60562784d15504253c1e3d3844c9e0b29341324f0386be109c1d04efd84ee0b6a77cc9fb0be2285a77bc19b02c93bd60cf813487d309141f4472d8396087c3964ef18aae3bbe0e481f09ddb067c8704e1d81ea38721b8c43506e20eda773ccc90742003e0078941802a177a48ec941035624724b2c94912ca06ac4904e878b8e3a1a155c05900b60aaa39bc5d10e6d3b668cc82ab1db2016423886b096cf2dd435c84711c2d22fe45f862716cd22fe45f86769dcb032490980649dc711cc35a4ee18842113a76fc2f905393b6e32b85e90d353b6615382ab031a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4904755434986923ae40c5818d1d5a3a5c7554349886e023c04c818118b63164317860f06920cdc30885a10b720b542278eb518da1e8a406c19d0c4204d424ec493093918860a0849d9bae0f14761415782ae3abc3c4813d01ea3ab40c589691d71055e0c08183030e3ab475c8e1b1abe050424084a11bae3b0c75e83c502ae477c13091f482af1d1c7598d5f0942055c75a8ebd1c36375c0a08ec3078a120424e84a300f2017c62d8c590c423b1412b8c1b0b4a0cec19e82e91d6e19341368611168518864068621000e32ba665c4a1075d323e2b1835908560e9a59dc57123192bc61eb81e4958b2b1474a83c3217d2b161dd83bf1d49240e4ad894b095e25422b5c8a5120615aa55bcac516760c1c5784495958a0c4c1868ab689171254245864c98c728645008a0b063a289250cce2714120c1c50c4abd957a336a2b5c5230ad531863d3844e961f032c5878ee0960303445804c5da2163a9a613c04d022530960288112981b013c7a24bf78c9216dc11a4bc3861a26f25dfc0fb02c92de61898e0296a32b94593830716b92d0602891149673323c0a44b2980fa01ec5fc48d980fa01ec03c82f50c96137a453c25f114d0d4e1a98f1290b7216c272918f11b12c6e068872c96333c642d94af98d0602b471b4af58bae21d2561cc270b7d296621391ae829f05340a786be85e701ec03c828105e5272e0ba8edc84472d047884221939608846ef821f1bc9088611082231c9928860b881ae85e301ec03c82fb05e127be03d807905f234724e5cde31c96089473649c780fa01dc22e8418937b26e42728b1a919f00c423e88cd9dee137a465c9cb139a1e2c4e348c596a213944e148c3958647023e5c4e513bd1ebe58c84e313711eb63d68b2909ca26ea3d6c4e309c226f23cbc2fb0dfa082410746fd806a058c5ff46f580f601f460646b3860208ca302c30d1b32381a13ac27502060a4a300c30d1cee381a2accaf50ab115ee1f28db88a07193c4b944b18786348a22ac3f90b750e962bd859e83a30d2c2d241cf819603246bd41298392073c14841178cb6460445041098c5a0a42009c0131236042427289508213004c4a684e9068d00960ed921480270b3408481170026009409481d106f601a436b87b10da246243cd82bf0ca21a5432786930ca6167c2ab83a508aa2e1c5448b4716fe230c56784b10cb609c42808677117e3ccc3ff87fd03b2151451387610fae1d641198e6503ee37fc0508bbf1a2a242c8f280e11db111562ab8d9d1a7e347c2b984b51ddd0dee1e583cd1b45074600981090252045c328864f08aa07441e5859f0ae6155c69f8dab1a3e35bc8f291630161074608481170026009403486d70f621b448c48455085e194434a864f0d26167c2b9855703a234dc5c28b470962097c280837a83a3194432784b503e207cc0e881c9170e46845bf44b5849e09046c14455802604240948117004a19443278f4100d21b443cd91890b3e155c1d28d431a4635cc208c1c9075b09040f843a5881a0e941d18d3f013a00540f84129822e0094094893b081e0df420883c508aa0eb467f8c7708d71b4c36f85f288ab040425384548823103c08084a70292101403486d10da61e6c36f8bf7082217cc281441198ee3a7c63d4129882204a41e6860508d6102c30084b488d71a4c23584188c0b129c3188635027a12945bc446b894e04040a48e9718c2273a094c117004a0df420883ad0da61b7c3688db3078a04a46958d7b0c0a19f463e4411894e009408086931e8a013c20c8d2d082211565fb8148882304f420883cd00d21b4436986db2332462436f87a708aa32a470b8573013634c46848d1688ab155c2b984551a6e47946c144558cfa27bc64144118aae34ac63e85731a96373c6bd8f2123c90f76211844c875b01a41f583cd078a02fc6d98d9d081e31da094d1890f361944327859f0aae1acc1d283a3013a00540f8893b1a9504260098109188230b408b86510c9e167c2ab8025057e30c461c805b048207240f887270e561cbc36f87b1226e04a41d683c7189a0f7433e8c1887bb1024624807506b61ad406e80df184230942508d5e875b1944327859f0ae6315461c86950d26194c5c28b79170e2a245bf84b10c260eb47998501189a0dee513846b03bf022411d4129988231147a0840c821330b408b80130ca2193c2cf8557186230e412081c903e21c9c39786df226e19f460c804f02122be4622410982120ef41e08c41081e3132084c651081a0e8c62083570721009601d80471859004e25381090202052415f88d502520094009858d03be1bf21a7c15100d1077e253868d03bd004e1dc80d507b20f741a7804900250d3e6208cfd1a7e35bc6ce80c70482142c2088dab0f2e361a009c34f188a33fc03480c70da61bd43bf801307050d3e1ac84090706232c3be80690f363a7c62440258202129c08481290b1a0afc0a483b9069e1eb41ee802519fe33f43d78c28804b035446a805f077218cc31b863502de1154204837b0f96065c65180f5004a00d401b88cb00d231046248c45118a3a7c3cd877c91971b44369879b0efe23146ce8e9f1b412316748838306b636ba3e5ccdd184a33843d7c0491d22489c03447ad8212129c15f81290b1a0d3c37ec3b907c6181625a840b0c0230e46268c49188a2884284842321da3a7a300c03b00d2) (ReplayFast.packedGroup 6 0x3b0475e84a11bb907fe4e28dd703ea016c07a8ead00e239b48f3812f017200c40c781ff1d7a158c66e8803078a0a7c761862114a907fe25083b7075e155c1dc889083eb04bc05c80a501ea3ab407c80f71cda00c40118029011e062c75c8c1b1d8a375c75b8eb303ea3af42858cd7078a0efc7608ec31d76124c20284df1e2d07d662d8c5903e904be07c80f70062316c62c81ff025e3af40fac4a1220e0eda097c12f1d8a00a4011818f03fe02ec05e81f51d723acc07a8ead1cda158c21582b51d5e060c21642b5817a37446c6850b1bad04be0148023031e07fc05d80bd03ea3ae4759805b01ea3ab403880f901ee39b40188c5b18b217e42d085b51d7e116c15a87490c9a16dc5fb8eb5053e04bc0e689c90e4e290c6028b5f23ce080c0aa83a8856b07fc0c780f501ee07d475c85f9056a128c5c6445b98b2316c0c780f501ee03e40fa8eb90bf216d475f85570aee116c75e45b58b6a16e415a864c8bf307fc0fa8eb901f203dc62d8c591676183a22dc0290046063c0ff80bb017a07d475c8eb301ea3ab47368427085a060c7578dd11b1a0e646eb442d80e2200c773829f10190ea62d0853707ea0ea41af8ebc856b0ad411a431988763af20ffc1ff0563375c0648eb683ff107c0fa8eb91cda07fc158815683ff107c759805b01ea3ab40388e6d10e6479c8b691df087e3b140ff8435085a3af4760856319b61f6c6eb41ff81ea3ab40388e6d083e3acc02d843f1d8a479c8ef8ebf087610c475e8ec10ac648ac6eb41f588b610fc18c917f08b617e407a8ead060a3acc07c80f7005e063c62d8c5903ea155c2bb8ebd09ae07fc75a44d7831639b406d8031039a0b5c13c83cf02b6109c39384d11d7e301463885a1040507fe73b85b70b72193426f894083eb00a4011818f01760c648bf845b0bf203d4756818b060a3acc07b80db006200bc3a481ff1d7e212c73b91011d6a13440fa41ff8062116c31d8ebd0bf203d475680711cda062c759805b01ee03e40148023031e02ec3a486f10dd60c648bf830501b600bc1af81ff1cee3ad416b84d702b507fe02d818f18b631642d083f509a2250432685b703fd250625184fe9097016c2d085b903ff07fc75a47498c763af42118ec108ca183231dc4a107510c6622d85f901ea3ab40c58eb300b601c407c80f71cda316c62c83190c76108c2108ebd1d7e12842bb83708c7700c407b80f908b61b5c07a8ead031601c47368eb300b617e418c80290046063c20f80bb0e921cac182802f1ba23abc75b833f04da184431d8ebd084e3afc3068557079e3ad42dc8e768c77316c62c85771c5e476a2fcc0230052063c05e8e3d017610cc760445b804600a40c7845b0b8702f471e80bb08623b0222dcec501ea3ab40c58eb300b601c4736845b0b86479c8ef85f90902128475e856312820e9a2fcc5c30062314c75e8eb30ac6016c07a8ead00e239b40c591e704c2477c2fc8ef50c4238dc6eb45f99d66158c07a8ead00e239b40c5884a8b8703dc07a842b08523af475f911906e1116e7628eb300b603d401880230052063c2ab8e970c7619ac33681351d22170c20f842508563b0475e84fd08b62fca2e1c5a10aae3b14756818b060a01c47368031003a008c017887306321ed48bf87170bf23a9421b8f2b0b861a5c2e58bff04253a960c580db004600a40c780bb09fe13f426885010376056c757830d03653a4607a8ead03160c1475980f71cda00bc7484e978aae3b1407a8ead03160c1475980f901ee39b40178c5b18b2193429b8e919cee3ad413c80f701ea00c40118029031e10942158ec11d7a117c88c8bf29cef086c8f482149cdf17246594e6d9d6639361208eb6971b2e3423f84fe9c9710fc7624d5d8ae63572034c72f231244dc36883a1000e01a271ec0cb1bad38de03280070741063e6eb818f03423ae20c7c18f033e3aaa0c7ceb30546093471b818f1d5e031c62b8eb09c6f1c0c8b68eb30546333e1568eb09997459c90b49c58192375a0c7c191031e3aac4e28eac881b103475d4bc5892e132a386c3e10e190ea621e83b683eb0b5c0ad41239d8a10940688557047a02e424083a9178a3aac7598011831a0164151812323ce05b4521801103e9048e005800d024531ae30980d1047a094c7598eb51d620f3c8898d40978b0eac66545859d8a0294212842b08523b0475e8ebf091e3b0c2c285371b3d16161d4911709d243c42c28bc50bda38f45ed41219d5606247568557090207340908eb91d6e095c762866b094a38dc6358ebf0b46333a090c23d031a0a8c09081f49c6f155c2d08ccf999e3ac26fec0f71bf912fe25f84a102912b1e11f821f1e0a2b1c50a4e2f877202f4713d2171bad2e360d085b91719323e8a48c8f18da3afa70bc01103e1380e1e183c51d8214347614dff830e090c3df4de58736187c06c4127828204f40934de3a2c607ca6efc4330a1a13f259cc4230842109475e8ebf1d8a15cc1b84127825604940938b389bbb0f645f94dcf83de458c90b4da5833e04ca3c6cc8f0ac61e348b691e49b33032c0324d8d8786375a6a0c21f04d10dde21b837684f301cc13c4d1d9aaa3ab2684c181030a3aac218850d092613f266ec5630856477c52183a119b700540134cd781a2093c1e1850a999f087c3e94c6d880a3aea635c4dd222d2d0e9248eb0800300040068c6a92d3)) (q (ReplayFast.packedGroup 6 0xac00d802d00fa3afc2138ebd0ae60f648824083811e024404d800f031e01847598ebd0fbe219c2138009053e3ae475f92170b4a1b5c19e844506761c5c6ca8ead05aa06cc280808281f33abc6eb8eb71d66023c048809b013a063c3ef8867053e3ae42d2833b067a0d3416a80f91b2a3ab4041850119a206cc31787170aae394a041c09b083e13f41ca848109a2020c3f140f9883e063c05d800f18b6316417484451d7e109c75e80f909fa126c24f85770c9a47142d891d681f33344317851d0aed023e12b8eb310ce3ae2007c18f0052008c07c8eab011e3af407e8ead001e10ac21384231d8a3afc76084dd21c603947578d8104ae3acc75b8eb910ce375a007c0f91d5639b406d80230052063c097815b001e3b1407f843f0176046c6e88eaf09923ada08dc15b023604bc0478ebd01f23aac0e38eaf1ca2375a0e3c15b0236023c75e8d8d1bae071c89b86db242d071e0478ebd1d6636340078ec51d6e375c209855701f23aac7368059025e056c08d80ff1942063475c862f0c363a7c1cf8ebf002a0d22007ceb7011e3af4759856302b6046c09780f91d5639b40118029001e061475781c71bae335c760415b825e3acc0478ebd01f23aac73682b102b63b142b180111d72094c75b8eb518d60f3c760872f226e323a0adc12f1d6603e47558e6d01b6095c12a8eb91d6a063415186fe825f0ac40478ebd01f23aac2418ec309023acc011802902b60614757812f1bae3b140ff81c71d82335c75b41ff8172181a0adceb3011e3af40ad8eb903fe094c12b8eb71d6a3b1403981cd185d07fe24081ff01f23aac0478ebd00b239b48f38261046a3acc73685df03923ac211ac39d1c4d056e07c8eab09023acc02c8e6d0546056c11a8ec501fe479c5218cce846b056c759808f1d7a39b42b1880303ff03f475680230052063c03a8ebf086e13746c480ba82b703f4756818f0172056c03a8ebf09ba13fa0adceb301f23aac02c8e6d23ce290c0ad8ec504aa272475a415b811e3af4736856303e504be21f860681ff03f47568031005e01cc03a8eb501fe3afa08fc563001d03fe21c85b90436058c638400f9992003c1d340fd81fa3ae40148eb7025e008c0c782b50176047c7628eb301f2052c0478ebd1d5600c400e80ff084e108c75f8ec11ba2375c75787df0c3e0a7c384823481ff03f475c80291d6e04bc011818f138a0ad405d80f91d560624038814b00b239b406d8031003a43bc8c381ff053e0cec16a8bf102b603fc268847b1b1103f675b8eb301f23aac15180fc856b047c725423586762fc411a41ff9d6e03f475c89c5023e3b1407c8eab031201c40478ebd1cda036c0118029031e05b424084831d8610fc60d8ddf0c0e036207ec12f138a3acc07e808f1d7a03e475580230052063c20f8423017637446eb88671d5d04be4e2811f1d8a3acc07c814b1c2a3aac0c4808f1d7a39b406d818f0172095c12a8eb91d6a0a8c16b812f01fa056c21184d11d8213fc690847b17f9047e75980f91d5606240478ebd1cda158c21582b51d6e271408f82a303fe3ae215ac11b011e3af42158eb301f23aac0c4807100b239b4439916d004e375c0fac0052329047e0478ebd085603e475581891cda01c475985631005046e0118029031e170a07ec0f91d5601c40c480db1cda3972047ceb31bae047c2ab811b053e03e4755803118b6316415181f51d72023c0c281891d5e3ab421d834b01f603f46aa8eb5079e462436882b5242d07d675b80f91d56375c0fa811f0aae39b406d8031138a10b421e8e532216047424083af07720004448442d9cda27140fa811f0aae09e475a80f91d56046c1518eb903fe0a7c22d8b43085a01c419e8d1c88b7047c2ba856f1d8a046c14f8031003a008c014802f031e316c62c86131d823774408833a885b27145a1826d001a20d43a341ff84a63adc75a89c504f107d66eb81ff0122026c20f811f0aae03e47558e6d01b600c490b83b9075e12040fa811c83ff026c07c8eab01b61b448cc811d090207fc59c8ec083ff00c420f80db013603e475586d12332047424083d9075d047e018843b076207fc018843b07620ee407c8eab1c7a375c08f809b031a3ae475b83d71d76395436d87a7089e0ede30886130c5e3b121d4ce3d089d047e018843b076e03e46eb8e3d07620ee42408eab01b6332c08e411b8876375c75b89c50062046c1d88557075e39b408f81f5a216394c759411b9d66375c08d910b0dae1c0c8b683b91cda3adc73f800503dd046e1dc80f91d56046c047809b03123ab407d80fd1d66047c0fa81ff87b23b0208fc0f91d56036c240811e83eb3adc7368031031e316c62c83b70aae15dc0f98ec50e5e184c3d384530a0213f208dc0f91d56036c08d412f8e16290c0e682a303dd03e601881ff1d8a03e4097863b1d7904be09781ff1d8a3acc0fa82551d6a3adc12b8eb913920a7c07a8ead05ae271407b82f51d6208c410f8a190e5907d609781ff1d8a3acc02d80f51d5a095c75c82551d6a0b5c0e68eb7138a07d405c80711cda036c0188727148630148c391e70406056c21385a1075103e609781ff1d8a3acc12a8eb5039a3adc4e282571d7202e407a8ead01f203dc7368c5b18b2155c2bb8ebd09ae1bb40f841ff83fe3ada1d4c4d118e23afa0ffc1ff1d650ad61dc87f883ff00c40ff84250856) (q (ReplayFast.packedGroup 6 0x155c1e791890da203f424b8b6f1d8503f6759818f000e3af4030800d1d7236a475a808f00023aac0c48ead00f2126c24781210175023e0068eb900163b040038ebd1bae3adc75989c5091e3b0c1e69217189e03f2008c4a11d79003600080071d7a06340a8400180163b0401580071d7a018475b8eb30482375c4e2800f031e023c75a80111d7600fc1e48ab31d4600043688075001a155c8c48ebf1a5a0dc40f78435053e36a475c82a31d5604c43c484be8023023c75a807b00163b0401580071d7a018475b8eb30482375c4e28057031e0da400891e700ea3afc21a8da901763ae412a80ff0aae048c00083b9122903fe0038ebd00ea3afc21a8c4e8023023c75a807b00163b040038ebd00c23adc0c7801101fe0ec46d480bb075e3ae412a812281ff001c18c408f80163b0401580071d7a3adc75982411bae271402b818f00e6073413c915123ce155c39c87b504c22acc75d8369002234b48ed83b11d7e3b1405c85a30c260fa410185f5067a0c345968eb88023375c75b83b901fd002e00580071d7a375c75b89c5011e155c27c8ebb007e004455687988023047c0038ebd085e023c2ab83b106ae004475f8ec5031e01840e281571b523ad42d1802b07dd023e0088ebf1d8a001c75e842f031e01840e281571b523ad42d18eb3039a00ac75b8241001e0f3c3938c0516be080c16a83f109a2055404741c580223afc03a81c51d6e3acc12089c500223afc03a8dd700ae00ac0038ebd0aae13e475d803f232907160158eb71d6609046eb89c500ae07d42ef41579d7210bc0c7818d030e3aac75784a10a2a13f208fc00707b23af2008c0071d7a07140038ebd0aae0f6408f8eb9000e3af448a802b1d6e27147598241090200440a8411f800e3af421780611bae3adc759818f1b523ad41ec8d2d0aae10141e78ebb231200fc3688e7f07961364761402b800e3af408f8ec10056055c76284291d7e07161ec8d2c823f3adc7598241138a375c08f80f91d72001c75e8061084a10847628ebf00fa306a0abc18f000e3af4030802b1d8a10a475f91b5083e3adc7598241138a375c08f80f91d7236a42c283d9122900ae75b8eb3048227146eb811f01f23ae40038ebd00c200ac60d412f8ae643ca08fc0071d7a003c0c7811f094204ca08fc0071d7a003c0c78127094204da003c2e91d6604bc76082b51d6e09046eb89c5001e063c1cc83c51d86001c14f811f22e23aaa08fc11f000e055c75c8dd71d6e3acc120812f1d820ad44e28399078a3b0c0c781851d5e380c0a381c4800f3acc0978ec1056a375c75b824103e64624368872f226e047c4e28399078a3b0c1f580071a120e9c75784810862181a15ac56305690ba62138ebf025e3b046eb82e9077e31b2174c12f1d823adc75982411bae271428582b4823f04bc760811f056b002c762411f9bae3adc759812f1d8209044e2818f0a1610ac08f83c509023b0c2868e1e825f0e4c75b8eb30482375c4e2818f19ae04bc1e184231d8a0e642ab82b51d6a01ec12a80bb00be3aac19d82e900ea209475f859b07350cee0c683491d710ad67598dd71d6e090421189c507860e642ab8cd71d8a0e4c09781cd056a3ae412b833b06923aac625807900fa3ab475f835f0c1e03fc2d087350f32080c0aa83f48693095c0c78c5b18b2062475680790c5e02ec30e861b18461a6219dceb300e6108c6eb83c31d6e09044e282e980ae487215aceb3039a01cc2118dd707863adc12089c500ae48742118dd707863adc7598241138a373c0abc18d1d563adc7598241138a0a7c0ab42b1847e3502157c3c31b3108d61e48b0f06b636642ed86d10ef20fba0ffc1c9007a36640adc1e30e461b620a8c4a11d5504be75e8eb3087e3b1466b8dd6823b00f405e806481ff2714130921681fb3aec01f83cd076e2c3c75f86db0f4e1b448cc83cd0482271400783710902128475580f91d720edc07e811d088a365207ec09b075103e6755818d12d1035e2998554801710cc30f8eb7138a035c757812f1bae3acc0058ec301fe03e490b86d70e2e03f40a8400b9bae3ac401e8241014a035c75789c50c3e10cc007818f18b631641f0867f02b60abc75e81ff0016155c03286090b3e1b442d085330e6208d46b68eab1d6a1fdc6f280751d7d0abe2b98c4f03ca18242cf83750b8e1552005c67f04822714007818f18b631640ff8557073a18242cf8533046a3aac3fb86d500160d8211ac141026604c42468499055d07fe0e48241138a07c40e3d1890da21b520adc00f0106317c75540f98ae63af42ab8dd71d6e10cc06b8eb304823abc4e280ff242e394c20986d10e2e026c8c480f903e60cf419f829f0b4a3ae2097ceb31d6e035c75789c50c3e09046eb8eb1039204bc76186d50da21b5c8c4871703e203f42ab81518c5e3ae2097c61f08660f84298411ba2423ab207ec187067e03e628281b281af035c76189c50c3e10cc07c811b1d6a1b4407e8eb281af035c30f84330e19046e6eb843301fe019401e8eb081ff0f2c1e28ebb1d7a15cc62740fd801e063c8c483cf1392155c14f87891d560a8c75c8257069618242d08b2e81f3375c06b861f0866063c03d82551c7e100c03080091d563af42248ec30906485c0a88e9f1d7e0e6c2ab8405081902461b48af0811f1d7475640839d5e375c04780831d6d023e07c802b801e) (ReplayFast.packedGroup 6 0x3c8c78a8f5d1f063dec038818301c60334214816c80170bec07b84f122be0c04087867f123612ec17f86950d161a4434b800b0a3e1c3c06983630dd724e4186893e80170bec07b915f0602043c8718353081208bc207800a8cd33f5c7c48ff71fd222c47fc400b8cd2002c7eb8f891fd63f9461f8fe0801701c40b780df1f2a409481b9009205a404c02c835b008e002a334cf311e463d9416bcf3b1ea60b5c7ae45fd89c62a9225dc0f705f612ec334867f0bfa279c1d487ae8bfb19fc33484bb060203dc17d892b12b624e42fe8153129d19fe07b86799e9227a2334c2ff127d03de27480f68c7705ec0bb86008c4f29b48ce8a5e81ef03dc1d843a382e60d0a07bc0f705fe231418083a315220e8c18084e513310e8e17d862709ca0e8c4dc46278c4e48e418682730c42205440d87510eee0a4c1a1816f13b9189e17d89bc8c4348e44b885b88ad7195c2b540f781ee004230dc3071df9182618683071365181e45e899889e72f0c46243b1917227a207bc2fb0cfe03da145c01d051503de2c5859d09e616dc3348477076212946518d010cd2129434a868b05821654168874d01ee448a2fec8650b7117e63a785f5a1ae16ca26cc4d912c5177e73e92388b8705bc70345b9861a39ca243c46f090d03060c180c08b6f0fec46745b5884e490a08ec5d7023916c62e78f1e88cf130c233421782de085a1a8c67306a116162e888448af3171476a4577884a355a2b2c6590cf115760618d688ab7171471843518caa0d4221ec43d12b5097648a825d083103060608a208a3b0624786450b80b20634439450589ba4402093c127158a0f141e083bd1d25049e093850507960f1c74c4505a16e0f347474127824e42e21c5c5d308ba0e2c20a44d990d225121c9c39d0725135e2ec8dda897f439433b44af8bc60cd2251c5e30cba1112093c127218d127e1c8804f083112765fd815313e1126624c8c0b0bd2304224cc5dd0bc6301a24bcc0f182e176c60a448d80de015c05f8ca688f70ffc79a847f021a01440268e6088b7148c411844f9d9e1b3a224c5c10b76095430644478d5a343a222cd390c2910f64a584ad129910e60398c78886f01441c844358422075a216c3190acd104e2718a28881b178c5c8440389ca260a1fac277121504860908a270b3a28ec2c68a35104e28f2090c4af088e28ec2c58595146a28cc51e85230bc6185409087eb077a1f3436743f18846113a1f4c58b163d04260ed87c50ea204242a443cf8a42189c8d285bc876f00ac1d7c6471a010ea618687e087470c3432a869f0fc2206c28287771c0d0e662bc8bf881af174c06b43958cae48021c9c6630f561dec2b2406180c23802003c429000d092612483ae86eb007c017810c86e702941b94361809e0db21a6c6ad23890d26183831d16950b5e066833f05ae1cb219dc3bf195e3a7a18cc07514b10ba602b824123290ad60fd8c08854716a48c282d884f306c430782ec822b04548b742398d52074211ac5c924a9086601982130432095405942038a7e00aa0fac5cb041a0bec11c41f38b9e34620e8c6811a690716450912d1065063e2ff85fc82af338c30b41558bae046a0a8c5d7046208ec17d8829083104de22e841c8263256c3908950824f2b141e48e9a824714dc299859e8243148c76b411f82960b5c26f83e5149d0476341811b8ca6390a07fc5d50aa903f6793919d040203e637d8158813707ec79340938b9608ca041c5cb041a1702015c3ff1885004646889e6801b095c87d400b8546156a003c35b1b81000e1fc8e6e80033acc7268007000202f46eb800b0106000c6e884251d8a3acc07c81d11d71000e005800101b2003475f8eaf00563af40038eab1bae3acc00186d1233246241ec89151a5a12042ab8e170fc500360038eab08520042001ceaf1d66001c7558dd700020364005802b1d7a02f41f5800d07b2000c75d84f904ba155c2408e5322161f8a041c00b053e3acc04d80071d56000405e91751bad00ae0038eab0002108c2158ec11ba200460418ec4801f09ec76f400b9d66002c0038eab000202f40528dd7001e063c75881c900561b44398918903de0a7c75b8ac71d6a00441a58eaf0fee01c408d40119bae063c75881c9000202f4052800b00561b448c481ef053e1cc475b8ac71d6a07c40038eab0022355472f81891d5900ae7588dd7007a000405e83ea8023001c7558001017a375c039807101263ad4756855d22e900366eb803f000202f41f58dd680173acc0038eab1d72063400080bd120e375a003c00700223adc7598241000e120400586d10f364624006802b056a07c400a83a28057001c240800b0da21e6c0068eb71d6609040009189001e3b0406c8423073e00540f7829f0f11003624e80068017375c003800109263b0c1e2811d1d61001e007818f026e049c0994001800e3af421d80071d7a3adc7598001001a3aac0c68eb9031e0624756807900c2306c762800b1d82184c6d48eb50482271407e86d90e963504758400d801a002c760802b000e3af40308eb71d6609046eb800f031e04dc14f80fd0da246244e481ef03e63ad4002855700f60dc459980bb1d7e3aec12a82351d8903f6006800b1d82001c75e8dd71d6e271455992171d760ee4047c369075d00360058ec1000e3af40308dd71d6e3acc4e2818f001a3ae46d48eb5011e)))) (q (q (ReplayFast.packedGroup 6 0xd8e8698bde866f05140874201839a091c10043199c1e38940c28e0c82e301ec266406b80d605c44df42d986662fc466042c7870e3812063c03b018e0faa132c499092d075e1b7878a810310640408414835f082c29f81d6835b0ffc73741a581e230920a8ca81132a054c536414f860e1d7c30d4107845e35c42058c4281ef0544312407f96f22c52020c19b22bd002e00580f71231002e07b848106020104005814f00fe0c1c0d281ad04ca0b1c18c87611dfa06bc18383190ec23bf406f87511142011c13b8b19020e1bcc76391991cad0a2e348828b0a3d0b1e0d689e90cb60c1c163919684cb2a7418383190ec23bf44cc81af82de2c620d6c48117c62c6418382770a0216cc9018ec7102a03340c28e570ec22dd477e871504ca06ba0d2c14f008201fc1838277001603dc18081a5035a0a4c3a790d70ac23bf42d9849c834b053c020807f01ee0c040d282d88633205491c42d98cb60c1c33b87ff0ffa1d8486b8efd247226940a98aa4834b196c13b913e82db17e4894414f80820c040a782fb01ee002c0d2816d05b20c642ef89b109c62ba218cc2d9135a0c64571816f0c410c6656b81530c01002e00582d785a22572163c7611dfa054c5dc400b85f60104339800b0a02120416383130b6620543b082d704ee4674763851d0e0a1ecc25942d785a224e2163c14f00820bec163830d05a224ba163c2fb029e010407b830105ae0b1c168810e85af2ac416b82d994ca138c4c842d78c7626b2163c2fb01ee1ebc0a789ad05f6053c17f833301ee13c48af8f1d02a60b44499428b83462c62132c153176d06ce1a1877314cd053e15f80f7029e3d24490414f808201fc160814f12b60c348a0881b0eee381c0bd891a829f01fc02083010582053c49541ad9546138c4d1414f8bbe256a095c5fd1349032e59884e3137d0306708884c80830bfc07b8b4f05fe2902005c041057e002a03fc0f705f61eba020c00b097a1a44020851f034613bc17d80f709e2457c240830105fe1a54345821d066601fc0a1813d0182032c5938b191561032e240812b029e2b941838feb21663edc745851d019600ec88586d70d86019455990af077242a424d8c4f06d215fc3fc8391003e0a2a0a7c30d1c0e3fac8598fb71d161dc43b7807101be053c065876121ae1a8434f84250c522cd412582d882573c8c7b28171061a0c1c0a98aea8183457c57f8b5d15820c747f590b31eca3a2c01d80cb063a09dc6da8ec680ff1a442788333097a147c0d1915f00fe04ac87a80c1161504ae09581a5956a138c4d3412b96322d145a890d480ff068c25e807f02560c1c86a8feb1cf61272095c07f097a04ac0b6caeb09c626ca095c3a9061a26c457481531fd501fe03f8acd159603066f487e080ff2d7437b8b5a80d705c4035404180160afc00584bd05f603dc278915f00823fa428082ff06663fac03f855f1c2501fe240821d048601fc7eb8143027a3c8c7c48e330162459c370407f830e03341328f0f03650106020851509de13c4038800b097a1404180807f00ae03040958ee91e6210241178c27081e40dc80b9009203e036c81681cb007a3644797412b8a02002c25e84f109de1454020807f01821204095816d1da2147488586d71df63cbc775416d8a2a002c03f84bd0082140427884ef018204ac0a4805709020c0417d82ff043a01dc204822f184e103c06a802301b602ec11e81a502da2aa402b80711f6e42c483f904b215214741ad81cb007a2fba0d2c07120fa411484f90971f66072c62e851c82db031c0c1833f03663c1438a8fa116ea1472095c2fb05fe04ac09c833300023d9411782d681830bec17f810101be00ec0a4805f0256128446a833302da05bc06380c10e2a1c4c130918700ca1e140b88eff215e103c1df90a882e318240d289cc82db01c4819902503163ba402b8409045e103c06a80bb047a40dc80b9009203e40b41ad84270396032435f40c1830605bc06381ae80ff030400584bd0a2a010403f80df09020bec17f87150e262dd48c3851d1c8e05bc710812b066637bc745822f186639d2060c501001612f428a804100fe391c0c1816f058e06ba03fc48102da1474885807f1bde08bc73a81cb1cb101fe0b680e300b201c46f78409081e3a8472c8ea71d29010600584bd0a02120410e807f02e2060c06086e70e2a010401c8b750a3a05b670481391c4101fe28a84810a0212f403f814b02da14747ca81391c8e0d4c0d641a5863a26a20b6cb7522161c5436b80c11876391a0a7c18b03123eda005c67f123612ec07b830105f61a4410e810f09e213bc8af800b00be12840b68f231eee01c402e81a50a3e0d4c7988409045e103c0c18f7b1ea63cec7ae8f6f084e0d7c11f81cb009603340a7856c834b017417d915f1e46017c17f86950d161a5c10e83730a2a1c3c65e83371efe02f470483630002108c7ae80390316090c04b416d85f6457c180810f05fe24e44a781531fea05b41b98cbd0dd60cdc1b1416d85f60c0449c894f02a620fc8af810f05fe1a4428f8353081208bc06a80bb047a3f5c7fb8fe91fca3f6c0668047039624ac02e8103127e069418c400b85f603dc278915f0602043c48d84bb09020bfc348869700160ccc5b9833719ee0a7c0df823d04ae147c1a984090b7e05b449c866902a605bc4b090172076168c81b416d9e62) (ReplayFast.packedGroup 6 0x1e0c07085970b06196c33b88050f7620fc5a647838b260386070867585921af2248c37107c503864628b53092203846e4865b122e19dc3ff837d0fae1ce45ac867516b91ce62eb86a90b6211840ae44918cb619dc3ff87510e7103861dc865b0cee1ffc2488a7f0cb6245c33b87ff0f8a45cc02587d719be14943fe875904e20764155890b169a0384238911e8923124453f46bd9262196c49f86770ffa435c2d9895c88eb196c33b87ff0ea244a408b80470ffa1d6413882ab0fae149466f891703b22244485827509c60d7435e801708ea1e0c25683829123011c33b87ff0fae149466f891703b2242c070835d166e36b208dc683023522360fb8f2691030c34558486d888605ec8944869918e3c1c78d486789d2200a432ca3d00be2f5a3eacbe10faa2f4a42ec58316a9215e45184d28e732d4c50e88a314fd134e0258cdf0a4a196c138912903b223dc155835d01c21b0435e873908ea134c26a8db9199a186c1258a14909b2b3c56a8add10262b82425ca6315b621267998a02908b176c733483f96aa2d6415e8b468af705ec221415d8af61892014c02902b91aee33986ba80ff19cc03f483b8d062bca1b7c6a906dd114e0688452890f197c24341038d02040a41ac4611acd177e17d85de81cf039c5b342e981920ba219dc03f067520c601e8c928e0b03346ff46fd91b21bf2178c2f10e090af633182bc8a4f0dfc293854690571aa459548298bae077a412cb89095a2eaa408c4e9177120364ec84e31739200e56b84e313591fe64be84e314211f8e4bd84e5140904c6253851f02611f8612f8a068fbf0c343de46758cb619d440286cb0ffe1f5c6a485250f7a17746cd8f25063a1bda3edc849179d0cae2ee832a8d1f1a3c34882328fab17a419547cb8d5a24420dec6ad037a36123dac2fb19811ece1208ee48dd7083c3258e28841f058426f415d85f600c400e820f0dd608140ae80ba8f3738a46604495892a2ada3a6ce7116da272c7e8415182a2189a13ec64b04fe1d320b8c27d02e11e5e8e2897c8ebb1d745de4789952e27ec53c809b15551e1e56c84e513591e1624e815f09bd1dee2568ba08ee7349451840f181e204323b7c37108290ace1408b948267175411d412d856604b4099475f88ca116405d40a3814602023aec4e513c107560ea85be8147028c67347499afa2eea196c32d065e02ea396c4fd0336137a1b0c41506c21062391c1a101751c865e084e513c90e1e1c38414856f387415b47178f962eea384c9d110651b3634286cc8a7311e429c46bb8d762e243848b7f144e2da4544471581de0432384cb8517121c244028b7f051619fc17b80a10bae3b345c146f79636185235dc2c50cff2b3c5c48b470beb299c2fa87fc8827104c4c0428b80fe2e1a08ec461051501fe08e807f0dee273c35d84a70c4213a433f91cc83571d840b98efc80ff01fc08e86f717121c5461b81b3139e06ac5be471580fe2d1c25381b30346473237bcacf17121bdc586411d823a2e1a386c1f7079d047608e8b0d17122b3c4e78a89063a1fec0bb882a823b2e1c3108b890caa2c345678b85139e0c74386811d0ece206c34e878b1a7a17645c081ad170504764e7919d1e4e052c0fb84e516fa0edc3568b83023a07ec513470d959e0c745a38ce902e61c348ce47138a6e00aa386c76310021c2633b8a670cb62b4a1a4c25f1b6101fe03f8abf00fe0d2457e407f80fe0c1c5bc8ad286eb26ac2718ad082e30dd414e4009801205c2266c009099912ce00484b2893b002424e44bb801212ea16cc00905b10e660048398854300241504539801214e20c7c009031d0036004800c8e0b00243cb4703801237ca37ec0090df9083e004820e8dff002470c432980120ca237dc0091bed1bce0048d808de300246fa445f8012117a376c00917e11bae0048bfe832700240c946e9801236a2373c00919791b560048c1a8177002405d4035801200d2366c2f90ca607ca361cf33132d1aee2728b7c8d433ccc54444e78d7618520accb7d09ca273a071c2770c360c1c3668e5b0686038c0b981590dd2139a2bdc5d90af519fe0de843c8cdf11842e7851f124a034c8e9808100424402334c3e50b6118ee2eb885c8c432dec27189ce8c130024680816307fe171417583990b7e306c23285fd810e10622efc20d1622020a25fc49f2239111e22382eb1a01111e2e483ff005616fc29b862e885b1fa465c439f84c21e621a2c5d30839026605f8c570daa02648b041339bfa04ca15ec52b0fa9044e1ac8e78801320ec166800882071724223405f8bb632e202ad1890da239fa011c423073d002641d82bf0011006632b85db097d002600488c10592008c00c811305a20b24081859b111a22b402f81490986215c02a81ab11ad040e0d1859b111a215c16482d100ab23b432d888104e222b44738055022e33a433b913f060e0c4418787ff100a2024081810511361f5c3dd8777068a0af413180a10b2e163447188db11be46f42ed852b03b210b215ec83110d9046e35485d10235065e2918cac81eb328c07a8d5f032e0af22b6c5bb0b82095478444cd80f21e1a25dc66f1bf112ce341864d093b11fc23e8034826f175c09b449b80e601d48454453884a184c2294195832a147a24ccc250aa9125e33b87ff0fae12fc10f85a888d3195c63f43a9837603621b7c4690c49)) (q (ReplayFast.packedGroup 6 0x15d421d8249082e19320dfc33305161e6c07485370bda049c73782130ae2079400f836d0cdd049e1ff834681e3164416482cb058a0a6432981270cfe0ccc145879b01d211d4337856f0aea03c4026864d006211ec0df8bf3082f11dc4ed41bf85161e6c1998475037e105c274843c88f711ec4ed467f80a611ec1a34127853605c414c865313de049c4ad453989d2276a093c053014214dc33f868508ea17240938539009a284a29cc05308ea39841a34127883a049c20a804d0a7224522c8c2cb0b22167a357c65305361af22c8c2cb058a0b2435786530aae164417c87488b23240c26783330f36418c847904b1d1607c612081c903e246243688f2e837f0ccc3cd8590832b06540df851e8cdf20843ed866e907310c420284489043429474183c52151207e2a9881d887e1122408c05313b5201e21e86b08fcb13a448a47db87960ef474247d58b16004233ac0b910e1079e33a881d104107860f0800503cd17b610c85ec8c1b0294053860c8ceb2f843f28bdc89e313c427486748f6b2f7c2ee8be28f372d443cccde9061a0c4c558479380a609946078b6b10662bba109c5c91886084c2dd477d88ba172420e477b8d5e1af23a4c74900211dbe02980108e931af4029410d821a1ce6077879a82ab1a940aa4417882e445c19846bd8d022bca358d0b31d160f0c85745918b223a2a16cc1a105b119d60b38cc08cdf3a2c1df90ae8bdf36e455085a68bdb0ff462145c3982619da2c8d0b3079242a2245c56f09150cc62c88331077e0f248564591a14e3a0c1e190a48a73201c29c80348afb47940f8824121450cc674283bb1d110c8e19883228427095410945779cd241c41e1907689df03241368a4d07d5134e6e68bda806300c4010810c892f00ec01c800086630cc424b44bd8bba1112255c1c91e420eb224bc81f173111d6028843700620432191c323172d0f460ca891281c71174071430f94ae2662150c7c50fae470466a8db8849719540ddc5dd092d06ce14085b70de105766bc82a10e05032e2dc85c30be1014e0298adf00a6032c433805302ba06cc2cb8583109906ce029815d0b2215f456a8ae515ba2b3c29585e90ac9057635e82c902ba014c56d415d80a6032c43380531096014c0ae865915a9057602980cb158219dc48b87ff100a1ff41be87d721ae175c572873915c23b3469e82fb1101038e1f185d70b1a1dba065c0530f0d02c618e878a80a719d40298b5713c62a5c138865b227e196c33b88090eee05ec8dc8bdc80a71af4029830f019602c4164865b0cee20243bb87fd21ae1ffc3a880e319a6092c51e886d1539038e240815d13c902c635e82c900a60c3c06580b101c6196c33b87fd21ae1204125815d19a6138c408415d8cb619dc40487770ffa1d6486b87ff0ea223a45f08a99062636c40d988331a2617bc13a85ed0991038e2eb800b02ba194433986af15e902c635e82c90bae014c00580cb0cb60c3c33b8805090202c40dd80e315262a647668a9c81c7196c33b88090eee1ffc3a8912901c605ec23a91b9179d0c460bd91b88197164c06541bb8cb619dc40487770ffa1d6486b87ff0ea221644cc89e922520c4c6d881b3106622d468940cb861e014c35e80cb06220b2405840cb8b9e196c187867710121ddc3fe90d700a61af40dd83d1097a4734354846109d2068c3848343060e032a1e8c1bb00a60c3c00585cf02b906ee35e80530b9e0f4425e882b239a1aa423084e90c6e13c427781bb0c4a16943da802902cd0f4635e82c9061e02c6303871708ea02c2188c4bd0d5213a4337430f861e196c33b87fd21ae2d6465a8b5c861f173c46286a908c218942ec8ddb16b908de03d8077046d092e4f28cd313d1014e35e82c900a5057632d86770ffe1d8473289bc81c3337c6dc8ccd049632aa029c15d00a6196c07086770ffa435c18783110b2e0af4669882486572c342568b168623174c35484610b221c24412430f8ce6165c25442bd974e12b45c2415d80a603840ae85970b06196c33b88050f761f541958bd717120af45d542c789ca2e7a0aec59300a703840ae80530cb619dc16387fd21ae2a342568a8908ba0c3c54c8cd315390c3e16386a90b9e1c2454e42c7951a12ac548405388ea1d241c1865b0cee1ffc3a89129020220243bb87fd21ae1d844ef845d061e2f2c18884e302f605dc2eb8baf19d2186c1638305163a0bc4045838d00a50c3e22e86a9061d0e0e3bd8b7e82bb03841c180e31526196c33b87ff11860df40ae8a9906562a720aec7d70d5211842e7815d0b610c464ef857b14650c3e2e78709179d038e32d850101c619dc3ff87512252277c0bd87da81c7196c33b87ff0ea244a408b80470ffa1d6413882ab10121ddc3eb87610a4a230c66f831119e2076447b827509c605ec269847101c6474435c830f0e6a1e6450a8d151aa233321c1c60701c21c5c058c1170cb619dc3ff87512252011c3fe875904e20aac4048777100a1e4c3eb87610a4a230c66f831119e2076447b84e504ea138c0bd84d308e228c407191d11072046435886b90bae26f418786d10efa1cd43cc82fb1cce02c41c18a150aee0f442da8ccc8623196c6a488c3009619dc3ff87d719be14943fe87590ec21d44138912903b223dc155885708e211cc59e41198622046415447839326138c53a416f860e186c0b78ce881c3) (q (ReplayFast.packedGroup 6 0x1c444be4445933e264c38889a0887725ec5b489908867172412c44178b92263412cc46109ae0962203c7ff10121d443b0877701950e4e0fb83928803002c18143938bb23cda1a2c5370e050ce6416830d0e190cc653f8f3314390be60fb8dea825b2bfc0508a1c81cf3ccc07240a9803a02a202cc05901cd0496092812c820f14cc08340a981521e12176c609088d0b661df8da6859729242ec8e668593139c6dc42c59e662a7215bc281056e0bba15ccb4d10121ddc3ff87610ea22eac54689d901962c5a07ac0f51e710a7651f8a53072628aa14dc1f708d10a6653d8a770bd629b214bc3ff103a08d2145c559187509fe1ff823508921834219808084fb0f7c263427b8d523ca213cc27915ce198c57742798cca199c5f2426b872238ea0f2ce2d173507860908a4a83ab2ea45ea839d170d07462908cf4837f063c2de41ab8b360e42060c0c11651067601a8401073106661ff88cc82e30df4220911c8267178c65c4127861a1e7208ac615021b110415040e59306138c51740c18c8e38e2059c4910829018630d8031219d003e15c82c500c2003c3cd406185920b2c4ad80610166003c16485890f3a24dc49e892112da22943ff81ab19d102ce05982c504d502ce1628b5d058a2b04162800f00a62bfc0598efd02963c9c0fb83b7148902ce32a917a814707dc3308f270ece206c34f403183ee052c1db400f8146003c17c80610ba208ec026827b13de0b2416280310e2a0a2a051c10d05920b1405180c104f60be413c81710165030605182f900c2194c30e81d08147018436682cb058a0b24030810d0b361dbc17c86530472171417c8653018224642e283ff1076188c05140c1801e0be413d819d0062133c06085bb1c520394660410d8b12018616582c50332014c03082c912e5018616282cb0332014c5f1828d00c2150c162810d06660b2c0cc8053157a07940578265209a0b2408a821d03c21c748c485d5037e09f43c588150ec21f5c84886b320ca096c0fb8c09106e433c59f411580a62af408a812702661e2c40d87770682097c0ea412780a62dc456581270bba198438c413380a62bbc3c98a51062634ca086c2c905960b140cc805312ee003c13d82f9058a066416482cb03ca0434028813284fb014c4b5413380a61c541779111060a07dc14b878b102a1f5c604896e821b06641628053059609fc13e8061001e0b2417c817103320b1416581e504f60a64099804d02190a660298265133a1c5402682970cba11142208344852f014c5ea427f858a0664029826b85962d6a0f2c58300c1066616582c9033225cc0cc82c903ca25d20ccc2cb03320b244ad41d594a2178c135419983ca09fc16280610b06304c33b88090eee075429985c701ae0b240cc83010266102c40f41998f36066213fc2c5059225240f2c2c503ca075616581d517be07541648975058a0b2403080d70a6609ec21a800f00a209ec17c829704fe0cd214bc00f00a209ec17c86f50bb2154c37f836b01de0a2e16c82ee83ab018406b800f058a14cc13d84350142160c16582c903aa2f8c16282cb059201842c180d70142003c299827b086a07541458297053232e43f390d7106609ac5774299858a0b2c030858301ae0284007853304f610d416481d514750a5e2f18bd485170b1416582c900c2160c06b80a1001e14cc13d843503aa2d6a13fc3050e2a0bba0eac0510dea304c33b88090eee07545ae827f04f60be407782ef060a06620eac05104f60be437a828b1826075433b88090eee014413d82f90bb2178c2a986ff01de0bbc182834104be28d20eac05104f60be437a81d505170cd418282ef01de09fe1c4803483ab178c5aa4061858a0b2c164806103a909f61898ae284d724d42f588190d9632e449341d580a6256a0dfc05316b506661a0825f125101860df8199058a0b2c164806103aa2f545f18abd0b960c045ef878b102a1d845ad8b251cca24d20eac0610b960c040df8199058a0b2460981d50cee1ffc3b08b5d127a399457241d5837e0b140ea826b0bc61e6c19a426b858a06640df84950f39075616281d50f3a0c341898aba83ab2b247698b0680c30b2c0df819900c20b14164826b13b600442e483ff08ba0204052860d03a909ae1a381e512ce1e6c5728b5d17ae33a4031896506fa34120f2c79b0f39067670d8cc1033a0bba0dfc06105920b2c162800f04f60be4329877b021a0144026877c83331634030412780a62dc45658a2301362c2208ac05314b62d1460b8b7715f637ec45340f185da0ce417681992221018616580610b3d03a621f84fe816702e433a890080c30b1416582c90b22018405980e90a72132a074c4cb001e1e6c329805301d20a5c28786bc81d3014c29b800f066603a43358653091102ce0308591058a0b2c164829b0532194c23a84cb01660ccc145879b01d2122c198851904d61abc0298407022a276a059c4cb05360a6439c84f080c3164416282cb059203c40078557037e192c13f829700c2014c145879b0666105c33788110fca2332030c6490c7e192c145879b0666194c2e491a3024e08ec04586fb00c202cc2b9866e80c318fc207806104fa201a093c5c906661e6c07481270ad906fe007833305161e6c2ab8653053a0c040df805303ca105e4ed85b70722013c274843d20c6423c82584ab1dfd0796074866f0ade) (ReplayFast.packedGroup 6 0x24c33b8f3310121ddc02987ed0142040c0bd91b91439040e799865b0cee1ff486b82c512fd03e632d80f915562224543810313fa020c09541038cee201436587ff0f8a172465c829d21a217641ff8441046a074420a40f98cb619dc3fe90d70b6629fa030c09300b2298c79980530142280a02cc07f0126014c08c821d0206054432d87ed0cee1ffc40487610eee018402c816f06222c9a02cc65b0cee1ffc3fe87590fda045c0ec81dd15fe2d743b084db04e2196c2d0831d082e3c9c8ce8c6705521484100814d1216016439a40618126196c33b87fd0eb2435c3ff87610fda09c410e80530b9216840358c6702a605cc03090cf0c3639943e9800b0a4623cc26a80f882e716cc4df41538cb619dc3fe90d7139a26d412c88ca82a3040c0a88a6715c905460a881531562101c5724153812601ac3ce89b282a3024c560410382320874049807f00a6168438386770ffe1ff4404876121ae1d643bb815302a2040c3c190cf0c360c1c73582771cb60d0c1a0805b039a091c066843902e626944d085e71065040e1ff806114f229ec6ec8103053105460298a8714da189c0a8841702960eba0a9c0930e0e19dc3fe90d714be29ac91c8a5c8233024c03f8053037619dc3ff87fd10121d443b090d70eee04647998c6302a61fb415c834302f60b162d9898e857328945058a1f04b314dc20b4153941225ec50080cb13fd046603f8093037619dc40487770ffe1d84029811904b2054415c81530c360c1c1d142b9812601ac4d086c912f109663b08a7f00c2054e53c89f5069229ea08cca5f14d629a452e87e113e503e64dd89eb219e186c73581190402037c07c40e782a61fea03fc07f1232024c03f805307fe15e460986770ffa435c3ff876101ce096415c805316ba1e1c0308b2685730ae42d987868573024c46240f1873a12b4243407f8126014c15c8c130126014c07382b90d5203c42cd807e82a3054454342b988c21aa42e485fb0c4903c617d820d165638ac31b80f080ff0b7c04980530b921aa423080e702be19dc16287fd0f56435c03f82cb057212b423786250bb2495c89d8bd6859719dc40487770ffa435c3ff87610ea2024c02985c9169e0b2c384867885bf024c02986a908c2039c340800b03e618dc2ad82df041a03c216fc6a90126014c2e4846101ce1a0400581f30c4a176433b87ff0ec21d4430885a106661e6c19a8d931ad6379c5808dec85972bac55a80cb135d0b163fe90d7153a29fc3848a6282bf463c23086a90b920ffc0cd911d0832013c044822f0c4a0edc1cc815f031d039e07381a7858a28f2073c0e70596024c4628787034e17844c342cb96d2181a0ddc6550cb606ec383429d9e6604aa073c59b0b12024c02980e708c217242a184e907fe447420c808106fa127c02791d306de14f48e685d90892129c33d87ff0ffa1f1414e922915390a862ec82a08127024c166895c84b32be4041419b8bae0ffc41d86350c66137c11a819b0bfe063c3af8cfa83773ccc5044093801e024c0dd82ff14ce20142eb8ecd04b20bb413f42598596024c0dd82ff14ce20142eb8ecd0ffe1d843a8825916462a64570919d02ee17c212cca67012606ec402825914ce1ff486b87870caa1a7c18e89bc8597299c04981bb05fe20142eb8ecd05be0bb4165872085db1a1417f85d723261cdc2c28e67040a02242ec8a4908b22fb419486371d92133417742df83760bfc53388050bae024c76687ff0ec226b44f2873703ee3c9c4dc42cb812606ec17f8a67100a175c766825904ff0b344ac425985fe175c23082ca8127024c0fcc2cd12ad06ee007833d03f2024c0dd825905aa0b7c1768a670ffe1f148b98525100a1b2c3eb827f14710bb616f8093146d0b7e04981f914ce1ffc3e28b69152e14948b9824b1531096653387fd21ae1ffc3b087510caa096451b82df14060c748ce8d3d02ee3be216fca670ffe1f148b98525100a1b2c3eb8a1713ea177466c8f2503b2358c30a425994ce1ffc3b087c516d22a5c292917304961e2453441bb867a024c0fc825905aa003c53388050d961ffc3eb87c50376262c4c6852522e609fe2ee8cd90dee3c920ddca670ffe1f1432a8b69152e268429281bb22e509660078a670ffa435c32a843b088a0c7413f898b1a7a26320fcc00f04b207e40d3c4e5034e181a0fcc25903f2181a13fca670ffe1d845b48a970136264212cc5cf04b1040e2ec8e6e81070ffc04185df0c8e0bb2049c00f0206172453387ff0ec209fc049899b1e661dcc17f80a1046622343d6409384fe040c53387ff0ec21d4421982ff1336024c0fb820d0f5a17c416f817713ba13844d74475a1ae208a219c7e316d2266a13fc3ff04fe135c737427f84fe040c53387fd21ae1c84411875c84ff003c2c486ab020609fc17f8919107618cc224427f8206181c799827f09ca28c213fc6ab0206172453387fd0ffe1d844c3898912f625e429188f309c211b44c28d010892052c319919d0f2d040e34085c90206470c3198449059a0d1a081c43304fe14dc08180e70893135c11a444592fa2da44c9441794ce1ffc3b091911e4e17640fb8d9e84ff299c3ff81030ec21d4413f8417088a11248948f3302ee4674507444995322a543888a70888b2124531427f820617241a6863304fe039e073830e882f040c21d8543088a045c79989ed082e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ee02f826b0d2202ec0068716817702e4020875d00be09ac005809f0cc60bec4de8273053e148c2cd8159073a0e041bf8599002219dc47c85650ad61ffc0ec824f00b607bc3b0890b0e4e136c77140b980821d7402f826b0016027c33182fb137a09cc348800d0e2e148c90a81dd03b202e41dc859d002219dc03187ff0ec2242c26d847108e6447c02d805d0ad502e60ac80410eba017c135800b013e0e743488721001a1c5c22d83b0813f0b1c4ec40199232195c00c861900c605c45c5405f80be0b04008405f813e01043ae86570cee3ccc40287170d96017c053c5930e41017e48c805f19720a745c5409f85762312020c0a7118a0bfc02083b1013e09ac5b487d4814f029c13582fb137a1a5c005833d0b1600442c4858d0e4212a405b8b8b0fbe0ec205bc91907fe32cc2ec83b109e60cd2053c00f0b16181c0088f33013f160c38b404185fa181a006c0450baa194488680a7013e01042ca858317aa003429985210b2e164c02285d50ca2099434c800b17c6371405b869d102e1f340ea8566816f0afc55e40a78baa194443a409f8b2a256c020c00d0a6601142ea8651008244340298ddb01330afc4ae40418b060034299859303cd00362ca85970b26160c02285d50ca2398c07f838923661a6400582ff05f60ecc04c8107045e102c207800d00a61bc4705803501b6010404f82bf0589027e05783510cee1ff486b809f104a37243fa832a813f126c86690a320b2432486580d106be3aa483c83c31909010634c82ff00a6002c05c400d81fe02642078089081619442ea80450d3208bc2cb8107014e160c00583b30b2a164c2a18041001a144413e400d8346003417f800b16b60bec5d484d317aa198c5ef8b250bb618145f1400d97aa002c8d9821d170e2ea41ce909d2186414c8639089047e034421081cb1d3615dc02b803d101e078c2d1871d21921cc48c482d9001a28544e4831b0d61010607f85950132103c007804100220cdc28f40418ca2175402280ff0d3216542c18099081e102c117859705f6002c8d98e630082276c26f91ef09390106651804104fa05244ad40418a3e0104276832109962efc32682bf0ce1026605380ff0b06165c32885d5008a1a6400583b305fe0e242ca8593001e02dc04c82d3013e0cdc0a3812505da014c05d850d0a0a1062092c00f0132165432885d5008a03fc34c82ff05a6029c05b809f028e0cdc253823103ee160c2cb800b07660bec02080bb0cf61ffc3b0879b0f3a379a05dc00b13ce0754111409f801e19442ea804501fe1a6417f82d3026e160c11882fb23660e242c98125036e064c05d820704aa014c4f38053028605942828abd04ca027a0b2c5150831049632885d5008a03fc34c82fb05fe164c2c1800f043a04941768053015e0ccc55e82651e020a2c74641258016194433884ff033e06940a440998b2e19442ea80450d32002c2ca809901730afc26540998ca217540228699001616542cb859301320afc21e4099853e08c40fb80ff0b0646cc1c48e630b2a08743288543057e06541a781af006a036c09280991df63bac6f78ef3048236f204cc0b902ca07a47d980991d0106560ca8eeb03923bca0cac0b9039205961458e5881730a2c73440b78b2602dc2ca82bf046207dc2c180b9069d02de2ca86510baa011434c8593016e02e61768918816f0bfc3b740a78ca2175402280ff0d320bec17f800b0b2a165c2c98583001e02e405380b7032a08c40fb82cb043600bc0b284990732014c4f3838f038612a413e8352871f02dc05c91b3071d0e6615f834e871f1bcc2758924869f25644ad895508d2255a165c3f90dc6154a0cac0b7014e03fc2c185970ca21754022869900160ecc17f85950b26041c207834f07320afc387819512b625644aa894b071e136440982ca87330bfc029801100a613ac4ed434f81fe19442ea80450d32041c00582ff0b2a09f427585970b2a132c15f8810813f3d9c7f681751e0101162ea86430d0218e432086450d16160c2c980af069e011404f840b047506760b1819c869f19442aa86890c99065e4a9805912b501a62188722802b195c0cb88a4800b10ac2b18069004e0054002834f07410e3e1c783991c8a0f04723439987860f1481c438fa06239041e69032871b07ec3db85f0870f042421640cb8eee1d5c3b380ca86df1bb417a4349892e0faa1a2c241106d07460e8882285f318b417c83ce8543118435485cf05421892188c6ad0f1d097630a825d0b4d0bb62c182978a66174c14b42df87760fc216cc07323610b2e48e895e850b0074142836c858b25644ae85e312a90ae61b883b50766105214ec5d9053314cc11a428387120e3c378427781120362135c403146106be14181ae84bb11041f2872884b3245412e841a848f197c3cf41d1a3c648c20dfc4df09ed00a619680288377172414b419b87fe44747308213003e284a0b9c281086905be2e281be82a71a041a2413788c6054a08ac08b071a04da016c5dd0229006e00d802d04d5054e04483a882a338e427580ba829b0ff41c3412b87fe172425f4119903a16ea086c5dd1a7a12f40868814820702ec22f8c1e81f3172427d8d2108a9024e16c8db680ff1aac17f819a80b3003c02c406187f216fa02cc07f0126014c02c806101f23ccc08180a11479040e049805300fe016403080f90cb6) (ReplayFast.packedGroup 6 0x2e245c385830b26299c3fe90d70c421b941918dda826f033c43441358a46178c40a881710321f143e686cb24621b3c1dd8614824b19942f183131725040e08181db04be08b4092817f052904963a8877102fa110a081c1db0e7a1cfc3a987750af60a52024c1db0a4a09cc0fd91f90fde15343aa874f00921cfc3e485610456089c2d485ad17ea030c0ba82510852062c8f840e988ea1f0a060c6a5002102d615d8058810f0bec159408186520cb4029404181d22ae431240279b922094186832a804319743318be8800b041c2c98005004e008201bc13b1681009e2e783ff01820edc10185bf033a05842ff818f0ebe17f2010c5890042040c2e7811f1c6a0202010c0050b9e01f41fd84dd006e008400f82870a76009c1b740378b9e18fc17a8589004f02e40924021800a137401385890041009e34a8637222100861bc86830b9e0ddc1f28c990c9a0a0401084e900210086029859904f22f542cd85cf0022118431285d917b614ac2f787d90f921f3440c85670d360792002c0050b120fdc1ff85cf03620492002c5cf000a047c20c40058206173c00286830d320b9c17082e500420234040801f08c2116430f84df0c8e1a0c11a8e77016a1c02010c5cf000a1a0c34c82e709be18f417284650b360d82002c07b0b9e134431a820f000a106420d846108ca1d7c004823d1c3e1204308858909f2008468b8d831aee34dc6b981c90082009a010c0211a8e31a46a18d110b6a356433e4021804200dc2ae8c76806f072401b87270e8a009c8f68c82806f2d7c36f85b50cfa31ea010cd311a4e348c2158cc4800b18d426f82eb041e040c043846108b21194509840f0012008401b8e1f000a070c16681c0800b120428b80051a1a33f46778cff0f1a33ca002c6110a2e04d46b78d83187234dc6b983bf000904d609a8d8b188a36ec6d78d43030e01d421482e8826b033409b8135185a0cec6934137988236ac6d08d871a7e10ac03a818705d104d606681351b8e0cec62a413580ba1e342158d471a7601d405b40878c6a194c26f8163184e040c175807b0b9e18442688081082a029405e80d3010e189404881350b42084401a8357026e052c0ac8057018e324464e8c95193e326c1e1824300ea10840c386ee82b3313461c8c3d1892311403a842100ba02da0a5c6d10db21de43a583f31aee17dc6c74137991230a46818d0719fe00ec157839f07e504d610a80330355040e2e782fb02061bac083918b047608cc044820500121d7c31241258c4a047e2308010820f1aa4008410385f6173c34184dd07ee040c083869882070bec31b8e2923d2444437480890205041e08383fb00fa173c085c2fb04761a3c04582090069041e1fd83f709ba0bec2e7802f003a0a2437e8e292222077c374410385f6173c11d40ef8b9a194464c404d809a03bc08540ff88fe369205dc30d066902e621f860e816f17dc382874281531cb427a40a7891e131a051c5891a59027e22e8010813714340084063844a0a2a02fc2bb026900c61ff85c9063a00c42ec80a30b7d010648785b4803309cc186865d0bd214ac88182a3102a1d8448585b908da047a008c01100821c82008c0110bb20ec448c85e30bba1d740d68b8a8023006404d871700b2004402f82cf1189017e04d8717014e2e2c29283b100321e1c4198815102e017c3b0826b01520c0417d800b0c0e26f404f82710fa2388c0a5806281530ec400c87871066017c135866101361c5c0538b8b06261e7c0fb8732814f006404d871700b200441d8891915f21e1c34185c9006226f4041826b0fe62314419805f902a1d4404d871700321e1c451805e8063198418e869d102a1d8479380312339026e00c87870762198448c86830ca2174c05480b7002218ec353826b238a26f418e80a70d3a20543b08f27233a026c0fb814b076e2e2a053c9190762176414c8b8b0bba029a05bc0a90ba619441d880190f0e246405c831d137a326439080b70bb2177414c8b8a816f0ec405b9256817300643c383b1226a02de3c883b081530ec400c87871232231418985950022014c14c85d9066901fe12f891e80c700643c38667123211b4315847108e6340426f8b8b07ca169c3ec87dd0ea61d6c3bb876700321e1c138891909a20bfc17d88c5137a0c1c450861b2252136c155834303ba07646528216808301fc00c80590b32004200cc3b112321a0c020801918560044031826b001e181c5b4807f8b261c5a031c9190d06010400c8c2b0022216c1d88a6700c61ff4041807f21ae26f491c88c480c72e2c48c80190d060104615801114ce1ff486b8edb0eba162400cc2bb0582004439080411232231400c825f017209ac38b85d7057e08dc399823b105207dc04580b70eba167c031846906fa2e2c1ff81af0106081c24e81030152066205bc2c100221634481867b0ffe1f143eb80b717164704666837d07ca43c439440b78bae246404180b68033231416080110e42010448c8683001e0afc30380bb0e2e0064799875d04d619b42c685d7047646cc0ac8903099e022c2288e811afe06cc1b68f2c81770b040088721053e165c0ac8903099e1144171905f208a3a04225824d18ad02e616080110e42010448c825f04d60bb42c1873317160a6c3ae40418082017e00786068083017c13580410eba1a4405c80bb001a166438b80630021)) (q (ReplayFast.packedGroup 6 0x2d740338b59104e2d6c052859d168d03fe32e85e30a461ee43dd8d45068a15a2052c067026a2d62046cac1011a2d5407a8b5b0c9e03fc5a980110d4a029457a8a1d001e23fc53f40a581fe2d4c0468b55014a2d1c0338b5916ba1e640ce40ff81ea16545ad40f580a601645a9853300ce02340dd8a44811b162c5ad8583011902962cb859d16b6023602c8b5280cf00442c48b550b262d4c291808d0b322d6c0078a7f00ce0e54138827315822bfc113868505f61ffc3e2854b22e60df45ab81f3106a0834319808910ee05ba033c59916b6164c5a980590b262d4c0078a7f03b20774046859b168e16245aa859916b6195c2e8821d0a4622ac14f82270ffe20143a887bb054220bc5ab85d9138604b45ae8335002a159c13a831f072e019a046c593011a16645ad408d801e0cc45a9402f81ca0c3c08485831285000e2c685830d0619b401785c900061c4c1ff808d02fe0cbc170863509fa439c1b0408d857e3ce411780ff1a0100be07a86730b06001411587ff0d0619b42ab88090eee0a7c013823d057e3ce411784cb056e24b434a8923002200bc39584eb1b4a0924142808d160608da046d06b20e2252c1df8e68805f043c26880110a023694017801d042a02941b9808d06a61b1211ec58304561ffc4048777060a0afc4918237804e08dc5f5823d021229fa11ecb650f7a2d8211bca991e662f2a117c2bf1c3a3ce207ac66d0a820c9c07a422d976617745da422b94ce026208dc187084a033c19286f90235089e33b86570cb2299c113858917cd089e533801109d219e2111ca0d001e2c4c5bf8b1516d229ba033c1b300cd02de3198651074901b603680b6843701b488f421780da21aa107c06d0a15081e0368704840701b490341ef80da1afa0f4c06d1d450796036924883bf01b426441c180da15420dec06d0d8d005e0368016836701b435a41b180da1efa0b4c06d23cd046e036887281df01b436040e380da1ae2063c06d22ad01d603687f680e7076c47d407188d6031a037c6610e3501260368048808b0bfc022831080db01b403787ff01dd01be03780e300ea0a3405081b080df01c439d806f00e6046c46e407190de01bc038873b00e608a42c988e8823721bc11580e280eb01d403688e50236337a03ac8e500da01d408dc7d9100203be53388f480eb01d44708169023603ba0b4c8e90b26237203ac07500e614ac2d64071837a01b402c807100da170c0368a6701df160c4844071915e01c4077816883631d8444e84db110505a603680b511b903be0b480ef11d105a60b4800f0ffe1d8426d8593153105a62c988a880e322bc0de806d00b21ffc3eb807500e601c42d589090fae01cc60481b080e32394038816901c601b402c87ff0ec2136c0e081b300da016446e861105d9070e2c181ba836723f444f82f7036507062718858837b0aec45741b3862200420d8c58311c1046e036807500e61c94533406d823606c4036886e836323bc07181b1107a01bc03982290e821fc4161858b0b2a238465c85e3112a06f448441b1836206cc0dec06f00e61da20d8c1b10b32224a0d8c5990586211a0d5c2c3125501b6036885909c6234a08dc1ab115d01b603688f481c7003c441406d835622bc071806d0106227408d807100e60b743b3881b1bc223842c588ee82ab057c008411b91d2166447740e391ca06f40718155035606c40e081c309ca046a0e1c07100e622a416e88ba823701c403981c305ba22cc08d887c838721e408d8010838306c40de80e311de136c2cc88a8836301d403987650f92337c2d788e111ba15fc477415591de218443181b10eca1f2466f858f10bd038e0de807500e60554272886101c606c20aac1bd02aa23920d8c1ab00e201cc42882dd10a5055603a80730b561f743b381c111de06c40d588971166136c0aa887c838301d403985ab0f9220643ee876711de01c416e8cd311160b0c49c41bd83620bec47785d7032906ce2cc8595120906c68f584c083570b3c47740e3a30a16aa056c00f14fd02ae2e78c9680fb01ec03e80ab015a2b0a013c011004e06ac4068659095a0d1c3108a85122e0df4007830f1e66038c07241ab804e203401384ad0c42165c4a140278ce606ac26981ab002206c4292882514ce1e043ff88050d96009c15e802d0496175c6ea40278ce610f42538461000a1f2c013879c836306ac41283830b262eb415e41ab8356196400881b112ba2f740de8b5d0cee1ffc40286cb03662f3c48b837d0b1a2f7429287d705422f745f081e704ba21920d9c7d70b260e2c2c08be107ca46f45eb41b1836206cc5c781c1178e2eb42c38bca8383164c2c08bad17a506ce5e485930b022f644138bd0836306ac00884a714ce11743fe90d70362255c3e58b570b1a2f444138bd9000a48e459041b194ce1ff486b88050d961ffc3eb87c5002219641dc84d1122e45cc486804b054206c42ee82c8836316345e941ab8022165c5d08bab0caa299c3ff87d7174a245c5d6837d174e16c42c383e5111e2e8a0d2c1090ee21fa46ba4135826a208a0cec1350f1506564208010832716645c2418b863a31ca0b9c53f02e505be594816e82ff001422340218cae00820bec6850fe505d60c48f0a8007180c0014137919204da0b8c1c90af9038e26180e282cb0c3417c415982962dfa02ac03d00aa0d120a5c5950277) (q (ReplayFast.packedGroup 6 0x34aa003c40b1e063122000c01108ba00dc328864f004a026c2cf8557000230e46288c2d00a231041de8c450ae63154618841109561c9c60c8b5f00ee03542048c49000e30d4129806880a330b461c840f02250006328864f0136167c2ab802500fa10bc0008d2f0796347c04780eb0902014403740018ca2193c04d859f0aae01f42b9842f006e025c05e808f01d6303424080510026000464840bd804a00dc04d86510c9e167c2ab807d0ae6025c1e5810903e234fa04bc42f00ae35fc6e98d4f019209140b884ab0e4e290c6408b5f01aa10246068dc31b4e001c2148d6502d20604374407d804a03fc09d80c2806f025c1f0893b012e00dc1f08c2d187a30e403e85571852061c61884ab042e306420f80d50a6100de04b83e1006d01c6327851b21f900de01b809700fa155c038850d0c9e133c263848101fa43c401e80bd01aa0fac36886d32332462436f81571ad61b846584157882219f4634413f9ae6362c67f880b18ed01c604b864f00e2143426740718282025a01bc0970ca6345c68d83e1048600940ab8d23077e347c202840f1a4e31942138159195200dc6458071027e12340c38cee80e3193c267851b00e233ba0accd1704860634246415787c2345c0648d1102960a94654414b8c9e05045e2409780fa163404b40db8286043a04bc0db00fa155c01280ff012e3144061cd7f1b6e0efc6d3840f190212ac6a74097804a04ec61c8c3d188a090c02e83bd188210142078c491832109c02180c3044a025c0c3893b185104ee01283cb078a36746b9840f00c631da07fcc2d1a460f1469740db8ca210bc1ec802501b630b469783cb1a3e023c1b48437090201ba06dc07d07b215cc06d80fe821330e41e58d6e81b7009403e855701b630e46c18d37079647946b79189081e1b4461d8c6e81b701f401285570ca21a4c06d825909020eac0098001086e04241e58113986212ac60c4001991a12ac00041099a7e12ac63a40db804a1024606804b01b634fc1e58c3081b7155c329805b03920eb4393918916be1dfc3688f2f18823154624835b085206cc1f780db021212b41c2801300b2307415f8cea8213193c3da40ff80fa0f642b9855718a235fc6cb8dd31a9e015c064824323ca12ac3938a4322da32045af8409181a370c6d3835b08520fb40b4820f09a2060466384a1157102fe6208c45185a044c618409f819202fc637407d8ca2193c04f859e809701f4620804b185903f60a28141183a32446468c9507ce321a075c65107a6099a074c2411bc639fa071c48f0a1a131a060c18503dd01f601f803d1a3d01be0098c8a808f30c4622856318a900961118b8117120094023807d001e0b04530402580de011c012800f13ee03a4537406f82962dfc0ef8523063a19745c285e301623b2c042806f102a016c0f583f503a20d74075804b0435011e03e8599018203fc18e8271004a19745c285e3016201bc40a88170ea21d843eb875b114217c45fa82ab054e0aa4023817701be072c0f681890c4213440ba80fd0e1614ac8de80e306ca0fd207fc0c104e20094084807d027628340be80ff14362e1418985eb03ae20543a8829302f6260209dcb0d01d3042403e82fb0d0a0652060c13b004a289c060810900fa193c00881ab155e26ac1ba823f0d06470c55f40c1804a042403e864f02fa03fc5c280e91436030443a40ff80fa193c3518b2b000a104a074c1590326033407f80e91a8903fe07f8315062e016c2f182ad148605a4131861708ea1f9a07fc45b0846446a066c5230bc6440c0eb81570946205c40c80cd01fe141c3e6872f0d9e1e9c1ee41938a46178c32e85690f7604de40c8822804b077c5c285e303260694084807d004a05f409b8abf03570b0403e4025832604dc03e8159004a09cc1608aae834b0e1c0ac4193801e2a2209bc13702962dfc007807d11fe0b3c53e413780fa04940c9410980fa04245c286890d2e30aa084c00f026e04240d5807c826f042409b810914c208dc0848a7d151622dc12f85d713ed04de2e48a968213089c03e81930bae06d451582371696097c0d28109070e1dc43f48443068243441288425026d06d62eb82370d2e08f450d81db0b92173c5a48b850bba33b48b9826f0c5209cc3e381b515f908f6344807d0d2e08f46158b84847b175c11e8a26847f3784065881a847b0e1c08185dd0b92275211bc2cf00f9089e2e98b7e8447162c03e41df8b3201f209dc19300fb003c5448b8700fa004409d8b7f17120164799822b100a1b2c3ff8a271706175c01682a1170901f65c381df044e1aec15d807d170e077c11386bb001e2e14111823713ae265c4e089b7104e20b405d839313a508de0078a891712023411584071619088e03e8b8703be089c35d822b10122dfc0078223046e1a844fb8a2b0196286a03ec1df16fe089c5c3800f0b9201f431080830d42289a11bc6c31301089e0ef8b7f170e01640ef8b87044e0044513815f0c41089e11587ff001e2dfc0848a8883bf164c2998583037618820dac7d9102e35320bfc5d901550396072816f861e3ccc4a140ef8a5e14b40da80ee829f271c00d413589c62782096c0dd03bd02b611585c2814b05dc0a7408d811a0afc49f406780ce2d542c580a516a628745ad8f330159029642e806780ce02945ad406796ba019c4138b58814b02942ca8b52814b) (ReplayFast.packedGroup 6 0x34ea023c4270405010e6bb8dc7197e3394122842b1c9d00ee2028651090a18d44664039800218c431a8dcb0862118420280a9094a3bb400288cc80473d0404940159b3a368c1e18c40802709046184007839e034461c4001802200e400a802303460afc328800100b22f3c58c8ada800301bc009800100fa001c00a8023028e00e428080250c9e00ec30981b708ce097c0e792170dae1ec451d84b70d2a1a4c0288dd28077073c90b86d70f6212dc6e54039802a0b340464023800201f4012801500221a340fe401580de000400a8d4b000e01f4328864f1a56015414f8196802b01f4012858d00de004c309800700fa008c328864f12a6256c00a895480471944327802312a6256c47c89548047015414f86510c9e065a009c0230ca6000400381cf00fa01bc01c824100260cf4166826d0e8e0984032803b2432043c644401380de000403e8007004600e40098b05053e015467789470ca62a6414f80550ca20cfc021879d117e300a021c64f12b5004e037800100fa001c011803900860afc0e78241242e1b643a58269008e194c54c81cf0482485c36c874b04d209b43288b1900263ccc6014013839e090490b86d90e96004c13440438002001c0e7806f00fa008c01c8241242e1b643a58269057e17dc02180478c9e194c54c865115ee3ccc57640438002001c0e7806f00fa008c01c8241242e1b643a582690026194c54c8001000e073c037807d004600e412092170db21d2c13486510086076c3ce8c028087194c08b8a988073073c6a58cf3008e013401d803f0072010c6468d3f18d2051420592171a9e351c36d85090842311a026c0650db21b6c3a587a70bee34ec4ac82bf0b4a354c122842508a61adc0d481e8808f009434a868d067a0b341aa804300ca1b643a586b71aa6163431740238002001c0e7807d00de008c19e82cd0696011c69d824304da1d1c1308065008700ec0214047848209b43a382610ed6019401d80771915010e329810f1919008e0d18001000e073c03e802500de1634011804300ca1ecc77286db1a96027463040438ca600ec01e80db1915008e0e78023002609043298a990ca202b479987ff10122d8c60187510eee04a48dc8dce8047194c54c86511a22076c5e540138c9e194c54c86511802004c0118e7f01d21b4403991890a520eb2011c03b007e144a009c6510c9e30043298a990a4601cc57b82bf0a05001e0038c1d0026050c0098007183a00043468145011d004e00380771839001e01180430a0625d400984a7000e01f4012809507b602fa021c013028e010a009c07d004a1634011800700fa009400086330c9e1a4c62883e300262f7c240802706e20462021c10100fa008c0008c29004a1a34327858d008631141ed8c510292147c2508362808701f40118001189a30c402d806f000e3104068842305be01b43d28c3d19ba18bc62a4023800e0004349841500023134011869300fa0094037858d0c2631541cd8c35185a087c34a82331245008e003804b186201f4012806f000231342c6861318aa0e6c61a81cd1882090402d80d100460f6c0a281470282311460e8c291842108c1ac80dd0181008e15f807d004a01bc0008c4d0b1a184c62a839b186a30b410f86950d2608cc00386510d1a193c62880b3024212040098c1d0286147c0f08059148d001e000806f1862090402d8c4d01a201f4012868d0c9e0f7c1eb8c51188a108c00380470046010c0268481090601a44ac81311842097c0c8805f127d01362058c4918a2194c0098e9f183a477c088804d01b605a4076831880d31a54346864f0d261204241813112463084069819100a300241194043985a01bc34a8693047630641128922804701f401283d7000e011c6188c450ac60004626842307be31442c68c2d06fa01bc12080d10d2a1a4c01183e508160e6c110823b183230d402180510e8a1e8c8f68121089901460e48c050e3e01441004023857e0004626842318a201bc618824100b6034403e8c4906be026c0098023183a477c0a1813900d205a204dcc510d1a18d42408483184204f46af819f087e147c0df400780fa00941eb8c45186230b40e4806f075a12ac3978c19226e001a03ec06f00021944318864f077201f46268c3101a2090404d8c41185a167c0e48557075a12ac393872f22da30645af9137181a102c62280b71892108c1e0835f07de0e9c62885a10902132c3058141187a083c610409b800201f462683bb188a194432783b90b3e15cc62a84250aae0f1c628806f01a230c4616814b03ca30840c28c290a2243fa03ec09b0772194432780010b3e155c6a581cf00de01f4695409b877201bc1e483c3013634fc6a18c0d012231a46888d53048a031204dc06f079a0f241dc80010ca2193c2cf809b006e347c1ea8d2e8137155c0e7807d838e1042037c0010ca2193c6bd8c391a6e073c03786d1231201f41dc83c9078635bc6b980910b3e345c25a8ef0811f147c008407d800235ec61c81cf004a01bc36b87b10c9e01f404789e709ca009400884b7098635fa047c2bf0ca2023c04bc059179d023e61c80011af634dc15f82cd00b2014c32886330ca6345c0ff844902dd01f6327895b12b22574206858d12a901de329810e80df485c5598d6f0ca20ee41e18d7306d2303421b834880d330840c28c2880a334a40f140378962)))) (q (q (ReplayFast.packedGroup 6 0xc007830300b208ac3ff87c50a8600fc8e08547152e1484340804f00de03941ff801f805606ec109866d003e074c2c6804a807f01b4001800f0606016411587ff0fae150c1be854500de2a5c187868300a600fa037c30301ca010e2e4868100864472036c003001e016411587fd21ae1ffc3b087510f8a45cc2a4854f0a4218b41be8291152e17240cd800909c6264c4ca8165134901ae0078a9c8007150c007801100d6000c00280e4800701641408543034e01b47998a9901ca209c0018a9480db01640d382810a8628e441380e5000628d2035c54309d20392034c5d700890196115802680c70f4428f40018002054a02fc00104f50176000815c80af00044154055800212ea029c00103e50146000834c809f000411c404b80020db2024c001110d011e0008874808b00048e140438002439a020c1611ced00ee024838c805f21fc43d92391111009e00080390076009c29980d70712174c3ca86f5005e1bb402086790022299c1a687fd01ea435c2d988028083000434081bb0e2608d4108849d167500be01c800f0076009c0208045008619ec3ff87fd21ae0bb4004880309c619e43d7802f01622782021c039004e14cc01d81c30072009c2998011094e0114007803b01ae174c33c8a670ffe1ff486b88030b6602341a3802f0085011601c800f0076009c29980d70712174c3ca86f5008e002400880450f36012c54e89e915ca039c593404b94ce1ff486b804a809b2a744f48843164d012e00480111006138c33c80450b66270a023c00103761c4c11a820b0ae200d424e84b301f63402020c03b00720104013404390721f2a020c9e50b0614cc0dd8036804f000402980390ba600ec2c181e7015a1ff486b80410022009c1a684e91006010c33c404180a607e4000803b0072160c02080ad0ffe1f5c02985d3002201141a687c117ae28f415a8b268087062c3d7404184fe014a01fca99153a27e453881fb1e4900ee2c9803980b200e4003c00715b500e6166805912a500de27180088067165c01240098012276c16883468047000408e81f280130d1c15f8008802720b43d740098012291400985930cf2200c8e78313095e160c5d8401b833a033200ac00115e9002615d8009059e276a004c001002619e432a80090c22004440185d309720d343b188170f5e3c9c0c581f70bb23a1c1164009859e276c004801380b22eba004c5931769001e14f805916a617d414f80968003001c2cd8000800f004c0088007004a00241e283cd000211846d94013800e009400480110002118434686930c4a02441bd40098002047c003802500021a343498625189a0f041e38c4501223102003c01518a2193c0118c45004a001c62083bb189a143426384931842000430f8c55085630e412284cf090201c40a28c29025a3072003c01518a21944242800718be3082003c651002a31440118c4500ba30e4000868d0d26006c01b840f009e102c3128c4d0722001c0098c2d1892108461c80010c2218cc3498009006630d42e082b101721d2c1078c3c806700cc21f80010c2218cc31b8695043209540028e29042a1b9c07c8c290a0206140de40098002184434a8693043a20a411980c70302002201bc015183230e40008611185a004c2ae401b8b12000200ac0150036008c6bf8da7181a32040318d2e804700043468693091e008c286812f0c49006e00a80250c9e0f2400d803701c635fa01bc0150002028c00a80250792006c00084610046187c6e98245007e184401b833d09dd00de00a80250792006c00084610046187c6e98dc3085200dc2508cc7048a34bc03a855f1a1500de00085891ab5008e32780a68037000434686930c4a35746e54015804a0004308864f0036008c00a83c9077e36cc6b9850d0c3e131c6dd8493048a32ec691855d18ee10246d7842900e201d467f4015804a008c000864f002a3674286861f098e36ac249842b196e35bc000861f1b560914308804b1a3e13bc03a833d0abe33f200dc0391b6e35cc00d840f18ee0a2c1128d22803735cc06486510d26006c000868d0c9e18946d9803b098e12042498cbb006e10646d784211a860a940e08d8b030a1b540698cfe806f000434686930c4a0094328836b081610dc63b90ff193600dc67f80d9008100ee000868d0d261894328801b004a144467f803b1b5e0dac205843701b231dc64d803700831b540bc813e8077144467f85011b66000434686931ae60324328848500ae18441f2842121f2127c3d287a30f420d5c5ba8b5f040e0fb46c584d1034201040b384810926338428e8cba80731944242869300360094000868d078600e401d84610a2202ac021849f1b7e00cc1ab84271a56341c6bd81cf00ae00043088f2f00da1b4436c8d930ef21d2c36a825707de0ac413b85a1042a3582021cd071af619441b5840b086e31f406c8c9f1a561b540bc88311b2500ee3288485004a0f0c01c864f098e133c249803b1af6330c0218dbf081631f40318d2a808700941e180010d1a1a4c31286510036109c6bd81cf0902352c15f82a50382364c0c285a50daa06e4683403b8ca2121401283c3007210c400086370d2a00ec0028e2909f500ee000861f081e027c20284310c9e133c26384930902194424286950d1a194c01d84fb06ce05ac871818106aa309424b8043008e12d415f874d00d6) (ReplayFast.packedGroup 6 0x1a0c0038069003e005c002815f011a000c2c48013003200ca003c00f002200b401480070016173c02f8303059a00aa003c007000600a401a80210002007c00b802d001a004c018801d0576040c0464007805200d40108001003e005c29285dd000e00ec0094029803e00840008029006a00b4002800b05760234081800c805300b4002800b003e0084000803503b6005c00880290b920074028807f011900a600180210002007c67c801c803f003c00f40218b26002c2c18011005a174c2a186110066165c0148297000602bc295802f09d20ae401085670f9e1f343eb87eb1812185c82a8e9d007a3cbc10f81cb02b500be016801109d200ba014c5d9053200a201bc5d7021500060008bcc806b000451d403380022f52017c00103a900b600089da805700044ad402980020992013c0011751007e0008a9a803b0004571401780022f8a009c0011649003600089e6801700045ef4007800223aa001cbdb0003000400580650ffa435c3ff87d7001a1a1c2c980270b061754003801300060d1c176895d12aa255c0468019010e24e2005c017000f0afc0134001802200042c98013000e23c451e8be100162c9c139802704561ffc40288090e761d443b087d70d961ddc2f8858317ae0ad45ee82bb00ce00ac221801f197243442ec85e5019e3a1c0d881f70dba17cc114400b800e28f4000859317c223c416a85d300a2019c013829f0456201440486cb0eee32e4868844317d6094408d4007800e023415d8026800f00042c980070002160c0f38dda800f1a0400086f50b26002c01380d70506171c2998795000e01542c1801d004a44e43fe87ab100a1b2c0dd8009005204d42f18df1197228b2014cbd31be22e9a005c0010b26002c019401d8b2e0002005c0010b8e14cc3ca86f50d0212b4013822b100a1b2c2c180d70506001c02a8a2d174604cc5d340078002160c11588050d96004c29a817303ee20b458f8a0f02662c8a000c001003a001c11588050d96000400e8b53179e28cc007800b01ca00145e5825f197204cc66c85d9178e06b45e4401d857600e200bc00112a5004e00780011526003c2c18593002614cc0dd830e8027003c54b806b0b262eb454c400b80022f3c0468a9313be101c58e4003808a0042000c00300020044005805905020bec17980130bae005c10482050476022c0448a85093a13ac0a880810081005e2eb82fb0465002e02c800100060bec009822b0ffe1f5c3e285d723820df4119801100ae175c023828105e61a140fb8209040a333468a83e503ce1ca420d845708c6022c19680291cee01740858479045d000600b803500b208ac3ff87d70006002c45f87c523820df4000802503ba149c40286cb0ea2175c10e8011137222645938275005a03843348b22802f016411587ff0006002c45f87c5000200940ec81dd0a4e00bc34184d10ec21d44404801100d2023400e80170be209d406f85b913d1007600e88f0802f004428080170eda101c04c403580b2004c15f8956805f016411587ff0006002400988050d96175c27189e30cf22e3c01689e10b122792009c059057e000c05a80010a86004c050802f0b6e04aa017c08d0f5e049c4ae401d81962152009c003003a02d4050800100160a3402c822b0ffe1d84339802f03ee00d41ff8009011a004c02640358ce60164000801d088208ac40286cb0a86167c73785d90c2a2562017c2310812048c621401d80b20afc05a800b051a000c0508681000219cc00884610d52014c0af801d0802132c031401d8bae08ec34880f68003000415f8058800300042cd801108ba000c08a805904561ffc3a8800b052618b42f880030bae150c008814f0f8a151c1be841d0e52022400e867907fe00bc593401d800600442eb805904561ffc3e2875100160a4c316854706fa107404487290be2150c0a788050d960074050802f0012473c271802d13c500be2eb8e0505e20fdc040401d80b208ac40286cb0ffe000c2eb87af07fe2c840168b228003000c2eb85430b3600440a781150016016411587fd21ae201436587ff12b22574413802d0caa25544ab8681003a0004034846d127e22fc14781af01421ea424e83390f5d007622e814c8017003c02c822b0ffe002c54b8003100a1b2c2eb801d153200b454e401d801e002c54b805904561ffc15080108017000c00e815500b20074001800f016a00bc2eb800b041a0bec547887703ea22140448029031e0182005c01d00061a0401a800b00a6004201ac01d020e02d40078059003a162411587fd0f56435c2cd8025006a2a9c54f85230aca05fc0084035801200d491c8a7701e229ca01aca8301e22d32017c22b0ffa435c00182f3005d0076007801d00f201ec42783b7006d00760078a99016a016400181af04561ff486b803f008600d400e830f093a00045388a9d104e48e454140358456010c40286cb0bae00d4045830f07fe066420c86470882392411a40438b6e0c3a01fc00301060c3a001c0b5000500ae185834303060b6a00fc25b0611000e0088003001e0c0c02c822b0ffa435c3ff87c50a8601b401581db007e1a0c029804b07fe010c1be85470a42007a025c003001e0c0c02c822b0ffa435c015806d03b600fc34180530096283c51e84070119012e4bf898f12fa262c4c685dd017500fe00487f909c625fc91c898e8057)) (q (ReplayFast.packedGroup 4 0x16545e5808d000a004c007859d0b16001c5e9852300e628e4352817b02ee00543008b228007002c00080050026003c2ca85990b3a162c003808d0d4a00245e38103146a17e400a9129000605ec0524009862600242f585e3024a021440a8817038a016c3a887cd225209d436781050a4603ba003c00b011a298c54c8a95152600242f58523089d0016006800b00020044271800717561a940468ba1002e2b540028ba7001e2a340818a2d002a162c58b823f17450016005800100222eac2718005011a008c262894c802f0004161894c80270b04000400d8b2a0002005c2cf000100261ce8024800f13a400440058d060022001c3e900250006008802d002e1a0c00385d700d2001400580210002053c046800d0006020c0098031061a006400d8032803300b40068003002e001c2eb80110042053c04180130d0601a4046801f04e606b438985d903ee03ca006c011005a1a0c0038069004202342eb814f0002001400580170bba003400980470032009c00e866106260432013c2fb050200ac01484e905de4444013830503ee091a015c47d009100a60b180368033001c010800d00260bec0008017000a002c2eb8033108a04da006c017000a002c2ee8011005a1a0c0038069003e0234186800d0196206c34e865f09d2009a002c011005a) (q (ReplayFast.packedGroup 1 0x3c2ca85990b3a162c003800315c22b7456d823f02062ac400a8a028007002c00080050026003c2ca85990b3a162c003808d02da002c00080030b32) (ReplayFast.packedGroup 0 0xc16880008007246c008800305ae0002001c00b0002001404686a50026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35842 : (runProg 6 (evenMask 217) (s35842,get4 s35842 0) p35842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h42 h46 h64 h78 h84 h92 h102 h106 h111 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s35842 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R Z7402 u82 82),(R u1 Z4 1)⟩,⟨Z1046,Z5209,Z1046,Z1046⟩,⟨Z1914,Z5860,Z1914,Z1914⟩,⟨Z2858,(R Z6740 u68 68),Z2858,Z2858⟩⟩,⟨⟨Z268,(R (R Z4274 u42 42) u106 106),Z7660,Z268⟩,⟨(R u121 Z1274 121),Z5344,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,Z6086,Z2189,Z2189⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6835 u68 68) u88 88),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z440,Z4662,Z440,Z440⟩,⟨(R u126 Z1544 126),Z5513,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2454,Z6324,Z2454,Z2454⟩,⟨Z3427,Z7008,Z3427,Z3427⟩⟩,⟨⟨Z705,(R Z4925 u78 78),Z705,Z705⟩,⟨Z1728,(R (R Z5667 u42 42) u106 106),Z1728,Z1728⟩,⟨(R u116 Z2695 116),(R Z6520 u88 88),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3635,Z7166,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3915,Z7454,(R u65 Z23 65)⟩,⟨Z1079,Z5244,Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R Z5962 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z2916 116),(R Z6760 u68 68),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4392,(R Z7723 u88 88),(R u71 Z319 71)⟩,⟨Z1355,Z5390,Z1355,Z1355⟩,⟨(R u111 Z2233 111),Z6152,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z6870 u68 68),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4750 u12 12) u78 78) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1569,(R (R Z5547 u42 42) u106 106),Z1569,Z1569⟩,⟨Z2507,(R Z6372 u82 82),Z2507,Z2507⟩,⟨Z3491,Z7063,Z3491,Z3491⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z4949 u78 78),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1788,(R (R Z5755 u42 42) u106 106),Z1788,Z1788⟩,⟨Z2719,Z6606,Z2719,Z2719⟩,⟨Z3689,(R Z7211 u82 82),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4014 u12 12),(R (R Z7515 u82 82) u88 88),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),Z5287,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,(R Z5998 u68 68),Z2030,Z2030⟩,⟨(R u121 Z2958 121),(R Z6786 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4474 u42 42) u106 106),Z7814,(R u7 Z336 7)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5433 u42 42) u106 106),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2278,Z6212,Z2278,Z2278⟩,⟨Z3325,Z6896,Z3325,Z3325⟩⟩,⟨⟨(R u92 Z582 92),(R Z4829 u12 12),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5583 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2556,(R Z6420 u83 83),Z2556,Z2556⟩,⟨Z3534,(R Z7099 u83 83),Z3534,Z3534⟩⟩,⟨⟨(R Z806 u78 78),(R Z4979 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1823,(R (R Z5771 u42 42) u106 106),Z1823,Z1823⟩,⟨Z2770,Z6656,Z2770,Z2770⟩,⟨Z3764,Z7272,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4107 u78 78),(R Z7598 u83 83),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1198,Z5315,Z1198,Z1198⟩,⟨(R u102 Z2070 102),Z6042,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u57 Z3031 57),(R (R Z6810 u68 68) u83 83),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4571 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1475,(R (R Z5470 u42 42) u106 106),Z1475,Z1475⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6266,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3375,Z6938,Z3375,Z3375⟩⟩,⟨⟨Z641,(R Z4879 u12 12),Z641,Z641⟩,⟨(R u1 Z1674 1),Z5639,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2631,Z6474,Z2631,Z2631⟩,⟨Z3591,Z7138,Z3591,Z3591⟩⟩,⟨⟨(R Z886 u20 20),(R (R (R Z5016 u42 42) u78 78) u106 106),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u116 Z1861 116),(R (R (R Z5787 u42 42) u106 106) u127 127),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2829,(R (R Z6718 u68 68) u83 83),Z2829,Z2829⟩,⟨Z3821,(R Z7328 u83 83),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3864,(R Z7407 u82 82),(R u1 Z11 1)⟩,⟨Z1054,(R Z5221 u127 127),Z1054,Z1054⟩,⟨(R u102 Z1954 102),(R Z5865 u127 127),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2874,(R Z6744 u68 68),Z2874,Z2874⟩⟩,⟨⟨(R u102 Z289 102),(R Z4312 u127 127),Z7669,(R u102 Z289 102)⟩,⟨(R u121 Z1280 121),(R (R Z5353 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2216 111),Z6110,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u126 Z3197 126),(R Z6851 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R Z4691 u127 127),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨Z1555,Z5519,Z1555,Z1555⟩,⟨Z2472,Z6332,Z2472,Z2472⟩,⟨Z3443,Z7018,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z716 7),(R Z4932 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1744 102),(R (R (R Z5671 u42 42) u106 106) u127 127),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6572,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3645,Z7184,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3947,Z7462,(R u65 Z28 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5250,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z5970 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R (R Z6768 u68 68) u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4411,Z7772,(R u71 Z324 71)⟩,⟨(R Z1364 u28 28),(R Z5414 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2247,(R Z6178 u82 82),Z2247,Z2247⟩,⟨(R u126 Z3304 126),(R Z6880 u68 68),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z526,(R (R Z4783 u12 12) u127 127),Z526,Z526⟩,⟨Z1581,Z5559,Z1581,Z1581⟩,⟨(R u57 Z2516 57),(R Z6380 u82 82),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3501,(R Z7071 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z768,(R Z4953 u78 78),Z768,Z768⟩,⟨Z1799,(R (R Z5759 u42 42) u106 106),Z1799,Z1799⟩,⟨(R (R Z2741 u54 54) u61 61),Z6616,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3703,(R Z7223 u83 83),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4042 u12 12),(R Z7534 u82 82),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),Z5293,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2048,(R Z6006 u68 68),Z2048,Z2048⟩,⟨(R u121 Z2962 121),(R Z6792 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4511 u127 127),Z7829,(R u7 Z340 7)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5440,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R Z2290 u106 106),Z6232,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3333,(R Z6903 u82 82),Z3333,Z3333⟩⟩,⟨⟨(R Z594 u68 68),(R (R Z4837 u12 12) u127 127),(R Z594 u68 68),(R Z594 u68 68)⟩,⟨Z1635,Z5594,Z1635,Z1635⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6428 u83 83),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3548,(R Z7106 u83 83),Z3548,Z3548⟩⟩,⟨⟨(R u1 Z814 1),(R Z4987 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,(R (R Z5775 u42 42) u106 106),Z1831,Z1831⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6672,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,⟨Z3780,Z7279,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4194,(R Z7607 u83 83),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1205 u20 20),Z5324,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2076,(R Z6050 u83 83),Z2076,Z2076⟩,⟨(R u121 Z3047 121),(R (R Z6814 u68 68) u83 83),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4579 u42 42) u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1485,Z5486,Z1485,Z1485⟩,⟨(R u111 Z2428 111),Z6276,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3384,Z6942,Z3384,Z3384⟩⟩,⟨⟨(R Z649 u78 78),(R Z4894 u12 12),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1689 65),Z5644,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2635 u52 52),Z6492,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3609,Z7145,Z3609,Z3609⟩⟩,⟨⟨Z928,(R (R (R (R Z5020 u42 42) u78 78) u106 106) u127 127),Z928,Z928⟩,⟨Z1885,(R Z5816 u127 127),Z1885,Z1885⟩,⟨Z2836,(R Z6724 u68 68),Z2836,Z2836⟩,⟨Z3827,(R Z7349 u88 88),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R Z7418 u83 83),(R u1 Z15 1)⟩,⟨Z1067,Z5227,Z1067,Z1067⟩,⟨(R u102 Z1966 102),Z5869,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2878,(R (R Z6750 u68 68) u82 82),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z306 7),Z4355,(R Z7704 u88 88),(R u7 Z306 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5375 u42 42) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u111 Z2221 111),(R Z6126 u88 88),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u126 Z3203 126),(R Z6857 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4718 u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1559,Z5529,Z1559,Z1559⟩,⟨(R u111 Z2487 111),(R (R Z6350 u82 82) u83 83),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3469,Z7047,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z736 71),(R Z4937 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1762 u106 106),Z5699,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2704 116),Z6580,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3653,Z7195,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3971 u127 127),Z7469,(R u65 Z32 65)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z5270 u42 42) u106 106),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R (R Z5978 u68 68) u83 83),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u121 Z2949 121),(R Z6774 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4442,Z7783,(R u71 Z328 71)⟩,⟨(R u92 Z1373 92),(R (R Z5421 u42 42) u106 106),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6190 u88 88),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3317,(R Z6887 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z540,(R (R (R Z4803 u12 12) u42 42) u106 106),Z540,Z540⟩,⟨Z1600,(R Z5565 u127 127),Z1600,Z1600⟩,⟨(R u57 Z2524 57),(R Z6398 u82 82),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3517,Z7078,Z3517,Z3517⟩⟩,⟨⟨Z782,(R Z4964 u78 78),Z782,Z782⟩,⟨Z1814,(R (R Z5763 u42 42) u106 106),Z1814,Z1814⟩,⟨Z2746,Z6632,Z2746,Z2746⟩,⟨Z3729,(R Z7243 u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4067 u78 78),(R Z7547 u82 82),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),Z5305,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2054 u38 38),(R Z6014 u68 68),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6798 u68 68) u82 82),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4558 u42 42) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5446,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2295,(R Z6240 u82 82),Z2295,Z2295⟩,⟨Z3351,Z6913,Z3351,Z3351⟩⟩,⟨⟨Z606,(R (R (R Z4861 u12 12) u42 42) u106 106),Z606,Z606⟩,⟨(R u92 Z1644 92),(R (R Z5610 u42 42) u106 106),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u116 Z2589 116),(R Z6436 u83 83),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3564,Z7113,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z827 1),(R Z4994 u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1843 u52 52),(R (R Z5779 u42 42) u106 106),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u126 Z2813 126),Z6688,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3787,(R Z7294 u83 83),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4238,(R Z7614 u83 83),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5330 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2097 57),(R Z6060 u88 88),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3069 u127 127),(R Z6822 u68 68),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4585 u42 42) u106 106) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1497,(R Z5502 u127 127),Z1497,Z1497⟩,⟨(R u111 Z2434 111),(R Z6296 u82 82),(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3390,(R Z6966 u83 83),Z3390,Z3390⟩⟩,⟨⟨Z654,(R (R Z4900 u12 12) u127 127),Z654,Z654⟩,⟨(R u65 Z1698 65),Z5648,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2644 116),(R Z6504 u88 88),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3615,Z7151,Z3615,Z3615⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5056 u78 78) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1895 u38 38),(R Z5831 u127 127),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2842,(R Z6730 u68 68),Z2842,Z2842⟩,⟨Z3832,Z7377,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R Z7436 u88 88),(R u65 Z19 65)⟩,⟨Z1074,(R Z5234 u127 127),Z1074,Z1074⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5954 u68 68),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6756 u68 68),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4381 u42 42) u106 106),(R Z7712 u88 88),(R u7 Z314 7)⟩,⟨(R u92 Z1317 92),(R (R Z5379 u42 42) u106 106),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2225,Z6138,Z2225,Z2225⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6864 u68 68),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z512,(R Z4726 u127 127),Z512,Z512⟩,⟨Z1564,(R (R Z5543 u42 42) u106 106),Z1564,Z1564⟩,⟨Z2497,(R (R Z6360 u82 82) u88 88),Z2497,Z2497⟩,⟨Z3473,(R Z7055 u83 83),Z3473,Z3473⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4942 u42 42) u78 78) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1770,(R Z5706 u127 127),Z1770,Z1770⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6588,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3665,(R (R Z7204 u82 82) u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4002 u12 12),Z7479,(R u1 Z36 1)⟩,⟨(R Z1127 u82 82),(R (R Z5274 u42 42) u106 106),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u71 Z2019 71),(R (R Z5986 u68 68) u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2954 121),(R Z6781 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4458,Z7799,(R u71 Z332 71)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5427,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2273,Z6204,Z2273,Z2273⟩,⟨Z3321,Z6892,Z3321,Z3321⟩⟩,⟨⟨(R u92 Z575 92),(R (R (R Z4816 u12 12) u42 42) u106 106),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R Z1604 u127 127),Z5579,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2547 121),(R (R Z6408 u83 83) u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,(R Z7090 u82 82),Z3524,Z3524⟩⟩,⟨⟨Z801,(R (R (R Z4969 u42 42) u78 78) u106 106),Z801,Z801⟩,⟨Z1818,(R (R (R Z5767 u42 42) u106 106) u127 127),Z1818,Z1818⟩,⟨Z2761,Z6640,Z2761,Z2761⟩,⟨Z3749,Z7265,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4083 u42 42) u78 78) u106 106),(R Z7563 u82 82),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1177 u83 83) u88 88),(R Z5311 u127 127),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨(R u102 Z2059 102),Z6030,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u57 Z3021 57),(R (R Z6802 u68 68) u82 82),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R (R Z4564 u42 42) u106 106),(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5466 u42 42) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u111 Z2332 111),(R Z6252 u88 88),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3357,Z6928,Z3357,Z3357⟩⟩,⟨⟨Z621,(R (R (R Z4865 u12 12) u42 42) u106 106),Z621,Z621⟩,⟨(R u1 Z1663 1),(R (R Z5614 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2625,Z6460,Z2625,Z2625⟩,⟨Z3572,(R Z7122 u88 88),Z3572,Z3572⟩⟩,⟨⟨Z873,(R (R (R Z5012 u42 42) u78 78) u106 106),Z873,Z873⟩,⟨(R u116 Z1850 116),(R (R Z5783 u42 42) u106 106),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2825,(R Z6714 u68 68),Z2825,Z2825⟩,⟨Z3805,(R Z7313 u82 82),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4259,(R Z7629 u83 83),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1253 57),Z5337,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2123 121),Z6076,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6831 u68 68) u88 88),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4614,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1533 126),(R Z5507 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R u111 Z2450 111) u127 127),(R Z6308 u88 88),(R (R u111 Z2450 111) u127 127),(R (R u111 Z2450 111) u127 127)⟩,⟨Z3417,(R Z6987 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z663,(R Z4921 u78 78),Z663,Z663⟩,⟨(R u65 Z1704 65),(R (R Z5663 u42 42) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,(R Z6512 u88 88),Z2656,Z2656⟩,⟨Z3620,Z7157,Z3620,Z3620⟩⟩,⟨⟨Z1025,(R (R Z5198 u42 42) u106 106),Z1025,Z1025⟩,⟨(R u102 Z1900 102),(R Z5836 u127 127),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2851,(R (R Z6734 u68 68) u82 82),Z2851,Z2851⟩,⟨Z3839,Z7394,Z3839,Z3839⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R Z7403 u82 82),(R u1 Z5 1)⟩,⟨Z1049,(R (R Z5212 u42 42) u106 106),Z1049,Z1049⟩,⟨Z1923,(R Z5861 u127 127),Z1923,Z1923⟩,⟨Z2863,(R Z6741 u68 68),Z2863,Z2863⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4275 u42 42) u106 106),Z7663,(R Z269 u38 38)⟩,⟨(R u121 Z1276 121),Z5347,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,Z6098,Z2198,Z2198⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6848 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z446,Z4666,Z446,Z446⟩,⟨(R Z1547 u78 78),Z5516,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u46 Z2465 46),Z6326,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3428,Z7009,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4927 u42 42) u78 78) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5668 u42 42) u106 106),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6530 u88 88),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3641,Z7169,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3923,Z7456,(R u65 Z25 65)⟩,⟨Z1082,Z5245,Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R Z5964 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z2921 116),(R Z6763 u68 68),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4394,(R Z7729 u88 88),(R u71 Z320 71)⟩,⟨Z1358,Z5395,Z1358,Z1358⟩,⟨(R u111 Z2234 111),Z6168,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u126 Z3301 126),(R Z6873 u68 68),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z519,(R (R (R Z4774 u12 12) u42 42) u106 106),Z519,Z519⟩,⟨Z1574,(R (R Z5548 u42 42) u106 106),Z1574,Z1574⟩,⟨(R u57 Z2509 57),(R Z6374 u82 82),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3495,Z7064,Z3495,Z3495⟩⟩,⟨⟨Z758,(R Z4950 u78 78),Z758,Z758⟩,⟨Z1789,(R (R Z5756 u42 42) u106 106),Z1789,Z1789⟩,⟨Z2735,Z6610,Z2735,Z2735⟩,⟨Z3690,(R Z7219 u83 83),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4022 u12 12),(R (R Z7517 u82 82) u88 88),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),Z5288,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2035,(R Z6000 u68 68),Z2035,Z2035⟩,⟨(R u121 Z2959 121),(R Z6787 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4475 u42 42) u106 106),Z7819,(R u7 Z337 7)⟩,⟨(R u92 Z1430 92),Z5435,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2286,Z6214,Z2286,Z2286⟩,⟨Z3326,Z6897,Z3326,Z3326⟩⟩,⟨⟨(R u92 Z584 92),(R Z4830 u12 12),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5585 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z6422 u83 83),Z2560,Z2560⟩,⟨Z3545,(R Z7100 u83 83),Z3545,Z3545⟩⟩,⟨⟨(R Z808 u78 78),(R (R (R Z4981 u42 42) u78 78) u106 106),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1825,(R (R Z5772 u42 42) u106 106),Z1825,Z1825⟩,⟨Z2771,Z6658,Z2771,Z2771⟩,⟨Z3775,Z7273,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4111 u78 78),(R Z7601 u83 83),(R (R Z162 u12 12) u20 20)⟩,⟨Z1202,(R (R Z5317 u42 42) u106 106),Z1202,Z1202⟩,⟨(R u102 Z2071 102),Z6044,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z3032 57),(R (R Z6811 u68 68) u83 83),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4574 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1476,(R (R Z5471 u42 42) u106 106),Z1476,Z1476⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6268,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3376,Z6939,Z3376,Z3376⟩⟩,⟨⟨Z644,(R Z4885 u12 12),Z644,Z644⟩,⟨(R u1 Z1675 1),Z5640,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2632,Z6476,Z2632,Z2632⟩,⟨Z3593,Z7140,Z3593,Z3593⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5017 u42 42) u78 78) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1866 u68 68),(R (R (R Z5788 u42 42) u106 106) u127 127),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2830,(R Z6719 u68 68),Z2830,Z2830⟩,⟨Z3823,Z7336,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R (R Z7412 u83 83) u88 88),(R u1 Z12 1)⟩,⟨Z1056,Z5222,Z1056,Z1056⟩,⟨(R u102 Z1957 102),Z5866,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2875 u127 127),(R Z6747 u68 68),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u102 Z292 102),Z4315,Z7674,(R u102 Z292 102)⟩,⟨Z1282,(R Z5362 u127 127),Z1282,Z1282⟩,⟨Z2217,(R Z6114 u82 82),Z2217,Z2217⟩,⟨(R u126 Z3199 126),(R Z6852 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z487 u78 78),Z4695,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1556,(R Z5520 u127 127),Z1556,Z1556⟩,⟨(R (R Z2479 u47 47) u64 64),Z6334,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3445,(R Z7040 u83 83),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z719 7),(R Z4933 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u102 Z1750 102),Z5685,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6574,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3647,(R Z7188 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3955,Z7463,(R u65 Z29 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5257 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z5972 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),(R Z6771 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4429 u42 42) u106 106),Z7776,(R u71 Z325 71)⟩,⟨(R Z1365 u28 28),(R Z5416 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2248,(R Z6180 u82 82),Z2248,Z2248⟩,⟨(R u126 Z3305 126),Z6884,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z529,(R (R (R Z4789 u12 12) u42 42) u106 106),Z529,Z529⟩,⟨Z1582,Z5561,Z1582,Z1582⟩,⟨(R u57 Z2518 57),(R Z6382 u82 82),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3503,Z7075,Z3503,Z3503⟩⟩,⟨⟨Z774,(R Z4954 u78 78),Z774,Z774⟩,⟨Z1805,(R (R (R Z5760 u42 42) u106 106) u127 127),Z1805,Z1805⟩,⟨(R (R Z2743 u54 54) u61 61),Z6626,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3716,Z7233,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4046 u12 12) u127 127),(R Z7535 u82 82),(R u1 Z45 1)⟩,⟨(R u7 Z1145 7),Z5296,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2049,(R Z6008 u68 68),Z2049,Z2049⟩,⟨(R u121 Z2963 121),(R (R Z6794 u68 68) u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4553 u42 42) u106 106),Z7839,(R u7 Z341 7)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5441,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R Z2292 u106 106),Z6234,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3335,(R Z6904 u83 83),Z3335,Z3335⟩⟩,⟨⟨Z599,(R (R (R Z4839 u12 12) u42 42) u106 106),Z599,Z599⟩,⟨(R u92 Z1638 92),(R Z5597 u127 127),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6430 u83 83),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3550,(R Z7107 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z817 1),(R Z4988 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,(R (R Z5776 u42 42) u106 106),Z1833,Z1833⟩,⟨(R u126 Z2807 126),Z6674,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3783,Z7283,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4202,(R Z7608 u83 83),(R (R Z166 u12 12) u20 20)⟩,⟨Z1206,(R Z5326 u127 127),Z1206,Z1206⟩,⟨Z2081,(R Z6052 u83 83),Z2081,Z2081⟩,⟨(R u121 Z3058 121),(R (R Z6817 u68 68) u83 83),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4581 u42 42) u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1487,(R Z5487 u127 127),Z1487,Z1487⟩,⟨(R u111 Z2429 111),Z6280,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3385,(R Z6955 u82 82),Z3385,Z3385⟩⟩,⟨⟨(R Z650 u78 78),(R Z4896 u12 12),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1692 65),Z5645,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2637 u52 52),(R Z6498 u88 88),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3611,Z7146,Z3611,Z3611⟩⟩,⟨⟨Z932,(R Z5021 u78 78),Z932,Z932⟩,⟨Z1888,Z5824,Z1888,Z1888⟩,⟨Z2837,(R Z6725 u68 68),Z2837,Z2837⟩,⟨Z3828,Z7366,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R Z7419 u83 83),(R u1 Z16 1)⟩,⟨Z1070,Z5230,Z1070,Z1070⟩,⟨(R u102 Z1969 102),(R Z5870 u127 127),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2888,(R (R Z6751 u68 68) u83 83),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z308 7),Z4359,(R Z7705 u88 88),(R u7 Z308 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5376 u42 42) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u111 Z2222 111),(R Z6128 u88 88),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u126 Z3204 126),(R Z6858 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4719 u127 127),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1560,Z5530,Z1560,Z1560⟩,⟨(R u111 Z2488 111),(R (R Z6352 u82 82) u83 83),(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3470,Z7048,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z739 71),(R Z4938 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1765,(R Z5701 u127 127),Z1765,Z1765⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6582,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3656,Z7197,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3974 u12 12) u78 78),Z7470,(R u65 Z33 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5271 u42 42) u106 106),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u71 Z2013 71),(R (R Z5980 u68 68) u83 83),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2951 121),(R Z6775 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4443,Z7787,(R u71 Z329 71)⟩,⟨(R u92 Z1377 92),Z5422,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z6192 u88 88),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3318,(R Z6888 u83 83),Z3318,Z3318⟩⟩,⟨⟨Z541,(R Z4805 u12 12),Z541,Z541⟩,⟨(R Z1601 u127 127),(R Z5571 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2538 121),(R Z6400 u82 82),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3519,Z7081,Z3519,Z3519⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4965 u78 78) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1815,(R (R Z5764 u42 42) u106 106),Z1815,Z1815⟩,⟨Z2748,Z6634,Z2748,Z2748⟩,⟨Z3732,(R Z7244 u88 88),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4071 u78 78),(R Z7548 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u71 Z1169 71),(R Z5306 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2055,(R Z6016 u68 68),Z2055,Z2055⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6799 u68 68) u82 82),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4559 u42 42) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u92 Z1443 92),(R Z5453 u127 127),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u46 Z2300 46),(R Z6244 u83 83),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3352,Z6916,Z3352,Z3352⟩⟩,⟨⟨Z609,(R (R (R Z4862 u12 12) u42 42) u106 106),Z609,Z609⟩,⟨(R u92 Z1651 92),(R (R Z5611 u42 42) u106 106),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u116 Z2598 116),(R Z6446 u83 83),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3566,Z7114,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z854 65),(R Z4997 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1845,(R (R Z5780 u42 42) u106 106),Z1845,Z1845⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6698,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3789,Z7299,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4240,(R Z7617 u83 83),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),Z5331,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2099 57),Z6068,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3071,(R Z6824 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4586 u42 42) u106 106) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1498,Z5504,Z1498,Z1498⟩,⟨(R u111 Z2438 111),(R Z6298 u83 83),(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3412,(R Z6967 u83 83),Z3412,Z3412⟩⟩,⟨⟨(R u46 Z656 46),(R Z4901 u12 12),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u65 Z1700 65),(R Z5649 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2645 116),(R Z6506 u88 88),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3616,Z7152,Z3616,Z3616⟩⟩,⟨⟨(R Z942 u20 20),Z5193,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1896 u38 38),Z5832,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2848,(R Z6731 u68 68),Z2848,Z2848⟩,⟨Z3833,Z7378,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R Z7437 u88 88),(R u65 Z20 65)⟩,⟨Z1075,Z5235,Z1075,Z1075⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5956 u68 68),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u116 Z2905 116),(R Z6757 u68 68),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4382 u42 42) u106 106),(R Z7713 u88 88),(R u7 Z315 7)⟩,⟨(R u92 Z1326 92),(R (R Z5380 u42 42) u106 106),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u111 Z2226 111),Z6142,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6865 u68 68),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R (R Z4741 u12 12) u42 42) u78 78) u106 106),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1565,(R (R Z5544 u42 42) u106 106),Z1565,Z1565⟩,⟨Z2498,(R Z6366 u82 82),Z2498,Z2498⟩,⟨Z3475,(R Z7057 u88 88),Z3475,Z3475⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4944 u78 78),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1771,(R Z5707 u127 127),Z1771,Z1771⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6600,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3666,(R Z7207 u82 82),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4010 u12 12) u42 42) u106 106),Z7485,(R u1 Z37 1)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z5275 u42 42) u106 106),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R (R Z5988 u68 68) u88 88),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u121 Z2955 121),(R (R Z6782 u68 68) u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4459,Z7802,(R u71 Z333 71)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5428,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2274,Z6206,Z2274,Z2274⟩,⟨Z3322,Z6893,Z3322,Z3322⟩⟩,⟨⟨Z576,(R Z4822 u12 12),Z576,Z576⟩,⟨(R Z1605 u127 127),(R Z5580 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2548 121),(R Z6414 u83 83),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3528,(R Z7091 u82 82),Z3528,Z3528⟩⟩,⟨⟨Z802,(R Z4971 u78 78),Z802,Z802⟩,⟨Z1819,(R (R Z5768 u42 42) u106 106),Z1819,Z1819⟩,⟨Z2766,Z6650,Z2766,Z2766⟩,⟨Z3756,Z7267,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4084 u42 42) u78 78) u106 106),(R (R Z7581 u83 83) u88 88),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1191,(R Z5312 u127 127),Z1191,Z1191⟩,⟨Z2061,Z6032,Z2061,Z2061⟩,⟨(R u57 Z3022 57),(R (R Z6806 u68 68) u83 83),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,(R (R Z4566 u42 42) u106 106),Z387,Z387⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5467 u42 42) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u111 Z2334 111),Z6260,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3359,(R Z6932 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z625,(R (R (R Z4866 u12 12) u42 42) u106 106),Z625,Z625⟩,⟨(R u1 Z1666 1),(R (R Z5615 u42 42) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2626,Z6464,Z2626,Z2626⟩,⟨Z3575,(R Z7123 u88 88),Z3575,Z3575⟩⟩,⟨⟨Z882,(R (R (R Z5013 u42 42) u78 78) u106 106),Z882,Z882⟩,⟨(R u116 Z1852 116),(R (R Z5784 u42 42) u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2826,(R Z6715 u68 68),Z2826,Z2826⟩,⟨Z3806,(R Z7316 u82 82),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4260,(R Z7636 u88 88),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1268 121),(R Z5339 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),Z6078,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6832 u68 68) u88 88),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4618 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1535 126),(R Z5508 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R u111 Z2451 111) u127 127),Z6316,(R (R u111 Z2451 111) u127 127),(R (R u111 Z2451 111) u127 127)⟩,⟨Z3422,(R Z6988 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u46 Z665 46),(R Z4922 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1706,(R (R Z5664 u42 42) u106 106),Z1706,Z1706⟩,⟨(R Z2665 u83 83),(R Z6514 u88 88),(R Z2665 u83 83),(R Z2665 u83 83)⟩,⟨Z3627,Z7159,Z3627,Z3627⟩⟩,⟨⟨Z1032,Z5205,Z1032,Z1032⟩,⟨(R u102 Z1902 102),(R Z5837 u127 127),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2852,(R (R Z6735 u68 68) u83 83),Z2852,Z2852⟩,⟨Z3854,(R (R Z7398 u82 82) u83 83),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,(R Z7404 u82 82),(R u1 Z6 1)⟩,⟨Z1051,Z5215,Z1051,Z1051⟩,⟨(R u102 Z1951 102),Z5863,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2872 u127 127),(R Z6742 u68 68),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4286,Z7667,(R Z270 u38 38)⟩,⟨(R u121 Z1277 121),Z5348,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2209,Z6100,Z2209,Z2209⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6849 u68 68),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z457,Z4683,Z457,Z457⟩,⟨Z1553,Z5517,Z1553,Z1553⟩,⟨(R u46 Z2467 46),Z6328,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3430,Z7012,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z710 7),(R Z4929 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5669 u42 42) u106 106),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u116 Z2697 116),(R Z6532 u88 88),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3642,Z7181,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3927,Z7457,(R u65 Z26 65)⟩,⟨Z1088,(R Z5246 u127 127),Z1088,Z1088⟩,⟨(R u7 Z1987 7),(R Z5966 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2928 u88 88),(R Z6764 u68 68),(R Z2928 u88 88),(R Z2928 u88 88)⟩⟩,⟨⟨(R u71 Z321 71),Z4406,Z7769,(R u71 Z321 71)⟩,⟨Z1361,(R Z5396 u127 127),Z1361,Z1361⟩,⟨Z2239,Z6172,Z2239,Z2239⟩,⟨(R u126 Z3302 126),(R Z6874 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z522,(R Z4780 u12 12),Z522,Z522⟩,⟨Z1579,(R (R Z5549 u42 42) u106 106),Z1579,Z1579⟩,⟨(R u57 Z2512 57),(R Z6376 u82 82),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3498,(R Z7069 u83 83),Z3498,Z3498⟩⟩,⟨⟨Z761,(R (R Z4951 u78 78) u127 127),Z761,Z761⟩,⟨Z1790,(R (R Z5757 u42 42) u106 106),Z1790,Z1790⟩,⟨Z2738,Z6612,Z2738,Z2738⟩,⟨Z3691,(R Z7220 u83 83),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4030 u12 12),(R (R Z7518 u82 82) u88 88),(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),(R Z5291 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2036,(R Z6002 u68 68),Z2036,Z2036⟩,⟨(R u121 Z2960 121),(R Z6788 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4478,Z7822,(R u7 Z338 7)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5438,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2287,Z6216,Z2287,Z2287⟩,⟨Z3327,Z6900,Z3327,Z3327⟩⟩,⟨⟨(R u92 Z588 92),(R Z4834 u12 12),(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5586 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2570,(R Z6424 u83 83),Z2570,Z2570⟩,⟨Z3546,(R Z7101 u83 83),Z3546,Z3546⟩⟩,⟨⟨Z809,(R Z4983 u78 78),Z809,Z809⟩,⟨Z1827,(R (R (R Z5773 u42 42) u106 106) u127 127),Z1827,Z1827⟩,⟨(R u126 Z2800 126),Z6660,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3776,Z7274,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4114 u78 78),(R Z7604 u83 83),(R Z163 u12 12)⟩,⟨(R Z1203 u20 20),Z5319,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u102 Z2072 102),(R Z6046 u82 82),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u57 Z3033 57),(R (R Z6812 u68 68) u83 83),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4575 u42 42) u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1478,(R (R (R Z5472 u42 42) u106 106) u127 127),Z1478,Z1478⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6270,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3378,Z6940,Z3378,Z3378⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4888 u12 12) u127 127),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u1 Z1677 1),(R Z5642 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2633,Z6478,Z2633,Z2633⟩,⟨Z3594,Z7141,Z3594,Z3594⟩⟩,⟨⟨(R Z888 u20 20),(R (R (R Z5018 u42 42) u78 78) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1871,Z5809,Z1871,Z1871⟩,⟨Z2831,(R (R Z6720 u68 68) u88 88),Z2831,Z2831⟩,⟨Z3824,Z7339,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R Z7415 u83 83),(R u1 Z13 1)⟩,⟨Z1058,Z5223,Z1058,Z1058⟩,⟨(R u102 Z1962 102),(R Z5867 u127 127),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2876 u127 127),(R Z6748 u68 68),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4330 u42 42) u106 106),(R Z7698 u88 88),(R Z294 u78 78)⟩,⟨Z1288,(R (R Z5373 u42 42) u106 106),Z1288,Z1288⟩,⟨Z2219,(R Z6118 u83 83),Z2219,Z2219⟩,⟨(R u126 Z3200 126),(R Z6855 u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4702,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1557,(R (R Z5522 u42 42) u106 106),Z1557,Z1557⟩,⟨(R u111 Z2485 111),Z6346,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3446,Z7041,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),(R Z4934 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1751 102),(R Z5686 u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6576,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3649,(R Z7189 u83 83),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3963,Z7464,(R u65 Z30 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5268 u42 42) u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R (R Z5974 u68 68) u82 82),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),(R Z6772 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4430 u42 42) u106 106),Z7777,(R u71 Z326 71)⟩,⟨(R u92 Z1368 92),Z5418,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2250,(R Z6184 u83 83),Z2250,Z2250⟩,⟨(R u126 Z3306 126),Z6885,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z531,(R Z4795 u12 12),Z531,Z531⟩,⟨Z1590,Z5562,Z1590,Z1590⟩,⟨(R u57 Z2521 57),(R Z6384 u82 82),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3505,Z7076,Z3505,Z3505⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4956 u42 42) u78 78) u106 106),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1808,(R (R Z5761 u42 42) u106 106),Z1808,Z1808⟩,⟨(R (R Z2744 u54 54) u61 61),Z6628,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3725,(R Z7240 u88 88),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4058 u78 78),(R Z7538 u82 82),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),Z5303,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2052 u38 38),(R Z6010 u68 68),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2964 121),(R (R (R Z6795 u68 68) u82 82) u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4554 u42 42) u106 106),Z7845,(R u7 Z342 7)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5442 u127 127),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2293,Z6236,Z2293,Z2293⟩,⟨Z3339,Z6910,Z3339,Z3339⟩⟩,⟨⟨Z602,(R (R (R Z4859 u12 12) u42 42) u106 106),Z602,Z602⟩,⟨(R u92 Z1639 92),(R (R Z5608 u42 42) u106 106),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6432 u83 83),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3551,Z7110,Z3551,Z3551⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4990 u78 78) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1836,(R (R Z5777 u42 42) u106 106),Z1836,Z1836⟩,⟨(R u126 Z2809 126),Z6676,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3784,Z7289,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4214 u42 42) u106 106),(R Z7612 u83 83),Z194⟩,⟨(R Z1207 u20 20),Z5327,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2083,Z6056,Z2083,Z2083⟩,⟨(R u121 Z3059 121),(R (R Z6818 u68 68) u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4582 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1495,Z5496,Z1495,Z1495⟩,⟨(R u111 Z2431 111),Z6292,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3386,(R Z6959 u83 83),Z3386,Z3386⟩⟩,⟨⟨Z651,(R (R Z4897 u12 12) u127 127),Z651,Z651⟩,⟨(R u65 Z1694 65),(R Z5646 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2640 116),(R Z6500 u88 88),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3613,Z7147,Z3613,Z3613⟩⟩,⟨⟨Z935,(R Z5042 u78 78),Z935,Z935⟩,⟨(R Z1893 u38 38),Z5828,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2839,(R Z6726 u68 68),Z2839,Z2839⟩,⟨Z3829,Z7369,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,Z7427,(R u1 Z17 1)⟩,⟨Z1072,Z5231,Z1072,Z1072⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5871 u127 127),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6752 u68 68),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4367 u127 127),(R Z7707 u88 88),(R u7 Z309 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5377 u42 42) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2223,Z6134,Z2223,Z2223⟩,⟨(R u126 Z3206 126),(R Z6859 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4720 u127 127),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1562,(R Z5531 u127 127),Z1562,Z1562⟩,⟨(R u111 Z2489 111),(R Z6356 u82 82),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3471,Z7049,Z3471,Z3471⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4939 u78 78),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1767,Z5702,Z1767,Z1767⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6584,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3661,Z7198,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3982 u12 12),Z7474,(R u65 Z34 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5272 u42 42) u106 106),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u71 Z2016 71),(R Z5982 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),(R (R Z6779 u68 68) u82 82),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4455,Z7797,(R u71 Z330 71)⟩,⟨Z1386,Z5423,Z1386,Z1386⟩,⟨(R (R Z2266 u12 12) u42 42),Z6200,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3319,Z6889,Z3319,Z3319⟩⟩,⟨⟨Z544,(R Z4811 u12 12),Z544,Z544⟩,⟨(R Z1602 u127 127),Z5577,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2542 121),(R Z6404 u83 83),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3521,(R Z7087 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R Z784 u12 12),(R Z4966 u78 78),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1816,(R (R Z5765 u42 42) u106 106),Z1816,Z1816⟩,⟨Z2757,Z6636,Z2757,Z2757⟩,⟨Z3742,Z7258,Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4081 u42 42) u78 78) u106 106),(R Z7551 u82 82),Z88⟩,⟨(R u71 Z1171 71),Z5307,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z2057 102),(R Z6026 u68 68),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 Z3019 57),(R (R Z6800 u68 68) u82 82),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4560 u42 42) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1447,(R (R Z5464 u42 42) u106 106),Z1447,Z1447⟩,⟨(R u46 Z2302 46),Z6248,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3353,(R Z6919 u83 83),Z3353,Z3353⟩⟩,⟨⟨Z615,(R (R (R Z4863 u12 12) u42 42) u106 106),Z615,Z615⟩,⟨(R Z1656 u88 88),(R (R Z5612 u42 42) u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2611 u82 82),(R Z6448 u83 83),(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3568,(R Z7120 u88 88),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z856 65),(R Z4998 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1846,(R (R Z5781 u42 42) u106 106),Z1846,Z1846⟩,⟨(R u126 Z2816 126),Z6700,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3801,Z7300,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4246,(R Z7619 u83 83),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1245 57),Z5332,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2105 u42 42),Z6070,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6825 u68 68),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4587 u42 42) u106 106) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1499,(R Z5505 u127 127),Z1499,Z1499⟩,⟨(R (R u111 Z2448 111) u127 127),(R Z6300 u83 83),(R (R u111 Z2448 111) u127 127),(R (R u111 Z2448 111) u127 127)⟩,⟨Z3413,Z6975,Z3413,Z3413⟩⟩,⟨⟨Z657,(R (R Z4902 u12 12) u127 127),Z657,Z657⟩,⟨(R u65 Z1701 65),(R Z5651 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2647 116),(R Z6508 u88 88),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3617,Z7153,Z3617,Z3617⟩⟩,⟨⟨Z943,Z5194,Z943,Z943⟩,⟨Z1897,Z5833,Z1897,Z1897⟩,⟨Z2849,(R Z6732 u68 68),Z2849,Z2849⟩,⟨Z3835,Z7379,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3895 u12 12),(R Z7439 u88 88),(R u65 Z21 65)⟩,⟨Z1076,(R (R Z5237 u42 42) u106 106),Z1076,Z1076⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5958 u68 68),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u116 Z2909 116),(R Z6758 u68 68),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4383 u42 42) u106 106),(R Z7714 u88 88),(R u7 Z316 7)⟩,⟨(R Z1339 u82 82),(R (R (R Z5381 u42 42) u106 106) u127 127),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u111 Z2228 111),Z6146,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6868 u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4742 u12 12) u78 78),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1566,(R (R Z5545 u42 42) u106 106),Z1566,Z1566⟩,⟨Z2499,(R Z6368 u82 82),Z2499,Z2499⟩,⟨Z3488,Z7059,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z748 71),(R Z4945 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1773,(R (R Z5753 u42 42) u106 106),Z1773,Z1773⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6602,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3668,(R Z7208 u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4011 u12 12) u42 42) u106 106),(R (R Z7494 u82 82) u83 83),(R u1 Z38 1)⟩,⟨Z1129,(R (R (R Z5276 u42 42) u106 106) u127 127),Z1129,Z1129⟩,⟨(R u71 Z2022 71),(R Z5994 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),(R Z6784 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,Z4462,Z7804,Z334⟩,⟨(R u92 Z1426 92),Z5429,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2275,Z6208,Z2275,Z2275⟩,⟨Z3323,Z6894,Z3323,Z3323⟩⟩,⟨⟨(R u92 Z578 92),(R (R Z4825 u12 12) u127 127),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1606,Z5581,Z1606,Z1606⟩,⟨(R u121 Z2550 121),(R Z6416 u83 83),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3530,(R Z7095 u83 83),Z3530,Z3530⟩⟩,⟨⟨Z803,(R Z4972 u78 78),Z803,Z803⟩,⟨Z1820,(R (R Z5769 u42 42) u106 106),Z1820,Z1820⟩,⟨Z2767,Z6652,Z2767,Z2767⟩,⟨Z3762,Z7268,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4094 u78 78),(R (R Z7583 u83 83) u88 88),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1196,Z5313,Z1196,Z1196⟩,⟨(R u102 Z2067 102),Z6038,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u57 Z3029 57),(R (R (R Z6807 u68 68) u83 83) u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4567 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5468 u42 42) u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u111 Z2336 111),Z6262,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3372,(R Z6933 u83 83),Z3372,Z3372⟩⟩,⟨⟨Z637,(R (R (R (R Z4867 u12 12) u42 42) u106 106) u127 127),Z637,Z637⟩,⟨(R u1 Z1668 1),(R (R (R Z5616 u42 42) u106 106) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2629,Z6468,Z2629,Z2629⟩,⟨Z3579,(R Z7124 u88 88),Z3579,Z3579⟩⟩,⟨⟨Z884,(R (R (R Z5014 u42 42) u78 78) u106 106),Z884,Z884⟩,⟨(R u116 Z1856 116),(R (R (R Z5785 u42 42) u106 106) u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2827,(R Z6716 u68 68),Z2827,Z2827⟩,⟨Z3809,(R Z7325 u83 83),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4263,(R Z7639 u88 88),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1270 121),Z5340,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),Z6082,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 (R u92 Z3115 92) 116),(R (R Z6833 u68 68) u88 88),(R u116 (R u92 Z3115 92) 116),(R u116 (R u92 Z3115 92) 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4627,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1539 126),Z5509,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R u111 Z2452 111) u127 127),Z6318,(R (R u111 Z2452 111) u127 127),(R (R u111 Z2452 111) u127 127)⟩,⟨Z3424,Z7002,Z3424,Z3424⟩⟩,⟨⟨(R u46 Z667 46),(R Z4923 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1712,(R (R Z5665 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u116 Z2693 116),(R Z6516 u88 88),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3632,Z7162,Z3632,Z3632⟩⟩,⟨⟨Z1041,(R Z5207 u127 127),Z1041,Z1041⟩,⟨(R u102 Z1903 102),Z5854,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2854,(R (R Z6737 u68 68) u88 88),Z2854,Z2854⟩,⟨Z3858,(R Z7399 u82 82),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,(R Z7406 u82 82),(R u1 Z7 1)⟩,⟨Z1053,Z5218,Z1053,Z1053⟩,⟨(R u102 Z1953 102),Z5864,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2873 u127 127),(R Z6743 u68 68),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u102 Z286 102),Z4306,Z7668,(R u102 Z286 102)⟩,⟨(R u121 Z1279 121),(R Z5351 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2210 u47 47),Z6102,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u126 Z3195 126),(R Z6850 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4686,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1554,Z5518,Z1554,Z1554⟩,⟨(R u46 Z2469 46),Z6330,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3441,Z7017,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z713 7),(R Z4930 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u102 Z1739 102),(R (R Z5670 u42 42) u106 106),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u116 Z2698 116),Z6570,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3644,Z7183,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3939,Z7461,(R u65 Z27 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5248 u42 42) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z5968 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),(R (R Z6766 u68 68) u83 83),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4408,Z7771,(R u71 Z322 71)⟩,⟨(R Z1363 u28 28),(R Z5411 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2242,Z6176,Z2242,Z2242⟩,⟨(R u126 Z3303 126),(R Z6877 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z525,(R Z4782 u12 12),Z525,Z525⟩,⟨Z1580,(R (R (R Z5550 u42 42) u106 106) u127 127),Z1580,Z1580⟩,⟨(R u57 Z2515 57),(R Z6378 u82 82),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3500,Z7070,Z3500,Z3500⟩⟩,⟨⟨Z762,(R Z4952 u78 78),Z762,Z762⟩,⟨Z1791,(R (R Z5758 u42 42) u106 106),Z1791,Z1791⟩,⟨(R (R Z2740 u54 54) u61 61),Z6614,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3696,(R Z7222 u83 83),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4039 u12 12),(R Z7532 u82 82),(R u1 Z43 1)⟩,⟨(R u7 Z1141 7),Z5292,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2047,(R Z6004 u68 68),Z2047,Z2047⟩,⟨(R u121 Z2961 121),(R Z6789 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4509 u127 127),Z7823,(R u7 Z339 7)⟩,⟨(R u92 Z1432 92),Z5439,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R Z2289 u106 106),Z6218,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3328,Z6902,Z3328,Z3328⟩⟩,⟨⟨(R u92 Z591 92),(R Z4835 u12 12),(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R u92 Z1633 92),(R (R Z5588 u42 42) u106 106),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6426 u83 83),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3547,(R Z7102 u83 83),Z3547,Z3547⟩⟩,⟨⟨Z811,(R Z4986 u78 78),Z811,Z811⟩,⟨Z1829,(R (R Z5774 u42 42) u106 106),Z1829,Z1829⟩,⟨(R u126 Z2803 126),Z6670,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3778,Z7278,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4190,(R Z7605 u83 83),(R Z164 u20 20)⟩,⟨(R Z1204 u20 20),Z5323,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2074,(R Z6048 u82 82),Z2074,Z2074⟩,⟨(R u57 Z3034 57),(R (R Z6813 u68 68) u83 83),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4578 u42 42) u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1481,Z5479,Z1481,Z1481⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6272,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3382,Z6941,Z3382,Z3382⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4893 u12 12) u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1680,Z5643,Z1680,Z1680⟩,⟨(R Z2634 u52 52),Z6480,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3596,Z7144,Z3596,Z3596⟩⟩,⟨⟨(R Z890 u20 20),(R (R (R Z5019 u42 42) u78 78) u106 106),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1883,(R Z5810 u127 127),Z1883,Z1883⟩,⟨Z2833,(R Z6723 u68 68),Z2833,Z2833⟩,⟨Z3826,(R Z7346 u88 88),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R Z7416 u83 83),(R u1 Z14 1)⟩,⟨Z1060,(R (R Z5225 u42 42) u106 106),Z1060,Z1060⟩,⟨(R u102 Z1963 102),(R Z5868 u127 127),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2877 u127 127),(R Z6749 u68 68),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4342,(R Z7701 u88 88),(R u7 Z304 7)⟩,⟨Z1296,(R (R Z5374 u42 42) u106 106),Z1296,Z1296⟩,⟨(R u111 Z2220 111),(R Z6120 u83 83),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u126 Z3201 126),(R Z6856 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),Z4714,(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨Z1558,Z5524,Z1558,Z1558⟩,⟨(R u111 Z2486 111),Z6348,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3447,Z7046,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4936 u78 78) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1757 102),Z5698,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 Z2703 116),Z6578,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3651,(R Z7191 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3967,Z7467,(R u65 Z31 65)⟩,⟨Z1110,(R (R Z5269 u42 42) u106 106),Z1110,Z1110⟩,⟨(R u71 Z2010 71),(R (R Z5976 u68 68) u82 82),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6773 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4431 u42 42) u106 106),Z7778,(R u71 Z327 71)⟩,⟨(R u92 Z1370 92),Z5419,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2259,Z6188,Z2259,Z2259⟩,⟨(R Z3315 u127 127),Z6886,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z535,(R Z4799 u12 12),Z535,Z535⟩,⟨Z1591,Z5563,Z1591,Z1591⟩,⟨(R u57 Z2522 57),(R Z6386 u82 82),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3506,Z7077,Z3506,Z3506⟩⟩,⟨⟨(R Z780 u12 12),(R Z4958 u78 78),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1813,(R (R Z5762 u42 42) u106 106),Z1813,Z1813⟩,⟨(R Z2745 u61 61),Z6630,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3727,(R Z7241 u88 88),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4060 u78 78),(R Z7541 u82 82),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),Z5304,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2053 u38 38),(R Z6012 u68 68),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6797 u68 68) u82 82),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4555 u42 42) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5444 u42 42) u106 106),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R Z2294 u106 106),(R Z6238 u82 82),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3341,Z6912,Z3341,Z3341⟩⟩,⟨⟨Z605,(R (R (R Z4860 u12 12) u42 42) u106 106),Z605,Z605⟩,⟨Z1642,(R (R Z5609 u42 42) u106 106),Z1642,Z1642⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6434 u83 83),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3563,Z7111,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4992 u42 42) u78 78) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1839 u52 52),(R (R (R Z5778 u42 42) u106 106) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6686,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3786,(R Z7293 u82 82),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4215 u42 42) u106 106),(R Z7613 u83 83),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,Z5328,Z1235,Z1235⟩,⟨(R u57 Z2095 57),(R Z6058 u88 88),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3060 121),(R Z6821 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4583 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1496,Z5501,Z1496,Z1496⟩,⟨(R u111 Z2432 111),(R Z6294 u82 82),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3388,(R Z6964 u83 83),Z3388,Z3388⟩⟩,⟨⟨Z653,(R Z4899 u12 12),Z653,Z653⟩,⟨(R u65 Z1695 65),Z5647,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2642 116),(R Z6502 u88 88),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3614,Z7148,Z3614,Z3614⟩⟩,⟨⟨(R Z938 u20 20),(R Z5048 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1894 u38 38),Z5829,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2840,(R Z6727 u68 68),Z2840,Z2840⟩,⟨Z3830,Z7370,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,Z7430,(R u1 Z18 1)⟩,⟨Z1073,Z5232,Z1073,Z1073⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5872 u127 127),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6753 u68 68) u88 88),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z311 7),Z4371,(R Z7708 u88 88),(R u7 Z311 7)⟩,⟨(R u92 Z1315 92),(R (R Z5378 u42 42) u106 106),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2224,Z6136,Z2224,Z2224⟩,⟨(R u126 Z3208 126),(R Z6863 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z493,Z4722,Z493,Z493⟩,⟨Z1563,(R (R Z5542 u42 42) u106 106),Z1563,Z1563⟩,⟨(R u111 Z2490 111),(R (R Z6358 u82 82) u88 88),(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3472,Z7052,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z742 71),(R Z4940 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1768,(R Z5704 u127 127),Z1768,Z1768⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6586,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3663,(R (R Z7202 u82 82) u83 83),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,(R Z3998 u12 12),Z7475,Z35⟩,⟨(R Z1126 u88 88),(R (R Z5273 u42 42) u106 106),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5984 u68 68),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z2953 121),(R (R Z6780 u68 68) u83 83),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4456,Z7798,(R u71 Z331 71)⟩,⟨(R Z1393 u83 83),Z5426,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R (R Z2268 u12 12) u42 42),Z6202,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3320,(R Z6890 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z545,(R (R Z4812 u12 12) u127 127),Z545,Z545⟩,⟨(R Z1603 u127 127),Z5578,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2544 121),(R (R Z6406 u83 83) u88 88),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3522,(R Z7088 u82 82),Z3522,Z3522⟩⟩,⟨⟨Z791,(R Z4967 u78 78),Z791,Z791⟩,⟨Z1817,(R (R Z5766 u42 42) u106 106),Z1817,Z1817⟩,⟨Z2758,Z6638,Z2758,Z2758⟩,⟨Z3746,Z7261,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4082 u42 42) u78 78) u106 106),(R Z7557 u82 82),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5309 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u102 Z2058 102),(R Z6028 u68 68),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z3020 57),(R (R Z6801 u68 68) u82 82),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4562 u42 42) u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1461,(R (R Z5465 u42 42) u106 106),Z1461,Z1461⟩,⟨(R u46 Z2304 46),(R Z6250 u88 88),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3355,Z6925,Z3355,Z3355⟩⟩,⟨⟨Z620,(R (R (R Z4864 u12 12) u42 42) u106 106),Z620,Z620⟩,⟨Z1659,(R (R Z5613 u42 42) u106 106),Z1659,Z1659⟩,⟨Z2613,(R Z6452 u88 88),Z2613,Z2613⟩,⟨Z3570,(R Z7121 u88 88),Z3570,Z3570⟩⟩,⟨⟨(R (R Z859 u82 82) u83 83),(R (R Z5001 u78 78) u127 127),(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R u116 Z1847 116),(R (R (R Z5782 u42 42) u106 106) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6713 u68 68),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z3803,Z7303,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4250 u127 127),(R Z7623 u83 83),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1248 57),Z5335,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),Z6074,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6830 u68 68) u88 88),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4594,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1530 126),Z5506,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u111 Z2449 111),Z6304,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3415,(R Z6985 u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4903 u12 12) u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u65 Z1703 65),(R Z5652 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,(R Z6510 u88 88),Z2651,Z2651⟩,⟨Z3619,Z7154,Z3619,Z3619⟩⟩,⟨⟨Z1023,Z5196,Z1023,Z1023⟩,⟨(R u102 Z1899 102),(R Z5834 u127 127),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2850,(R Z6733 u68 68),Z2850,Z2850⟩,⟨Z3837,Z7384,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3907,(R Z7440 u88 88),(R u65 Z22 65)⟩,⟨Z1077,Z5242,Z1077,Z1077⟩,⟨Z1977,(R Z5960 u68 68),Z1977,Z1977⟩,⟨(R u116 Z2910 116),(R Z6759 u68 68),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4391,(R Z7719 u88 88),(R u7 Z317 7)⟩,⟨Z1341,(R Z5389 u127 127),Z1341,Z1341⟩,⟨(R u111 Z2232 111),Z6150,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6869 u68 68),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4747 u12 12) u78 78),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1568,(R (R Z5546 u42 42) u106 106),Z1568,Z1568⟩,⟨(R Z2506 u110 110),(R Z6370 u82 82),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3489,Z7061,Z3489,Z3489⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4947 u78 78),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1787,(R (R Z5754 u42 42) u106 106),Z1787,Z1787⟩,⟨(R u116 Z2713 116),Z6604,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3670,(R Z7210 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4012 u12 12) u42 42) u106 106),(R Z7505 u82 82),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),(R Z5284 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5996 u68 68),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z2957 121),(R Z6785 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4466 u127 127),Z7808,(R u7 Z335 7)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5431,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2277,Z6210,Z2277,Z2277⟩,⟨Z3324,Z6895,Z3324,Z3324⟩⟩,⟨⟨Z579,(R (R (R Z4828 u12 12) u42 42) u106 106),Z579,Z579⟩,⟨Z1614,Z5582,Z1614,Z1614⟩,⟨(R u121 Z2551 121),(R Z6418 u83 83),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3531,(R (R Z7096 u83 83) u88 88),Z3531,Z3531⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z4978 u78 78) u127 127),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1822,(R (R Z5770 u42 42) u106 106),Z1822,Z1822⟩,⟨Z2769,Z6654,Z2769,Z2769⟩,⟨Z3763,Z7271,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4099 u78 78),(R (R Z7584 u83 83) u88 88),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1197,Z5314,Z1197,Z1197⟩,⟨(R u102 Z2069 102),Z6040,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u57 Z3030 57),(R (R Z6809 u68 68) u83 83),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4570 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5469 u42 42) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2346 u110 110),Z6264,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3373,(R Z6935 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z638,(R Z4869 u12 12),Z638,Z638⟩,⟨(R u1 Z1672 1),(R Z5631 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2630,Z6472,Z2630,Z2630⟩,⟨Z3589,(R Z7127 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5015 u42 42) u78 78) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u116 Z1858 116),(R (R Z5786 u42 42) u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2828,(R (R Z6717 u68 68) u82 82),Z2828,Z2828⟩,⟨Z3818,(R Z7327 u83 83),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z247,Z4264,Z7656,Z247⟩,⟨(R u121 Z1271 121),(R (R Z5342 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),Z6084,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 (R u92 Z3117 92) 116),(R (R Z6834 u68 68) u88 88),(R u116 (R u92 Z3117 92) 116),(R u116 (R u92 Z3117 92) 116)⟩⟩,⟨⟨Z436,Z4654,Z436,Z436⟩,⟨(R u126 Z1541 126),(R (R Z5511 u42 42) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R u111 Z2453 111) u127 127),Z6322,(R (R u111 Z2453 111) u127 127),(R (R u111 Z2453 111) u127 127)⟩,⟨Z3425,Z7005,Z3425,Z3425⟩⟩,⟨⟨(R u46 Z670 46),(R Z4924 u78 78),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1715,(R (R Z5666 u42 42) u106 106),Z1715,Z1715⟩,⟨(R u116 Z2694 116),(R Z6518 u88 88),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3633,Z7163,Z3633,Z3633⟩⟩,⟨⟨Z1044,Z5208,Z1044,Z1044⟩,⟨(R u102 Z1905 102),Z5855,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2855,(R Z6739 u68 68),Z2855,Z2855⟩,⟨Z3859,(R (R Z7400 u82 82) u88 88),Z3859,Z3859⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35842 ok35842)
