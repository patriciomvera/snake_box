import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s32384 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136347495137291) (lf 57349) (lf 57349)) (node (lf 11476967587) (lf 1008906378532012060) (lf 11476967587) (lf 11476967587)) (node (lf 12249124496039062568972) (lf 131948912361544) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16712130743) (lf 7453160227091591118868) (lf 16712130743) (lf 16712130743))) (node (node (lf 6198790635083801870468) (lf 116557561364552) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 90067113590792198824411146) (lf 9371765736944066543656) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1531270608053633044) (lf 1144050653250650214) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3391773) (lf 6272586621870053474326) (lf 3391773) (lf 3391773))) (node (node (lf 14027202705) (lf 1117024657037197323) (lf 14027202705) (lf 14027202705)) (node (lf 169328146415636) (lf 131948912115756) (lf 169328146415636) (lf 169328146415636)) (node (lf 1859747) (lf 7453223270889304653832) (lf 1859747) (lf 1859747)) (node (lf 3391821) (lf 7674638256163890004000) (lf 3391821) (lf 3391821))) (node (node (lf 720660063086346376) (lf 954846689523990552) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15235326147) (lf 981884781170737206) (lf 15235326147) (lf 15235326147)) (node (lf 69826438291535) (lf 7453160222693544607756) (lf 69826438291535) (lf 69826438291535)) (node (lf 3506553) (lf 1071953475720249392) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335429) (lf 1116985075625295912) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 131948912115740) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731143) (lf 1053954470105104460) (lf 7449731143) (lf 7449731143)) (node (lf 2089087) (lf 6051252713483388846100) (lf 2089087) (lf 2089087))) (node (node (lf 80999653353768227677749252) (lf 112157031759883) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532857727317475340) (lf 8265060171711282511912) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1540295949250248726) (lf 14496522344) (lf 1540295949250248726) (lf 1540295949250248726)) (node (lf 3162411) (lf 7453232285785140805654) (lf 3162411) (lf 3162411))) (node (node (lf 7748434236364146507923) (lf 1080947480969052184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 1144030862041055276) (lf 135801968320663) (lf 135801968320663)) (node (lf 61029808136231) (lf 972870987127537672) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 747687705076613156) (lf 3424599) (lf 3424599))) (node (node (lf 981871590588432522) (lf 8855392002071987912728) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14295801989) (lf 9371999931821271629878) (lf 14295801989) (lf 14295801989)) (node (lf 1974385) (lf 6272613637970259607564) (lf 1974385) (lf 1974385)) (node (lf 3539327) (lf 936857581124190278) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4630585349) (lf 139646432804875) (lf 4630585349) (lf 4630585349)) (node (lf 2751782949) (lf 1117015860944044060) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192777) (lf 9371954912317672259668) (lf 62128917192777) (lf 62128917192777)) (node (lf 3350935) (lf 972867689397911572) (lf 3350935) (lf 3350935))) (node (node (lf 1302673) (lf 1117009265149542484) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 9150566937645734903848) (lf 16040468655) (lf 16040468655)) (node (lf 12765696388194831515674) (lf 7305577260705321746440) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326257) (lf 972886381230080022) (lf 3326257) (lf 3326257))) (node (node (lf 2080579607) (lf 819738698689380376) (lf 2080579607) (lf 2080579607)) (node (lf 11585104751532957909018) (lf 1144050653250650156) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925227) (lf 7453376393276635529224) (lf 1925227) (lf 1925227)) (node (lf 3539297) (lf 7453277330577507614758) (lf 3539297) (lf 3539297))) (node (node (lf 2080595991) (lf 1143997876692369432) (lf 2080595991) (lf 2080595991)) (node (lf 44535120437257) (lf 1080980466318344250) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507124760752) (lf 7453232280287582666764) (lf 132507124760752) (lf 132507124760752)) (lf 918817896196046872))) (node (node (node (lf 319495) (lf 1080963973643681803) (lf 319495) (lf 319495)) (node (lf 7046832169) (lf 1008898681950535720) (lf 7046832169) (lf 7046832169)) (node (lf 1080987069898670224) (lf 9371999951612480929882) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3260687) (lf 7453376399873705295892) (lf 3260687) (lf 3260687))) (node (node (lf 3288473613) (lf 1117015862219309152) (lf 3288473613) (lf 3288473613)) (node (lf 11879702697) (lf 918834384642424876) (lf 11879702697) (lf 11879702697)) (node (lf 139653010800798) (lf 5903651732698609958920) (lf 139653010800798) (lf 139653010800798)) (node (lf 3277119) (lf 972867689800564762) (lf 3277119) (lf 3277119))) (node (node (lf 2214797335) (lf 8264961083723387158552) (lf 2214797335) (lf 2214797335)) (node (lf 17114325151) (lf 1144014369366540342) (lf 17114325151) (lf 17114325151)) (node (lf 130857655943338) (lf 7010429357724455305228) (lf 130857655943338) (lf 130857655943338)) (node (lf 3375473) (lf 1071947978162110502) (lf 3375473) (lf 3375473))) (node (node (lf 10625756950164884652048) (lf 1053934678895296540) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 129207314784459) (lf 1144050653250650170) (lf 129207314784459) (lf 129207314784459)) (node (lf 1859795) (lf 7453376395475658784780) (lf 1859795) (lf 1859795)) (lf 1143997877564981272)))) (node (node (node (node (lf 548869) (lf 819747500218302504) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 1144014369366392860) (lf 12013854883) (lf 12013854883)) (node (lf 112713566560397) (lf 1117021358502264904) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147497) (lf 6051225691885624573972) (lf 8121147497) (lf 8121147497))) (node (node (lf 756688309946753158) (lf 6845693963) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1053937981793255562) (lf 1116985074618155048) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 119311307530389) (lf 9372063014101892137072) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178785) (lf 7674566193072293806102) (lf 3178785) (lf 3178785))) (node (node (lf 1812111379) (lf 1144050654123114616) (lf 1812111379) (lf 1812111379)) (node (lf 4228309015) (lf 981896874993221676) (lf 4228309015) (lf 4228309015)) (node (lf 1851588) (lf 6494001586253917896712) (lf 1851588) (lf 1851588)) (node (lf 3178833) (lf 7674737335355692335136) (lf 3178833) (lf 3178833))) (node (node (lf 972865490711134344) (lf 1080947480969412632) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 14161633475) (lf 9371927874227233570870) (lf 14161633475) (lf 14161633475)) (node (lf 132507192090831) (lf 6125012663782550487052) (lf 132507192090831) (lf 132507192090831)) (node (lf 3391869) (lf 891817186803892286) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1597575) (lf 100064886702124) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 981901273039798300) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16040730831) (lf 8855491109851092566092) (lf 16040730831) (lf 16040730831)) (node (lf 14093884496544902529086) (lf 7010483405318030360596) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 918813498284261508) (lf 1117004865827602443) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288719399) (lf 9150503887250951602216) (lf 3288719399) (lf 3288719399)) (node (lf 136904298930329) (lf 6051162634893771505672) (lf 136904298930329) (lf 136904298930329)) (node (lf 3309867) (lf 6494019608349008805910) (lf 3309867) (lf 3309867))) (node (node (lf 5704458261) (lf 6715371531134182948888) (lf 5704458261) (lf 5704458261)) (node (lf 1107986125593821334) (lf 123152148201516) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 108203214782563847118569510) (lf 7453277314084833198088) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3391835) (lf 765702103586127908) (lf 3391835) (lf 3391835))) (node (node (lf 18143888236565) (lf 981868288496320536) (lf 18143888236565) (lf 18143888236565)) (node (lf 113263053914246) (lf 112155286896698) (lf 113263053914246) (lf 113263053914246)) (node (lf 62129856716849) (lf 7305631306099873546252) (lf 62129856716849) (lf 62129856716849)) (node (lf 83572212072472) (lf 1071965570348154950) (lf 83572212072472) (lf 83572212072472)))) (node (node (node (lf 10000343173) (lf 100064618414134) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663433) (lf 139646433280028) (lf 26940786663433) (lf 26940786663433)) (node (lf 101553901350691461298487312) (lf 8855491114249139077204) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3227913) (lf 8781397857995132813332) (lf 3227913) (lf 3227913))) (node (node (lf 1433739) (lf 119856096395354) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 9371954888128416448552) (lf 12819226791) (lf 12819226791)) (node (lf 120410617757850) (lf 666607518621007880) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522869) (lf 936831192845123606) (lf 3522869) (lf 3522869))) (node (node (lf 100615985504407) (lf 954846689523761176) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564735) (lf 100062403706934) (lf 1564735) (lf 1564735)) (node (lf 58830516477995) (lf 7674755336560062316552) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457383) (lf 7305766428382346068006) (lf 3457383) (lf 3457383))) (node (node (lf 10805829783) (lf 9150666008041444212760) (lf 10805829783) (lf 10805829783)) (node (lf 12101424440460528091144) (lf 1053962166686400570) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 974931) (lf 7010528436916257636364) (lf 974931) (lf 974931)) (lf 981868290979348504))) (node (node (node (lf 1368199) (lf 116553870163979) (lf 1368199) (lf 1368199)) (node (lf 92919941079177) (lf 1116985074618040360) (lf 92919941079177) (lf 92919941079177)) (node (lf 6107603027) (lf 1117015860944093280) (lf 6107603027) (lf 6107603027)) (node (lf 3195157) (lf 8781541973183208931348) (lf 3195157) (lf 3195157))) (node (node (lf 3288604689) (lf 131948912361483) (lf 3288604689) (lf 3288604689)) (node (lf 16174686377) (lf 100062403674156) (lf 16174686377) (lf 16174686377)) (node (lf 23623114784) (lf 7305604282303086018568) (lf 23623114784) (lf 23623114784)) (node (lf 3227973) (lf 972870988335497242) (lf 3227973) (lf 3227973))) (node (node (lf 1677893641) (lf 9150404799263056248856) (lf 1677893641) (lf 1677893641)) (node (lf 1564849) (lf 8633995060882726027318) (lf 1564849) (lf 1564849)) (node (lf 7315742797) (lf 7674512144379207122956) (lf 7315742797) (lf 7315742797)) (node (lf 3506545) (lf 7305766430581369323562) (lf 3506545) (lf 3506545))) (node (node (lf 123705863954585) (lf 100059182366748) (lf 123705863954585) (lf 123705863954585)) (node (lf 8634004080183119200394) (lf 1144026463994478664) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023543) (lf 8781541968785162420236) (lf 2023543) (lf 2023543)) (lf 100059182235659)))) (node (node (node (node (lf 548875) (lf 1008898684568207400) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 128649974464540) (lf 1351717) (lf 1351717)) (node (lf 112713499443340) (lf 1144050653250650184) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712122584) (lf 7010456383720266088468) (lf 16712122584) (lf 16712122584))) (node (node (lf 352267) (lf 131948912115723) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 981877083783888936) (lf 26941055131661) (lf 26941055131661)) (node (lf 118761551708308) (lf 76974069186572) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293473) (lf 6272631657866327261206) (lf 3293473) (lf 3293473))) (node (node (lf 10403094675) (lf 83566776254488) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 1080976068271767596) (lf 34638307581975) (lf 34638307581975)) (node (lf 1605796) (lf 7674593206973476683784) (lf 1605796) (lf 1605796)) (node (lf 3375445) (lf 972891879459389472) (lf 3375445) (lf 3375445))) (node (node (lf 32437539397651) (lf 8265060162915189489688) (lf 32437539397651) (lf 32437539397651)) (node (lf 46734412161093) (lf 9150593966940080570422) (lf 46734412161093) (lf 46734412161093)) (node (lf 140203773485263) (lf 7231817308207136849932) (lf 140203773485263) (lf 140203773485263)) (node (lf 3506557) (lf 7674737355146901635140) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1335443) (lf 6845464587) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 1117009263874179100) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695943) (lf 981901273845153876) (lf 1695943) (lf 1695943)) (node (lf 17114718399) (lf 7674566191972782178324) (lf 17114718399) (lf 17114718399))) (node (node (lf 385041) (lf 981901276328181844) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 954855486825070632) (lf 4228243499) (lf 4228243499)) (node (lf 136354006204568) (lf 7305541231908302716936) (lf 136354006204568) (lf 136354006204568)) (node (lf 3440941) (lf 7453340372176197894166) (lf 3440941) (lf 3440941))) (node (node (lf 117108257235077) (lf 7822176175558769311768) (lf 117108257235077) (lf 117108257235077)) (node (lf 450585) (lf 128649974825004) (lf 450585) (lf 450585)) (node (lf 66527500755017) (lf 7305766411889671651336) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539291) (lf 792723701350400036) (lf 3539291) (lf 3539291))) (node (node (lf 1279039888305635348) (lf 1008889886260592664) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 113263053914246) (lf 128649974579258) (lf 113263053914246) (lf 113263053914246)) (node (lf 13577312605488510992432) (lf 720652913172807692) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 83572212203544) (lf 130856380121192) (lf 83572212203544) (lf 83572212203544)))) (node (node (node (lf 11074117765) (lf 981884780365135883) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241161) (lf 1144046255204073500) (lf 57727112241161) (lf 57727112241161)) (node (lf 132506252353743) (lf 9372026969911710318676) (lf 132506252353743) (lf 132506252353743)) (node (lf 3178765) (lf 7674611227969055965204) (lf 3178765) (lf 3178765))) (node (node (lf 1695879) (lf 1117012563684425818) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 8855491090059883266088) (lf 1450033) (lf 1450033)) (node (lf 17114603727) (lf 6272568599774962565128) (lf 17114603727) (lf 17114603727)) (node (lf 3359035) (lf 6493974574551758274586) (lf 3359035) (lf 3359035))) (node (node (lf 819738705199775878) (lf 1053925882802307096) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11732696719070832541726) (lf 918834384642572342) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 109412288167125515646877738) (lf 1071931485487693832) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3441003) (lf 7674728331454972461094) (lf 3441003) (lf 3441003))) (node (node (lf 12819095707) (lf 819747494782369820) (lf 12819095707) (lf 12819095707)) (node (lf 99739700883462732043010058) (lf 1053965465221333050) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007667) (lf 972870987395973132) (lf 1007667) (lf 1007667)) (lf 1053925885017407512))) (node (node (node (lf 40134926082057) (lf 6845579275) (lf 40134926082057) (lf 40134926082057)) (node (lf 96768366002340) (lf 7527091329569755938856) (lf 96768366002340) (lf 96768366002340)) (node (lf 14295916739) (lf 9371999954911015813216) (lf 14295916739) (lf 14295916739)) (node (lf 3277079) (lf 936830093333495828) (lf 3277079) (lf 3277079))) (node (node (lf 10805715085) (lf 136348770959462) (lf 10805715085) (lf 10805715085)) (node (lf 450611) (lf 1144014369366392876) (lf 450611) (lf 450611)) (node (lf 15101272225) (lf 7305631303900850290696) (lf 15101272225) (lf 15101272225)) (node (lf 3342663) (lf 882790196339834906) (lf 3342663) (lf 3342663))) (node (node (lf 119307280507029) (lf 981868287690752024) (lf 119307280507029) (lf 119307280507029)) (node (lf 12752126112) (lf 8043735279319965663286) (lf 12752126112) (lf 12752126112)) (node (lf 7315497005) (lf 5682272791614206427148) (lf 7315497005) (lf 7315497005)) (node (lf 3473779) (lf 972886382572257322) (lf 3473779) (lf 3473779))) (node (node (lf 15100813465) (lf 123151745122332) (lf 15100813465) (lf 15100813465)) (node (lf 1679437) (lf 1080980466318344264) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 118756651892748) (lf 8121147447) (lf 8121147447)) (lf 9328721948)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053934681110429736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342749859) (lf 112155286896668) (lf 11342749859) (lf 11342749859)) (node (lf 5436465223) (lf 8634058123372137234508) (lf 5436465223) (lf 5436465223)) (node (lf 1007707) (lf 7674539170375017906196) (lf 1007707) (lf 1007707))) (node (node (lf 1400971) (lf 136347495497739) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 1080956277062434856) (lf 26941055082509) (lf 26941055082509)) (node (lf 5570617367) (lf 118760544362566) (lf 5570617367) (lf 5570617367)) (node (lf 3227943) (lf 7674584207470803320854) (lf 3227943) (lf 3227943))) (node (node (lf 12013723795) (lf 981868287690506264) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 116555078336556) (lf 100617327796375) (lf 100617327796375)) (node (lf 61029942616135) (lf 6494019600652427411464) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490133) (lf 6494001601647080685604) (lf 3490133) (lf 3490133))) (node (node (lf 85232590831888008332066826) (lf 9150503878454858579992) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14295802051) (lf 1116992771199909942) (lf 14295802051) (lf 14295802051)) (node (lf 1080995317913600174) (lf 972862191302819852) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3408255) (lf 936856481612562500) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1089541) (lf 131950724382764) (lf 1089541) (lf 1089541)) (node (lf 819750800968704134) (lf 1144034160575987740) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 53331750412361) (lf 1008922871609426004) (lf 53331750412361) (lf 53331750412361)) (node (lf 3195139) (lf 6493992585651732906004) (lf 3195139) (lf 3195139))) (node (node (lf 647215) (lf 1053958868151468043) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 9371900844932887904296) (lf 7449600047) (lf 7449600047)) (node (lf 50033349713947) (lf 5682263782215928414216) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211569) (lf 7453367393773962166294) (lf 3211569) (lf 3211569))) (node (node (lf 954846693886673028) (lf 8633832914803465977880) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 991257) (lf 1117021358502264876) (lf 991257) (lf 991257)) (node (lf 66528037642281) (lf 7453367386077380771848) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440993) (lf 1071946878650482724) (lf 3440993) (lf 3440993))) (node (node (lf 1302559) (lf 9371954879332323426328) (lf 1302559) (lf 1302559)) (node (lf 57729796874311) (lf 1053954470104891450) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507191877809) (lf 972867688861040652) (lf 132507191877809) (lf 132507191877809)) (lf 83566776221707))) (node (node (node (lf 13221798021) (lf 1053942375476805643) (lf 13221798021) (lf 13221798021)) (node (lf 2751766537) (lf 92363808931880) (lf 2751766537) (lf 2751766537)) (node (lf 132506252353681) (lf 9150593986731289870426) (lf 132506252353681) (lf 132506252353681)) (node (lf 3293453) (lf 7674638249566820237332) (lf 3293453) (lf 3293453))) (node (node (lf 7600842271574581133446) (lf 123154631278688) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62125695639569) (lf 9372026945722454507560) (lf 62125695639569) (lf 62125695639569)) (node (lf 139653010899150) (lf 7674521149379438624776) (lf 139653010899150) (lf 139653010899150)) (node (lf 3506491) (lf 7453205266386399789082) (lf 3506491) (lf 3506491))) (node (node (lf 18143619768341) (lf 819738698957897752) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819292335) (lf 100062403821622) (lf 12819292335) (lf 12819292335)) (node (lf 131407411765419) (lf 6051198665889813790732) (lf 131407411765419) (lf 131407411765419)) (node (lf 3162479) (lf 972891879862042662) (lf 3162479) (lf 3162479))) (node (node (lf 1564831) (lf 954855485616750620) (lf 1564831) (lf 1564831)) (node (lf 120410416455883) (lf 1080992560946430010) (lf 120410416455883) (lf 120410416455883)) (node (lf 13651140118577370775602) (lf 792710507210866700) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 1116976279532273688))) (node (node (node (lf 79791760605869319544422404) (lf 136347495383051) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 96768365985928) (lf 819747498003709992) (lf 96768365985928) (lf 96768365985928)) (node (lf 981901281160872082) (lf 1080992560946430054) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3244315) (lf 1071938082557460500) (lf 3244315) (lf 3244315))) (node (node (lf 11879456905) (lf 1117021358502264843) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 116553870278700) (lf 12282388627) (lf 12282388627)) (node (lf 1859683) (lf 6125057697579801018376) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 8781541976481743814682) (lf 3195211) (lf 3195211))) (node (node (lf 88520954912905) (lf 1080947480969297944) (lf 88520954912905) (lf 88520954912905)) (node (lf 5033746499) (lf 8855392018564662329398) (lf 5033746499) (lf 5033746499)) (node (lf 69826572574823) (lf 6493929530858903093260) (lf 69826572574823) (lf 69826572574823)) (node (lf 3408249) (lf 118758665158698) (lf 3408249) (lf 3408249))) (node (node (lf 2617548835) (lf 100060390408220) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 1080987063388209224) (lf 44535388872717) (lf 44535388872717)) (node (lf 974951) (lf 6124994653782087483412) (lf 974951) (lf 974951)) (lf 123154631229468))))) (node (node (node (node (node (lf 90117) (lf 136348770959388) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 100062403674140) (lf 12013838499) (lf 12013838499)) (node (lf 12249124497688531337228) (lf 136347495743560) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17114783927) (lf 7674521155976508391444) (lf 17114783927) (lf 17114783927))) (node (node (lf 684626317392527492) (lf 119856096297032) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884478223274941366282) (lf 1008898681950650408) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1531270608053633044) (lf 9150666053121420951658) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3440925) (lf 6493947550754970746902) (lf 3440925) (lf 3440925))) (node (node (lf 7674638256168252833928) (lf 1117024658312331376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499191) (lf 136347495497772) (lf 1499191) (lf 1499191)) (node (lf 15772442819) (lf 972867688592605192) (lf 15772442819) (lf 15772442819)) (node (lf 3440973) (lf 8781442900588476366880) (lf 3440973) (lf 3440973))) (node (node (lf 7969714099905612644488) (lf 1008889885857742872) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 13624729795) (lf 8634058111277509328950) (lf 13624729795) (lf 13624729795)) (node (lf 69826438291503) (lf 7674521151578461880332) (lf 69826438291503) (lf 69826438291503)) (node (lf 3187075) (lf 7674728344649111994430) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597573) (lf 1116985075893731368) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 136347495497756) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027448523) (lf 1080976068271980620) (lf 14027448523) (lf 14027448523)) (node (lf 1720444884832141422) (lf 6125039689778361270292) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 81000833945388945089052676) (lf 1053954472319729740) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532859376786243596) (lf 918826689806041128) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 136904298930389) (lf 5460866824533992112136) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195179) (lf 972868789043773462) (lf 3195179) (lf 3195179))) (node (node (lf 1220629) (lf 1116976278524887064) (lf 1220629) (lf 1220629)) (node (lf 855784546461073558) (lf 119853613269036) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 108203214782563847118798918) (lf 765686710423339016) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473751) (lf 7453250307880231714852) (lf 3473751) (lf 3473751))) (node (node (lf 119857371897994) (lf 9150539907251877609496) (lf 119857371897994) (lf 119857371897994)) (node (lf 954875284410613892) (lf 9150666024534118629430) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129856946257) (lf 6493974566855176880140) (lf 62129856946257) (lf 62129856946257)) (node (lf 136348770959367) (lf 8781587036667273412678) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1409392645) (lf 139647305891884) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 1144037459110920220) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750363153) (lf 1080980466318491732) (lf 53331750363153) (lf 53331750363153)) (node (lf 3482023) (lf 8781388850795878055956) (lf 3482023) (lf 3482023))) (node (node (lf 1433745) (lf 1144030862041055243) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 1008898682353614888) (lf 11745452199) (lf 11745452199)) (node (lf 14698569931) (lf 7453151213295266594824) (lf 14698569931) (lf 14698569931)) (node (lf 3375413) (lf 891795196571336726) (lf 3375413) (lf 3375413))) (node (node (lf 3691192343) (lf 83566776385560) (lf 3691192343) (lf 3691192343)) (node (lf 11585104751532957843482) (lf 100060390441014) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 61030211084363) (lf 7674737322161552801800) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359079) (lf 972874287675736102) (lf 3359079) (lf 3359079))) (node (node (lf 4228112411) (lf 8855491081263790243864) (lf 4228112411) (lf 4228112411)) (node (lf 57729259970569) (lf 1117009263874179130) (lf 57729259970569) (lf 57729259970569)) (node (lf 16174940336) (lf 972868788372684812) (lf 16174940336) (lf 16174940336)) (lf 954846692946640920))) (node (node (node (lf 581639) (lf 1116992772206690358) (lf 581639) (lf 581639)) (node (lf 57727649128457) (lf 92365822197800) (lf 57727649128457) (lf 57727649128457)) (node (lf 1080987069898653840) (lf 9150666044325327929434) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3293455) (lf 7674737328758622568468) (lf 3293455) (lf 3293455))) (node (node (lf 2214731785) (lf 1144037459715145824) (lf 2214731785) (lf 2214731785)) (node (lf 132503030849705) (lf 954863182198259756) (lf 132503030849705) (lf 132503030849705)) (node (lf 139652608147614) (lf 6051225685288554807304) (lf 139652608147614) (lf 139652608147614)) (node (lf 3309887) (lf 7305658335394219212826) (lf 3309887) (lf 3309887))) (node (node (lf 1677910025) (lf 819738701910687768) (lf 1677910025) (lf 1677910025)) (node (lf 140200551833775) (lf 8043699250522946633782) (lf 140200551833775) (lf 140200551833775)) (node (lf 129207784521898) (lf 7231790286609372577804) (lf 129207784521898) (lf 129207784521898)) (node (lf 3408241) (lf 972874287944171562) (lf 3408241) (lf 3408241))) (node (node (lf 10625756950164884619280) (lf 1080956277062172700) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 129207314800843) (lf 112157031759944) (lf 129207314800843) (lf 129207314800843)) (node (lf 1859763) (lf 7674737324360576057356) (lf 1859763) (lf 1859763)) (lf 92368305192988)))) (node (node (node (node (lf 155655) (lf 819747494782369803) (lf 155655) (lf 155655)) (node (lf 15235080355) (lf 116553870163996) (lf 15235080355) (lf 15235080355)) (node (lf 114912724033677) (lf 1144042956669141064) (lf 114912724033677) (lf 114912724033677)) (node (lf 206716307161192) (lf 6125012668180596998164) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1138699) (lf 9328967752) (lf 1138699) (lf 1138699)) (node (lf 128654538793098) (lf 1144006672785031208) (lf 128654538793098) (lf 128654538793098)) (node (lf 117112149942421) (lf 118756383612936) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211553) (lf 972865490508840982) (lf 3211553) (lf 3211553))) (node (node (lf 1812127763) (lf 756688302966538264) (lf 1812127763) (lf 1812127763)) (node (lf 7986470967) (lf 1008918473160097836) (lf 7986470967) (lf 7986470967)) (node (lf 1851556) (lf 7010510420318724866056) (lf 1851556) (lf 1851556)) (node (lf 3244369) (lf 972886381901168672) (lf 3244369) (lf 3244369))) (node (node (lf 972865490711117960) (lf 1116976278525247512) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 15235375299) (lf 1008906378935009334) (lf 15235375299) (lf 15235375299)) (node (lf 132507192090799) (lf 6272586616372495335436) (lf 132507192090799) (lf 132507192090799)) (node (lf 3416479) (lf 936853183077679166) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204363) (lf 3892674571) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 1008922871206674460) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198023) (lf 9150639015030982262860) (lf 13893198023) (lf 13893198023)) (node (lf 17114783983) (lf 7231844334202947633172) (lf 17114783983) (lf 17114783983))) (node (node (lf 112159850864778) (lf 1117004867103031372) (lf 112159850864778) (lf 112159850864778)) (node (lf 4228259887) (lf 9371864816135868874792) (lf 4228259887) (lf 4228259887)) (node (lf 136354476007636) (lf 6272523563778688778248) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326251) (lf 7010528442413815775254) (lf 3326251) (lf 3326251))) (node (node (lf 5704491029) (lf 756688304174596120) (lf 5704491029) (lf 5704491029)) (node (lf 1107989974220062870) (lf 1053965465221333036) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66528037642343) (lf 972874285662470152) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440987) (lf 8781415881189735350308) (lf 3440987) (lf 3440987))) (node (node (lf 18143888236557) (lf 8855419023669752184856) (lf 18143888236557) (lf 18143888236557)) (node (lf 113263053914246) (lf 119852807815226) (lf 113263053914246) (lf 113263053914246)) (node (lf 62129722695761) (lf 7453205258689818394636) (lf 62129722695761) (lf 62129722695761)) (node (lf 756688309341978648) (lf 972891882277961802) (lf 756688309341978648) (lf 756688309341978648)))) (node (node (node (lf 11074084997) (lf 100064886849590) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128487) (lf 1080992560946429980) (lf 57727649128487) (lf 57727649128487)) (node (lf 101553901350691461298454544) (lf 9150639019429028773972) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3260681) (lf 6494019607249497178132) (lf 3260681) (lf 3260681))) (node (node (lf 1695883) (lf 1053962168901124186) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 1080956277062680616) (lf 16040452263) (lf 16040452263)) (node (lf 15101288655) (lf 5682272789415183171592) (lf 15101288655) (lf 15101288655)) (node (lf 3227961) (lf 6051252716781923729434) (lf 3227961) (lf 3227961))) (node (node (lf 100615985488019) (lf 981868287690637336) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638576148511) (lf 1053942375476838454) (lf 34638576148511) (lf 34638576148511)) (node (lf 109412288176133265261609034) (lf 972891877848776712) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3309929) (lf 7453340380972290916390) (lf 3309929) (lf 3309929))) (node (node (lf 12819112095) (lf 9372026936926361485336) (lf 12819112095) (lf 12819112095)) (node (lf 12101532530700077023240) (lf 1117012562409111610) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 974899) (lf 7305676342096147333132) (lf 974899) (lf 974899)) (lf 1008889885857349643))) (node (node (node (lf 1630343) (lf 116557561364538) (lf 1630343) (lf 1630343)) (node (lf 97318121824393) (lf 1144006672784916520) (lf 97318121824393) (lf 97318121824393)) (node (lf 5704933395) (lf 1144037459110969440) (lf 5704933395) (lf 5704933395)) (node (lf 3227925) (lf 7674755343157132083220) (lf 3227925) (lf 3227925))) (node (node (lf 5436088337) (lf 131950724382822) (lf 5436088337) (lf 5436088337)) (node (lf 132503030800529) (lf 1053942375476805676) (lf 132503030800529) (lf 132503030800529)) (node (lf 193520556703776) (lf 7674539163777948139528) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162439) (lf 972874286870429722) (lf 3162439) (lf 3162439))) (node (node (lf 2214797321) (lf 9371765728147973521432) (lf 2214797321) (lf 2214797321)) (node (lf 1564833) (lf 8855355989767643299894) (lf 1564833) (lf 1564833)) (node (lf 7315742765) (lf 972858892767887372) (lf 7315742765) (lf 7315742765)) (node (lf 3359091) (lf 8781505956480817807402) (lf 3359091) (lf 3359091))) (node (node (lf 15100813471) (lf 4832198684) (lf 15100813471) (lf 15100813471)) (node (lf 8634058124478226456714) (lf 1008922871206674504) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8523817079) (lf 909804097522712588) (lf 8523817079) (lf 8523817079)) (lf 100064886702108)))) (node (node (node (node (lf 286739) (lf 1008898684836642856) (lf 286739) (lf 286739)) (node (lf 3020202019) (lf 131948912001052) (lf 3020202019) (lf 3020202019)) (node (lf 114362968211596) (lf 8634031101774372962380) (lf 114362968211596) (lf 114362968211596)) (node (lf 2040024) (lf 7231817312605183361044) (lf 2040024) (lf 2040024))) (node (node (lf 614411) (lf 131950724382792) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 1008898681950765096) (lf 24741897609229) (lf 24741897609229)) (node (lf 972894631594852500) (lf 118757188919316) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326241) (lf 6493992586751244533782) (lf 3326241) (lf 3326241))) (node (node (lf 12013707411) (lf 83567715778584) (lf 12013707411) (lf 12013707411)) (node (lf 65425170161703) (lf 1117004865827602476) (lf 65425170161703) (lf 65425170161703)) (node (lf 61029942616163) (lf 972868788104249352) (lf 61029942616163) (lf 61029942616163)) (node (lf 3391829) (lf 936836690403262496) (lf 3391829) (lf 3391829))) (node (node (lf 50031738724379) (lf 918817893713018904) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953832472922519257092) (lf 9371954895824997842998) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 140203773485231) (lf 7305604284502109274124) (lf 140203773485231) (lf 140203773485231)) (node (lf 3539325) (lf 972886384317087812) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1597587) (lf 9328967724) (lf 1597587) (lf 1597587)) (node (lf 6715398561535624495238) (lf 1144030862041055260) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16040714439) (lf 8855419056655101018196) (lf 16040714439) (lf 16040714439)) (node (lf 140204243271870) (lf 972865490374623252) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 647185) (lf 1008922874092453972) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 8634031081983163662376) (lf 7449468971) (lf 7449468971)) (node (lf 136354476007576) (lf 7453115184498247565320) (lf 136354476007576) (lf 136354476007576)) (node (lf 3457325) (lf 855766399552307222) (lf 3457325) (lf 3457325))) (node (node (lf 83572884127876) (lf 8043537104443686584344) (lf 83572884127876) (lf 83572884127876)) (node (lf 991287) (lf 131948912361516) (lf 991287) (lf 991287)) (node (lf 66527500754985) (lf 7674701293364533772296) (lf 66527500754985) (lf 66527500754985)) (node (lf 3318163) (lf 7674728330355460833316) (lf 3318163) (lf 3318163))) (node (node (lf 1279039888305635340) (lf 8634085116382599184408) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 44535120453701) (lf 131948912115770) (lf 44535120453701) (lf 44535120453701)) (node (lf 13577312605488510795824) (lf 6272631652368769122316) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 819738704125280280))) (node (node (node (lf 13221601413) (lf 981884783653765174) (lf 13221601413) (lf 13221601413)) (node (lf 3288670245) (lf 1144050653250650140) (lf 3288670245) (lf 3288670245)) (node (lf 132506252353741) (lf 9372062998708729348180) (lf 132506252353741) (lf 132506252353741)) (node (lf 3195149) (lf 972870987932844052) (lf 3195149) (lf 3195149))) (node (node (lf 1433759) (lf 1144034161448697946) (lf 1433759) (lf 1433759)) (node (lf 26941055115281) (lf 9150638995239772962856) (lf 26941055115281) (lf 26941055115281)) (node (lf 17114603679) (lf 6493929528659879837704) (lf 17114603679) (lf 17114603679)) (node (lf 3391803) (lf 7010483408616565243930) (lf 3391803) (lf 3391803))) (node (node (lf 819742003801809030) (lf 1080947480969183256) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11732696719070832476190) (lf 954863182198407222) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 109412288176132714901618730) (lf 5534689831825006821388) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3457387) (lf 7674737338654227218470) (lf 3457387) (lf 3457387))) (node (node (lf 1302683) (lf 92362869375004) (lf 1302683) (lf 1302683)) (node (lf 99740291179273090748661770) (lf 1117015860944044090) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811091) (lf 765688909446594572) (lf 811091) (lf 811091)) (lf 1080947482513244184))) (node (node (node (lf 79790579942186610048679940) (lf 128649974464523) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 792726454291169416) (lf 7822239234749645635624) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14295916691) (lf 9150666047623862812768) (lf 14295916691) (lf 14295916691)) (node (lf 3293463) (lf 8781587009179482718228) (lf 3293463) (lf 3293463))) (node (node (lf 11879456909) (lf 139646433280011) (lf 11879456909) (lf 11879456909)) (node (lf 483379) (lf 128649974464556) (lf 483379) (lf 483379)) (node (lf 15101206689) (lf 7674566185375712411656) (lf 15101206689) (lf 15101206689)) (node (lf 3408201) (lf 7674737332057157451802) (lf 3408201) (lf 3408201))) (node (node (lf 88520954929289) (lf 1008889885857628184) (lf 88520954929289) (lf 88520954929289)) (node (lf 1597507) (lf 8265096208204882935862) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 6051207673089068548108) (lf 1957999) (lf 1957999)) (node (lf 3506547) (lf 8781541985277836836906) (lf 3506547) (lf 3506547))) (node (node (lf 15100813457) (lf 6845464604) (lf 15100813457) (lf 15100813457)) (node (lf 44535388921925) (lf 1117009263874179144) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800679) (lf 1071933684510949388) (lf 8523800679) (lf 8523800679)) (lf 116557292929052)))) (node (node (node (node (lf 1106053) (lf 1080956277062172679) (lf 1106053) (lf 1106053)) (node (lf 11342749829) (lf 116553870278684) (lf 11342749829) (lf 11342749829)) (node (lf 7449747535) (lf 8855419052257054507084) (lf 7449747535) (lf 7449747535)) (node (lf 1007675) (lf 972862191839690772) (lf 1007675) (lf 1007675))) (node (node (lf 1663115) (lf 136348770959432) (lf 1663115) (lf 1663115)) (node (lf 59926672416781) (lf 1116985074618269736) (lf 59926672416781) (lf 59926672416781)) (node (lf 7986536471) (lf 108859906392134) (lf 7986536471) (lf 7986536471)) (node (lf 3260711) (lf 738672809240461334) (lf 3260711) (lf 3260711))) (node (node (lf 14161207443) (lf 1008889885857382424) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 1053958868151468076) (lf 105015642742935) (lf 105015642742935)) (node (lf 61029942616103) (lf 7010528434717234380808) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539285) (lf 7010510435711887654948) (lf 3539285) (lf 3539285))) (node (node (lf 85232590957989897410068490) (lf 9371864807339775852568) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14295867589) (lf 1144014369366786102) (lf 14295867589) (lf 14295867589)) (node (lf 9372026984762365821102) (lf 8781343810401557757964) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3441023) (lf 118760409989188) (lf 3441023) (lf 3441023)))) (node (node (node (lf 872488965) (lf 136347495268359) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 123152148201500) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 53331750395977) (lf 8634085149367948017748) (lf 53331750395977) (lf 53331750395977)) (node (lf 3252619) (lf 7231862348601457147924) (lf 3252619) (lf 3252619))) (node (node (lf 81605370723245044590002182) (lf 1053958870366240852) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 8265123222106065813544) (lf 11879702699) (lf 11879702699)) (node (lf 1558312547387064394) (lf 5903624711100845686792) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3244337) (lf 7674728322658879438870) (lf 3244337) (lf 3244337))) (node (node (lf 116558232961156) (lf 8855193843688383250456) (lf 116558232961156) (lf 116558232961156)) (node (lf 1405189058061467672) (lf 1144042956669141036) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 62129453998121) (lf 7674728314962298044424) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473761) (lf 6494019617145101828134) (lf 3473761) (lf 3473761))) (node (node (lf 2214846491) (lf 1053925882802782232) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453641) (lf 1117004865827602490) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175186128) (lf 738667311682322444) (lf 16175186128) (lf 16175186128)) (lf 83572212318232))) (node (node (node (lf 7231862348606289805445) (lf 1053942377691824182) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046766629) (lf 918826688060948520) (lf 7046766629) (lf 7046766629)) (node (lf 1080987069898670284) (lf 1080983764853375066) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3162383) (lf 972874286467776532) (lf 3162383) (lf 3162383))) (node (node (lf 1187857) (lf 1053965465221333003) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 9372062974519473537064) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123159933730974) (lf 972859992011096072) (lf 123159933730974) (lf 123159933730974)) (node (lf 3522875) (lf 7674566195271317061658) (lf 3522875) (lf 3522875))) (node (node (lf 13745439023113) (lf 819738699897421848) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292319) (lf 1053942375476953142) (lf 12819292319) (lf 12819292319)) (node (lf 129207851638955) (lf 6124985642184786214924) (lf 129207851638955) (lf 129207851638955)) (node (lf 3285391) (lf 936839988938145830) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 981877083783626780) (lf 1318945) (lf 1318945)) (node (lf 129206509478091) (lf 1117021358502264890) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023651) (lf 7305793435686459179020) (lf 2023651) (lf 2023651)) (lf 1116976278524854283))) (node (node (node (lf 79791760605869320014209030) (lf 136348770959418) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1400875) (lf 8633895973994342301736) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 1117021358502264934) (lf 1744981) (lf 1744981)) (node (lf 3277083) (lf 5903651740395191353366) (lf 3277083) (lf 3277083))) (node (node (lf 14026940553) (lf 1117021359777448042) (lf 14026940553) (lf 14026940553)) (node (lf 100067571941522) (lf 123151745351724) (lf 100067571941522) (lf 100067571941522)) (node (lf 7181492323) (lf 6272631650169745866760) (lf 7181492323) (lf 7181492323)) (node (lf 3244363) (lf 8781559990880253329434) (lf 3244363) (lf 3244363))) (node (node (lf 119307817394325) (lf 1116976278525132824) (lf 119307817394325) (lf 119307817394325)) (node (lf 13356277955) (lf 9150539923744552026166) (lf 13356277955) (lf 13356277955)) (node (lf 69826572574799) (lf 7010438364923710062604) (lf 69826572574799) (lf 69826572574799)) (node (lf 3424633) (lf 7674728336952530599984) (lf 3424633) (lf 3424633))) (node (node (lf 2885984291) (lf 918834384642424860) (lf 2885984291) (lf 2885984291)) (node (lf 12249124497688531386436) (lf 1117015860944044104) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7986798647) (lf 6272568606372032331796) (lf 7986798647) (lf 7986798647)) (lf 6845333515))))) (node (node (node (node (node (lf 155653) (lf 139647305891868) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 1080963973643681820) (lf 15235063971) (lf 15235063971)) (node (lf 114912724082885) (lf 139646433280072) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654621749430) (lf 972859992816402452) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 756683911430455428) (lf 123154631229512) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884532267569981440010) (lf 92365822312488) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 186922681532436) (lf 9372026982006338224234) (lf 186922681532436) (lf 186922681532436)) (node (lf 3490077) (lf 7010456384819777716246) (lf 3490077) (lf 3490077))) (node (node (lf 1204243) (lf 1144046255204073483) (lf 1204243) (lf 1204243)) (node (lf 4228309043) (lf 139646433034284) (lf 4228309043) (lf 4228309043)) (node (lf 15772442787) (lf 738665112659066888) (lf 15772442787) (lf 15772442787)) (node (lf 3457357) (lf 7674728328156437577760) (lf 3457357) (lf 3457357))) (node (node (lf 972865490711134356) (lf 83569729404952) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 14161600707) (lf 8855419040162426601526) (lf 14161600707) (lf 14161600707)) (node (lf 110620845065368920025317422) (lf 8781325796003048243212) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3219847) (lf 882809987549134910) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204359) (lf 1144006673658003496) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 139646433034268) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448519) (lf 1117004865827815500) (lf 14027448519) (lf 14027448519)) (node (lf 14093884496544902529086) (lf 6272613642368306118676) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 81000834017446539126980612) (lf 1080976070084001868) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 8633995053186144632872) (lf 1433647) (lf 1433647)) (node (lf 123709622493337) (lf 5682227753418909384712) (lf 123709622493337) (lf 123709622493337)) (node (lf 3244331) (lf 747680008495218710) (lf 3244331) (lf 3244331))) (node (node (lf 1946361877) (lf 1143997876691763224) (lf 1946361877) (lf 1946361877)) (node (lf 1107989974220161190) (lf 1053962166686400556) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 108203214782563847118798886) (lf 8781415865796572561416) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490135) (lf 7674611236765148987428) (lf 3490135) (lf 3490135))) (node (node (lf 119857170497674) (lf 9371900836136794882072) (lf 119857170497674) (lf 119857170497674)) (node (lf 6912811079) (lf 9372026953419035902006) (lf 6912811079) (lf 6912811079)) (node (lf 62129856913489) (lf 7010483400919983849484) (lf 62129856913489) (lf 62129856913489)) (node (lf 83571943637016) (lf 118760544206918) (lf 83571943637016) (lf 83571943637016)))) (node (node (node (lf 2483134469) (lf 100059450884107) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 131948912361500) (lf 57727112241189) (lf 57727112241189)) (node (lf 101553310987325458780586000) (lf 1117009263874326612) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3514795) (lf 7305658332095684329492) (lf 3514795) (lf 3514795))) (node (node (lf 1695889) (lf 1144030862913814612) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 8855446054063609479208) (lf 12819226795) (lf 12819226795)) (node (lf 14698569883) (lf 7674512142180183867400) (lf 14698569883) (lf 14698569883)) (node (lf 3391797) (lf 7674755344256643710998) (lf 3391797) (lf 3391797))) (node (node (lf 84022336846697872777953286) (lf 83567715909656) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104749883086422042) (lf 981884780365168694) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 59930564976683) (lf 972886380290555912) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408231) (lf 792724800862027814) (lf 3408231) (lf 3408231))) (node (node (lf 4228112407) (lf 9150638986443679940632) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874249) (lf 1144030862041055290) (lf 57729796874249) (lf 57729796874249)) (node (lf 1007735) (lf 747674510937079820) (lf 1007735) (lf 1007735)) (lf 954846689523597323))) (node (node (node (lf 1122439) (lf 4832313355) (lf 1122439) (lf 1122439)) (node (lf 7046766601) (lf 1053934678895329320) (lf 7046766601) (lf 7046766601)) (node (lf 1728595) (lf 9372063002007264231514) (lf 1728595) (lf 1728595)) (node (lf 3326223) (lf 972886381095862292) (lf 3326223) (lf 3326223))) (node (node (lf 3288473609) (lf 1144037459110920203) (lf 3288473609) (lf 3288473609)) (node (lf 16174686383) (lf 981884780365135916) (lf 16174686383) (lf 16174686383)) (node (lf 1843297) (lf 6272586614173472079880) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 7453232287984164061210) (lf 3350935) (lf 3350935))) (node (node (lf 18143619751945) (lf 8633895965198249279512) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200551833759) (lf 8265060179407863906358) (lf 140200551833759) (lf 140200551833759)) (node (lf 1071985919098699946) (lf 7305577262904345001996) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3457393) (lf 792726999885283370) (lf 3457393) (lf 3457393))) (node (node (lf 10625756950164750401552) (lf 1116985074618007580) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 129207314768067) (lf 1080976068271767624) (lf 129207314768067) (lf 129207314768067)) (node (lf 1728691) (lf 972886380558991372) (lf 1728691) (lf 1728691)) (lf 2953019403)))) (node (node (node (node (lf 155659) (lf 92368305340456) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 119852807700508) (lf 12013887651) (lf 12013887651)) (node (lf 114362968260804) (lf 1117024657037197384) (lf 114362968260804) (lf 114362968260804)) (node (lf 16712122584) (lf 6272586620770541846548) (lf 16712122584) (lf 16712122584))) (node (node (lf 106507) (lf 128652189450312) (lf 106507) (lf 106507)) (node (lf 128654337392778) (lf 918826688061177896) (lf 128654337392778) (lf 128654337392778)) (node (lf 119311307415701) (lf 666609718919331852) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244321) (lf 720658410730946582) (lf 3244321) (lf 3244321))) (node (node (lf 3422740499) (lf 83565836730392) (lf 3422740499) (lf 3422740499)) (node (lf 3691307031) (lf 112157031759916) (lf 3691307031) (lf 3691307031)) (node (lf 15168209060) (lf 7305658325498614562824) (lf 15168209060) (lf 15168209060)) (node (lf 3293521) (lf 891800694129475616) (lf 3293521) (lf 3293521))) (node (node (lf 1269787) (lf 1143997876692123672) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 8634085132875273601078) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140203907735759) (lf 6493947545257412608012) (lf 140203907735759) (lf 140203907735759)) (node (lf 3441021) (lf 118760007335998) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1335435) (lf 116557561364524) (lf 1335435) (lf 1335435)) (node (lf 96218610196643) (lf 116555078336540) (lf 96218610196643) (lf 96218610196643)) (node (lf 1695947) (lf 9150666036628746534988) (lf 1695947) (lf 1695947)) (node (lf 140204310388927) (lf 7305631310497920057364) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 112159649513604) (lf 1144026463994478603) (lf 112159649513604) (lf 112159649513604)) (node (lf 7449485359) (lf 8043735271623384268840) (lf 7449485359) (lf 7449485359)) (node (lf 123159866671256) (lf 6493884492663606050824) (lf 123159866671256) (lf 123159866671256)) (node (lf 3375405) (lf 972874286601994262) (lf 3375405) (lf 3375405))) (node (node (lf 83418980732527781374738436) (lf 756688305114120216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 1080987063388209196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 62129454243913) (lf 792708308187611144) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473755) (lf 7453277329477995986980) (lf 3473755) (lf 3473755))) (node (node (lf 15944730714125) (lf 9150566928849641881624) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356253318) (lf 123151745351738) (lf 13356253318) (lf 13356253318)) (node (lf 62129454063665) (lf 7674566187574735667212) (lf 62129454063665) (lf 62129454063665)) (node (lf 756688309610414104) (lf 118761215295568) (lf 756688309610414104) (lf 756688309610414104)))) (node (node (node (lf 13221568645) (lf 954863182198259723) (lf 13221568645) (lf 13221568645)) (node (lf 2751782921) (lf 1117021358502264860) (lf 2751782921) (lf 2751782921)) (node (lf 123709085573325) (lf 9371999948313946046548) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293449) (lf 7231889370199221420052) (lf 3293449) (lf 3293449))) (node (node (lf 1302663) (lf 1080983764853276679) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 1116985074618515496) (lf 16040583343) (lf 16040583343)) (node (lf 17114603739) (lf 5903633718300100444168) (lf 17114603739) (lf 17114603739)) (node (lf 3277113) (lf 6125039693076896153626) (lf 3277113) (lf 3277113))) (node (node (lf 6715326495144419672198) (lf 1008889885857513496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216705591) (lf 1080963973643714614) (lf 69823216705591) (lf 69823216705591)) (node (lf 109412288176133265261609002) (lf 936823496263729160) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3359083) (lf 855775195645329446) (lf 3359083) (lf 3359083))) (node (node (lf 1319071) (lf 9372062965723380514840) (lf 1319071) (lf 1319071)) (node (lf 1663051) (lf 1144034160575987770) (lf 1663051) (lf 1663051)) (node (lf 1007715) (lf 7453250294686092181516) (lf 1007715) (lf 1007715)) (lf 83571944243224))) (node (node (node (lf 1122313) (lf 119852807700491) (lf 1122313) (lf 1122313)) (node (lf 97318121808009) (lf 819747495050919976) (lf 97318121808009) (lf 97318121808009)) (node (lf 745555) (lf 8855491120846208843872) (lf 745555) (lf 745555)) (node (lf 3162391) (lf 972888580119150612) (lf 3162391) (lf 3162391))) (node (node (lf 5436219409) (lf 136348502524006) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 1080963973643681836) (lf 16174686353) (lf 16174686353)) (node (lf 193520556703776) (lf 972862191034384392) (lf 193520556703776) (lf 193520556703776)) (node (lf 3227975) (lf 972881983451938842) (lf 3227975) (lf 3227975))) (node (node (lf 88520954929301) (lf 918817891968040984) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819243169) (lf 9150503894947532996662) (lf 12819243169) (lf 12819243169)) (node (lf 7584194637) (lf 666609717644263436) (lf 7584194637) (lf 7584194637)) (node (lf 3391859) (lf 7674728333653995716650) (lf 3391859) (lf 3391859))) (node (node (lf 10805780625) (lf 112155286667292) (lf 10805780625) (lf 10805780625)) (node (lf 8634058123378647646346) (lf 116555078336584) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147495) (lf 972891878117212172) (lf 8121147495) (lf 8121147495)) (lf 3892543499)))) (node (node (node (node (lf 548883) (lf 92365822165003) (lf 548883) (lf 548883)) (node (lf 3020234789) (lf 136347495383068) (lf 3020234789) (lf 3020234789)) (node (lf 1695823) (lf 8855392030659290234956) (lf 1695823) (lf 1695823)) (node (lf 1040507) (lf 7305604288900155785236) (lf 1040507) (lf 1040507))) (node (node (lf 1155211) (lf 136347495497735) (lf 1155211) (lf 1155211)) (node (lf 59926403964965) (lf 92365822427176) (lf 59926403964965) (lf 59926403964965)) (node (lf 117112082825364) (lf 118760410144836) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162407) (lf 7010501420816051503126) (lf 3162407) (lf 3162407))) (node (node (lf 14161191059) (lf 918817891967795224) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 1144026463994478636) (lf 105015642841255) (lf 105015642841255)) (node (lf 57731273482311) (lf 747672311913824264) (lf 57731273482311) (lf 57731273482311)) (node (lf 3424597) (lf 8781587015776552484896) (lf 3424597) (lf 3424597))) (node (node (lf 50031738740763) (lf 8633995044390051610648) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747289283) (lf 1053942375477198902) (lf 117111747289283) (lf 117111747289283)) (node (lf 1144046262788374734) (lf 7453178237092054122508) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3359103) (lf 891820485338775620) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1597603) (lf 128652189450284) (lf 1597603) (lf 1597603)) (node (lf 783718705347707014) (lf 1008926169741606940) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1958095) (lf 9150566961834990714964) (lf 1958095) (lf 1958095)) (node (lf 3162371) (lf 8781370836397368541204) (lf 3162371) (lf 3162371))) (node (node (lf 385055) (lf 116555078336523) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 8855392010868080934952) (lf 4228243495) (lf 4228243495)) (node (lf 1117015867454554264) (lf 7674476113383164837896) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3522861) (lf 8781505945485701529622) (lf 3522861) (lf 3522861))) (node (node (lf 954846693886673028) (lf 8264898033328603856920) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 335897) (lf 136347495743532) (lf 335897) (lf 335897)) (node (lf 57731273269289) (lf 855758702970912776) (lf 57731273269289) (lf 57731273269289)) (node (lf 3375457) (lf 891802893152731172) (lf 3375457) (lf 3375457))) (node (node (lf 1279038238836817932) (lf 8855446045267516456984) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729259987013) (lf 136347495497786) (lf 57729259987013) (lf 57729259987013)) (node (lf 13577312605488242360368) (lf 7305649320498383061004) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 819738698689216523))) (node (node (node (lf 11074183301) (lf 1008906381149601846) (lf 11074183301) (lf 11074183301)) (node (lf 26940786647049) (lf 819747494782402600) (lf 26940786647049) (lf 26940786647049)) (node (lf 123709085556881) (lf 1008926170144309338) (lf 123709085556881) (lf 123709085556881)) (node (lf 3244301) (lf 7231916391796985692180) (lf 3244301) (lf 3244301))) (node (node (lf 1695903) (lf 123154362843232) (lf 1695903) (lf 1695903)) (node (lf 62125695672361) (lf 9371999924124690235432) (lf 62125695672361) (lf 62125695672361)) (node (lf 17114554575) (lf 7305586267904576503816) (lf 17114554575) (lf 17114554575)) (node (lf 3440955) (lf 7231844337501482516506) (lf 3440955) (lf 3440955))) (node (node (lf 819742003734659206) (lf 1116976278525018136) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732696719070564040734) (lf 981884780365283382) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 131407411962059) (lf 5682263784414951669772) (lf 131407411962059) (lf 131407411962059)) (node (lf 3506539) (lf 972886382303821862) (lf 3506539) (lf 3506539))) (node (node (lf 12819095703) (lf 92363808899100) (lf 12819095703) (lf 12819095703)) (node (lf 99740291233317385788735498) (lf 1144037459110920250) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 8781415867995595816972) (lf 811059) (lf 811059)) (lf 1080947482781679640))) (node (node (node (lf 79791760533807327459983364) (lf 128652189450298) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 92919873962120) (lf 8043600163634562908200) (lf 92919873962120) (lf 92919873962120)) (node (lf 14698569923) (lf 9372026976508780085344) (lf 14698569923) (lf 14698569923)) (node (lf 3162395) (lf 118757188763668) (lf 3162395) (lf 3162395))) (node (node (lf 14026940557) (lf 1080992560946429963) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 136347495383084) (lf 3959873587) (lf 3959873587)) (node (lf 123709622460577) (lf 972865489569316872) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457353) (lf 972886381498515482) (lf 3457353) (lf 3457353))) (node (node (lf 119307817394327) (lf 83569729290264) (lf 119307817394327) (lf 119307817394327)) (node (lf 4765294659) (lf 954863183406465078) (lf 4765294659) (lf 4765294659)) (node (lf 62129856929895) (lf 6124994649384040972300) (lf 62129856929895) (lf 62129856929895)) (node (lf 3252619) (lf 909820590197129258) (lf 3252619) (lf 3252619))) (node (node (lf 1008894837821472912) (lf 131948911886364) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535388921869) (lf 1144030862041055304) (lf 44535388921869) (lf 44535388921869)) (node (lf 1040503) (lf 5682272796012252938260) (lf 1040503) (lf 1040503)) (lf 119852807454731)))) (node (node (node (node (lf 1138821) (lf 1080956277062172683) (lf 1138821) (lf 1138821)) (node (lf 92370051022980) (lf 123151745351708) (lf 92370051022980) (lf 92370051022980)) (node (lf 5302214727) (lf 9150566957436944203852) (lf 5302214727) (lf 5302214727)) (node (lf 1007725) (lf 693635713455046676) (lf 1007725) (lf 1007725))) (node (node (lf 1155085) (lf 954875276826345483) (lf 1155085) (lf 1155085)) (node (lf 11068532859376786292772) (lf 1144006672785145896) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 188024407867462) (lf 118761215451216) (lf 188024407867462) (lf 188024407867462)) (node (lf 3309863) (lf 8781388851895389683734) (lf 3309863) (lf 3309863))) (node (node (lf 12013756563) (lf 83569729044504) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 1080980466318344236) (lf 135802505322663) (lf 135802505322663)) (node (lf 57731273252903) (lf 7305676339897124077576) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359063) (lf 7674593222366639472676) (lf 3359063) (lf 3359063))) (node (node (lf 120407194820755) (lf 8043735262827291246616) (lf 120407194820755) (lf 120407194820755)) (node (lf 117111747289221) (lf 8855491097756464660534) (lf 117111747289221) (lf 117111747289221)) (node (lf 1144046262788145326) (lf 6051252709085342334988) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3473791) (lf 7674755370644922777670) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1409359877) (lf 136347495268363) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 1053965465221333020) (lf 1384489) (lf 1384489)) (node (lf 62127843418185) (lf 8855446078252865290324) (lf 62127843418185) (lf 62127843418185)) (node (lf 3318163) (lf 7305649324896429572116) (lf 3318163) (lf 3318163))) (node (node (lf 1187979) (lf 1080980468130512980) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 981877084589342760) (lf 11879702695) (lf 11879702695)) (node (lf 1558312547387064346) (lf 6493920521460625080328) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3260721) (lf 882787997316579350) (lf 3260721) (lf 3260721))) (node (node (lf 116558434312324) (lf 9150341748868272947224) (lf 116558434312324) (lf 116558434312324)) (node (lf 34638576050203) (lf 1117024657037197356) (lf 34638576050203) (lf 34638576050203)) (node (lf 66527500509225) (lf 972885280778911752) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490145) (lf 7010528451209908797478) (lf 3490145) (lf 3490145))) (node (node (lf 2214846487) (lf 1080947480969658392) (lf 2214846487) (lf 2214846487)) (node (lf 57729259986953) (lf 1008922871206674490) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175186096) (lf 6272640659568023879692) (lf 16175186096) (lf 16175186096)) (lf 83571943997464))) (node (node (node (lf 73735) (lf 1080963973643681799) (lf 73735) (lf 73735)) (node (lf 57727112224777) (lf 954855485616783400) (lf 57727112224777) (lf 57727112224777)) (node (lf 1008921229322190992) (lf 1117012562409209946) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3211535) (lf 7453367392674450538516) (lf 3211535) (lf 3211535))) (node (node (lf 1140957193) (lf 1080987064931844192) (lf 1140957193) (lf 1140957193)) (node (lf 91882494582086001678942224) (lf 100059450884140) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 139653010899102) (lf 675614717875765256) (lf 139653010899102) (lf 139653010899102)) (node (lf 3162431) (lf 972865490777276442) (lf 3162431) (lf 3162431))) (node (node (lf 1677910037) (lf 7527091320773662916632) (lf 1677910037) (lf 1677910037)) (node (lf 17114325175) (lf 1080963973643829302) (lf 17114325175) (lf 17114325175)) (node (lf 130857656139978) (lf 6272559594774731063308) (lf 130857656139978) (lf 130857656139978)) (node (lf 3309935) (lf 8781587019075087368230) (lf 3309935) (lf 3309935))) (node (node (lf 53328528777241) (lf 1008898681950502940) (lf 53328528777241) (lf 53328528777241)) (node (lf 120410282221763) (lf 1144042956669141050) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023635) (lf 7674728317161321299980) (lf 2023635) (lf 2023635)) (lf 1116976279800709144))) (node (node (node (lf 84122371432581) (lf 139646432919563) (lf 84122371432581) (lf 84122371432581)) (node (lf 58827831877675) (lf 8855256902879259574312) (lf 58827831877675) (lf 58827831877675)) (node (lf 186922681647172) (lf 1117024657037197414) (lf 186922681647172) (lf 186922681647172)) (node (lf 3293467) (lf 6051225692985136201750) (lf 3293467) (lf 3293467))) (node (node (lf 11879587985) (lf 1144042956669141003) (lf 11879587985) (lf 11879587985)) (node (lf 417813) (lf 6845693996) (lf 417813) (lf 417813)) (node (lf 1925347) (lf 6493992579054663139336) (lf 1925347) (lf 1925347)) (node (lf 3342667) (lf 936833391868379162) (lf 3342667) (lf 3342667))) (node (node (lf 119307280490633) (lf 1143997876692008984) (lf 119307280490633) (lf 119307280490633)) (node (lf 13624713411) (lf 9371900852629469298742) (lf 13624713411) (lf 13624713411)) (node (lf 69826572574767) (lf 7231799293808627335180) (lf 69826572574767) (lf 69826572574767)) (node (lf 3449251) (lf 891809490222497840) (lf 3449251) (lf 3449251))) (node (node (lf 2886000675) (lf 954863182198259740) (lf 2886000675) (lf 2886000675)) (node (lf 12248998395249496195084) (lf 1144037459110920264) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 974903) (lf 6493929535256949604372) (lf 974903) (lf 974903)) (lf 128652189450268))))) (node (node (node (node (node (lf 286725) (lf 92368305225768) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 1116992771199516700) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082829) (lf 1080992560946430024) (lf 114912724082829) (lf 114912724082829)) (node (lf 2039929) (lf 8781325800401094754324) (lf 2039929) (lf 2039929))) (node (node (lf 756688309476966532) (lf 9060532296) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 95668988559498) (lf 1053934678895444008) (lf 95668988559498) (lf 95668988559498)) (node (lf 119311307530437) (lf 9372063010803357253738) (lf 119311307530437) (lf 119311307530437)) (node (lf 3522845) (lf 972862191973908502) (lf 3522845) (lf 3522845))) (node (node (lf 1543675923) (lf 1144050653250650123) (lf 1543675923) (lf 1543675923)) (node (lf 4228309031) (lf 954875276826345516) (lf 4228309031) (lf 4228309031)) (node (lf 15235326117) (lf 6272640657369000624136) (lf 15235326117) (lf 15235326117)) (node (lf 3490125) (lf 882793494874718240) (lf 3490125) (lf 3490125))) (node (node (lf 972861642219094152) (lf 1053925882802536472) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15235342531) (lf 9150566945342316298294) (lf 15235342531) (lf 15235342531)) (node (lf 140203907735787) (lf 6051225687487578062860) (lf 140203907735787) (lf 140203907735787)) (node (lf 3375485) (lf 7674737351848366751806) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1335431) (lf 100059182366731) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 1117004865827602460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712335) (lf 1144026463994691660) (lf 1712335) (lf 1712335)) (node (lf 1720444884832141374) (lf 6493974571253223391252) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 79174300680324) (lf 1117004865827602439) (lf 79174300680324) (lf 79174300680324)) (node (lf 3288719403) (lf 8855355982071061905448) (lf 3288719403) (lf 3288719403)) (node (lf 136903762026649) (lf 5903588682303826657288) (lf 136903762026649) (lf 136903762026649)) (node (lf 3260715) (lf 8781397859094644441110) (lf 3260715) (lf 3260715))) (node (node (lf 46731190542357) (lf 756688303235072024) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220161174) (lf 1117012562409111596) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 108203214755541699262988326) (lf 7305703361494888349704) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359067) (lf 972870989006585892) (lf 3359067) (lf 3359067))) (node (node (lf 981871590588432522) (lf 8265123213309972791320) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 98531217785703672605851654) (lf 9372062982216054931510) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856913457) (lf 7231844329804901122060) (lf 62129856913457) (lf 62129856913457)) (node (lf 83564762955787) (lf 1071975471858434118) (lf 83564762955787) (lf 83564762955787)))) (node (node (node (lf 9463472261) (lf 100064886734902) (lf 9463472261) (lf 9463472261)) (node (lf 3288670247) (lf 136347495743516) (lf 3288670247) (lf 3288670247)) (node (lf 101553901283135817486237712) (lf 1144030862041202772) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3178761) (lf 972868788909555732) (lf 3178761) (lf 3178761))) (node (node (lf 1302667) (lf 119853613269003) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 9150593959243499175976) (lf 16040452267) (lf 16040452267)) (node (lf 14698504347) (lf 972858892499451912) (lf 14698504347) (lf 14698504347)) (node (lf 3424565) (lf 972891878788300822) (lf 3424565) (lf 3424565))) (node (node (lf 100615582834835) (lf 918817891967926296) (lf 100615582834835) (lf 100615582834835)) (node (lf 94905178124557991190806554) (lf 1008906378532044854) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 61030076604459) (lf 891787499989942280) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424615) (lf 8781442903887011250214) (lf 3424615) (lf 3424615))) (node (node (lf 10805829787) (lf 9371999915328597213208) (lf 10805829787) (lf 10805829787)) (node (lf 12101532530700077023300) (lf 1008926169741606970) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 974947) (lf 8781397853597086302220) (lf 974947) (lf 974947)) (lf 981868287690473483))) (node (node (node (lf 1237127) (lf 9328721978) (lf 1237127) (lf 1237127)) (node (lf 97318121824421) (lf 1080956277062205480) (lf 97318121824421) (lf 97318121824421)) (node (lf 696403) (lf 1080987063388258400) (lf 696403) (lf 696403)) (node (lf 3178773) (lf 891794097059708948) (lf 3178773) (lf 3178773))) (node (node (lf 5435957257) (lf 128649974824971) (lf 5435957257) (lf 5435957257)) (node (lf 11879653521) (lf 1008906378532012076) (lf 11879653521) (lf 11879653521)) (node (lf 23623114832) (lf 6493947543058389352456) (lf 23623114832) (lf 23623114832)) (node (lf 3547567) (lf 972868789312208922) (lf 3547567) (lf 3547567))) (node (node (lf 2214797333) (lf 8855256894083166552088) (lf 2214797333) (lf 2214797333)) (node (lf 1144019320927797406) (lf 918834386387435574) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7584194667) (lf 7453151215494289850380) (lf 7584194667) (lf 7584194667)) (node (lf 3482023) (lf 8781442906086034505770) (lf 3482023) (lf 3482023))) (node (node (lf 10805829785) (lf 1144006672784883740) (lf 10805829785) (lf 10805829785)) (node (lf 8043708269824413548682) (lf 1117004865827602504) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135255098540210) (lf 891789699013197836) (lf 135255098540210) (lf 135255098540210)) (lf 9328492572)))) (node (node (node (node (lf 286731) (lf 92368305455144) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 123151745237020) (lf 15235113123) (lf 15235113123)) (node (lf 114362968260748) (lf 1144046255204073544) (lf 114362968260748) (lf 114362968260748)) (node (lf 2040054) (lf 6493947549655459119124) (lf 2040054) (lf 2040054))) (node (node (lf 221195) (lf 131948912115719) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 954855485617012776) (lf 26941055131685) (lf 26941055131685)) (node (lf 118761551708356) (lf 936825696562053132) (lf 118761551708356) (lf 118761551708356)) (node (lf 3277089) (lf 6125057705276382412822) (lf 3277089) (lf 3277089))) (node (node (lf 10134659219) (lf 819738698689249304) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 1053954470104891436) (lf 34638307680295) (lf 34638307680295)) (node (lf 15168209060) (lf 7453232278088559411208) (lf 15168209060) (lf 15168209060)) (node (lf 3342673) (lf 909815092638990368) (lf 3342673) (lf 3342673))) (node (node (lf 32437673631771) (lf 7822338305145354944536) (lf 32437673631771) (lf 32437673631771)) (node (lf 1613893) (lf 8855446061760190873654) (lf 1613893) (lf 1613893)) (node (lf 140203907735727) (lf 7010456379322219577356) (lf 140203907735727) (lf 140203907735727)) (node (lf 3473789) (lf 1071975471321563198) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1597579) (lf 123154631229484) (lf 1597579) (lf 1597579)) (node (lf 100616656707747) (lf 1080980466318344220) (lf 100616656707747) (lf 100616656707747)) (node (lf 16040714443) (lf 9372062994310682837068) (lf 16040714443) (lf 16040714443)) (node (lf 17114783935) (lf 7453205263087864905748) (lf 17114783935) (lf 17114783935))) (node (node (lf 253969) (lf 981901273039798283) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 8265096200508301541416) (lf 3154468903) (lf 3154468903)) (node (lf 1117015867454554264) (lf 7231754255613330292744) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3391789) (lf 7305766419586253045782) (lf 3391789) (lf 3391789))) (node (node (lf 117108257235091) (lf 7527028270378879615000) (lf 117108257235091) (lf 117108257235091)) (node (lf 450601) (lf 1117015860944044076) (lf 450601) (lf 450601)) (node (lf 62129454243881) (lf 8781442887394336833544) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490139) (lf 972874287541518372) (lf 3490139) (lf 3490139))) (node (node (lf 18143888187405) (lf 9371927857734559154200) (lf 18143888187405) (lf 18143888187405)) (node (lf 13826056326) (lf 6845694010) (lf 13826056326) (lf 13826056326)) (node (lf 13577312605488510992464) (lf 972865489837752332) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 83571943768088) (lf 1071971067906293840) (lf 83571943768088) (lf 83571943768088)))) (node (node (node (lf 10000375941) (lf 954863185889493046) (lf 10000375941) (lf 10000375941)) (node (lf 7046766631) (lf 1117024657037197340) (lf 7046766631) (lf 7046766631)) (node (lf 132505178595533) (lf 9150666041026793046100) (lf 132505178595533) (lf 132505178595533)) (node (lf 3326217) (lf 7305676346494193844244) (lf 3326217) (lf 3326217))) (node (node (lf 1433735) (lf 1117012562409111563) (lf 1433735) (lf 1433735)) (node (lf 8781505959783715651750) (lf 1144006672785391656) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101288607) (lf 6124994647185017716744) (lf 15101288607) (lf 15101288607)) (node (lf 3309881) (lf 6272613645666841002010) (lf 3309881) (lf 3309881))) (node (node (lf 711652314142883974) (lf 83569729175576) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11732412989545260630046) (lf 1116992771199549494) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 109412288176133265261412394) (lf 118756383457288) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391851) (lf 8781505954281794551846) (lf 3391851) (lf 3391851))) (node (node (lf 10671579287) (lf 92361929850908) (lf 10671579287) (lf 10671579287)) (node (lf 58829979623499) (lf 123152148201530) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007699) (lf 7674611223571009454092) (lf 1007699) (lf 1007699)) (lf 83569729011723))) (node (node (node (lf 40133852209157) (lf 119856096297018) (lf 40133852209157) (lf 40133852209157)) (node (lf 792726454291169416) (lf 819747495990444072) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14698586323) (lf 9150639026026098540640) (lf 14698586323) (lf 14698586323)) (node (lf 3227927) (lf 972891878654083092) (lf 3227927) (lf 3227927))) (node (node (lf 9731940489) (lf 136347495743499) (lf 9731940489) (lf 9731940489)) (node (lf 1080961229026295952) (lf 1116992771199516716) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 15101272273) (lf 693629116385280008) (lf 15101272273) (lf 15101272273)) (node (lf 3293511) (lf 7674728324857902694426) (lf 3293511) (lf 3293511))) (node (node (lf 84122774184073) (lf 954846689523875864) (lf 84122774184073) (lf 84122774184073)) (node (lf 1450145) (lf 9371864823832450269238) (lf 1450145) (lf 1450145)) (node (lf 7584194605) (lf 8781316788803793485836) (lf 7584194605) (lf 7584194605)) (node (lf 3424627) (lf 7674737340853250474026) (lf 3424627) (lf 3424627))) (node (node (lf 123705863905425) (lf 116553870049308) (lf 123705863905425) (lf 123705863905425)) (node (lf 8634058124478159274122) (lf 1053958868151468104) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 991351) (lf 936825695286984716) (lf 991351) (lf 991351)) (lf 9328607260)))) (node (node (node (node (lf 548899) (lf 92368305700904) (lf 548899) (lf 548899)) (node (lf 3020201989) (lf 139646432919580) (lf 3020201989) (lf 3020201989)) (node (lf 5436465227) (lf 9150539935839179931724) (lf 5436465227) (lf 5436465227)) (node (lf 1007723) (lf 7453178241490100633620) (lf 1007723) (lf 1007723))) (node (node (lf 1269899) (lf 136348502523976) (lf 1269899) (lf 1269899)) (node (lf 59926403964941) (lf 1053934678895558696) (lf 59926403964941) (lf 59926403964941)) (node (lf 118761551593620) (lf 936857582399258694) (lf 118761551593620) (lf 118761551593620)) (node (lf 3211559) (lf 7305649325995941199894) (lf 3211559) (lf 3211559))) (node (node (lf 10403111059) (lf 954846689523630104) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 1008922871206674476) (lf 105015642841239) (lf 105015642841239)) (node (lf 57731273482279) (lf 8781397851398063046664) (lf 57731273482279) (lf 57731273482279)) (node (lf 3473749) (lf 6272640672762163413028) (lf 3473749) (lf 3473749))) (node (node (lf 85231410240267290920763402) (lf 8855355973274968883224) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13758931139) (lf 1080963973644075062) (lf 13758931139) (lf 13758931139)) (node (lf 1144046262788374702) (lf 7674539165976971395084) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3383707) (lf 972891881875308612) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 131948911886347) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819747502366670982) (lf 1117012562409111580) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1712209) (lf 9371927890719907987540) (lf 1712209) (lf 1712209)) (node (lf 3187075) (lf 6272631656766815633428) (lf 3187075) (lf 3187075))) (node (node (lf 647199) (lf 116557561512020) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 9150539916047970631720) (lf 7449468967) (lf 7449468967)) (node (lf 1794139) (lf 5534689829625983565832) (lf 1794139) (lf 1794139)) (node (lf 3178801) (lf 7305793441184017317910) (lf 3178801) (lf 3178801))) (node (node (lf 116558434312338) (lf 756688307127386136) (lf 116558434312338) (lf 116558434312338)) (node (lf 991273) (lf 1080992560946429996) (lf 991273) (lf 991273)) (node (lf 66528037642313) (lf 7305793433487435923464) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408225) (lf 118758262505508) (lf 3408225) (lf 3408225))) (node (node (lf 1279039888305586188) (lf 9150593950447406153752) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 40136939708425) (lf 139646433034298) (lf 40136939708425) (lf 40136939708425)) (node (lf 13577312604388730732592) (lf 7453223273088327909388) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 819738704393715736))) (node (node (node (lf 13221666949) (lf 100062403674123) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128485) (lf 92362869407784) (lf 57727649128485) (lf 57727649128485)) (node (lf 132505178579089) (lf 8855446081551400173658) (lf 132505178579089) (lf 132505178579089)) (node (lf 3260685) (lf 7305703368091958116372) (lf 3260685) (lf 3260685))) (node (node (lf 1695919) (lf 123152148201483) (lf 1695919) (lf 1695919)) (node (lf 62125695672337) (lf 9150666016837537234984) (lf 62125695672337) (lf 62125695672337)) (node (lf 17114554527) (lf 7453160220494521352200) (lf 17114554527) (lf 17114554527)) (node (lf 3473723) (lf 7305631313796454940698) (lf 3473723) (lf 3473723))) (node (node (lf 1253401) (lf 1143997876691894296) (lf 1253401) (lf 1253401)) (node (lf 96114251522628260181950494) (lf 1008906378532159542) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 131407411962027) (lf 5903624713299868942348) (lf 131407411962027) (lf 131407411962027)) (node (lf 3539307) (lf 891803992664358950) (lf 3539307) (lf 3539307))) (node (node (lf 1302679) (lf 918826688060915740) (lf 1302679) (lf 1302679)) (node (lf 113813212455107) (lf 136347495743546) (lf 113813212455107) (lf 113813212455107)) (node (lf 679987) (lf 972874285930905612) (lf 679987) (lf 679987)) (lf 1116976278524854279))) (node (node (node (lf 79791760605864921497911300) (lf 131948912001035) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96768366002312) (lf 8264961092519480180776) (lf 96768366002312) (lf 96768366002312)) (node (lf 14698569875) (lf 9372063005305799114848) (lf 14698569875) (lf 14698569875)) (node (lf 3195163) (lf 1071975468502990868) (lf 3195163) (lf 3195163))) (node (node (lf 10805715081) (lf 1080992562758418538) (lf 10805715081) (lf 10805715081)) (node (lf 12282388643) (lf 112155286896684) (lf 12282388643) (lf 12282388643)) (node (lf 123709555343520) (lf 720650714149552136) (lf 123709555343520) (lf 123709555343520)) (node (lf 3162443) (lf 891797395594592282) (lf 3162443) (lf 3162443))) (node (node (lf 119307280507017) (lf 1053925882802421784) (lf 119307280507017) (lf 119307280507017)) (node (lf 5033730115) (lf 8634031089679745056822) (lf 5033730115) (lf 5033730115)) (node (lf 69826572574827) (lf 6272568601973985820684) (lf 69826572574827) (lf 69826572574827)) (node (lf 3375481) (lf 8781587021274110623786) (lf 3375481) (lf 3375481))) (node (node (lf 1335331) (lf 136347495268380) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 1117012562409111624) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800631) (lf 5903633724897170210836) (lf 8523800631) (lf 8523800631)) (lf 119856096296988)))) (node (node (node (node (lf 1204357) (lf 1080956278874701864) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 6845693980) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 9150593979034708475980) (lf 7449731147) (lf 7449731147)) (node (lf 25502367852) (lf 8781343814799604269076) (lf 25502367852) (lf 25502367852))) (node (node (lf 42334217805837) (lf 1008918476045942860) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532859376786292748) (lf 7822338313941447966760) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 188024407867414) (lf 114357464531024) (lf 188024407867414) (lf 188024407867414)) (node (lf 3326247) (lf 7305658333195195957270) (lf 3326247) (lf 3326247))) (node (node (lf 14161240211) (lf 1053925882802176024) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 1117009263874179116) (lf 135802505322647) (lf 135802505322647)) (node (lf 56631493189671) (lf 7453250292487068925960) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408215) (lf 972868789983297572) (lf 3408215) (lf 3408215))) (node (node (lf 86871821664394) (lf 954846690732048408) (lf 86871821664394) (lf 86871821664394)) (node (lf 13758931077) (lf 9150639002936354357302) (lf 13758931077) (lf 13758931077)) (node (lf 1144045712696787118) (lf 6125039685380314759180) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3506559) (lf 972891882009526342) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2483101701) (lf 136348770959404) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 1080987063388209180) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192781) (lf 9150593983432754987092) (lf 62128917192781) (lf 62128917192781)) (node (lf 3326211) (lf 7674584206371291693076) (lf 3326211) (lf 3326211))) (node (node (lf 1187975) (lf 1117009263874179083) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 8634058103580927934504) (lf 12819243183) (lf 12819243183)) (node (lf 1558312547386998810) (lf 7231790284410349322248) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3309873) (lf 7674737329858134196246) (lf 3309873) (lf 3309873))) (node (node (lf 1237015) (lf 9371702677753190219800) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909034) (lf 1144046255204073516) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 13282160193960348811304) (lf 882780300735184904) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3514795) (lf 8781415882289246978086) (lf 3514795) (lf 3514795))) (node (node (lf 4228128799) (lf 1116976278525493272) (lf 4228128799) (lf 4228128799)) (node (lf 57729796874309) (lf 1053958868151468090) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507124760752) (lf 7305658327697637818380) (lf 132507124760752) (lf 132507124760752)) (lf 918817891967762443))) (node (node (node (lf 188423) (lf 1080963975187660854) (lf 188423) (lf 188423)) (node (lf 3288670217) (lf 981877083783659560) (lf 3288670217) (lf 3288670217)) (node (lf 1080978823360118928) (lf 9150639022727563657306) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3244303) (lf 7674728321559367811092) (lf 3244303) (lf 3244303))) (node (node (lf 2214731789) (lf 1117015861950873696) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795094032) (lf 100060390408236) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1144037465285836958) (lf 8781325793804024987656) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3244351) (lf 6272631660065350516762) (lf 3244351) (lf 3244351))) (node (node (lf 18143619768329) (lf 7822239225953552613400) (lf 18143619768329) (lf 18143619768329)) (node (lf 17114325167) (lf 1116992771199664182) (lf 17114325167) (lf 17114325167)) (node (lf 130857656139946) (lf 6493920523659648335884) (lf 130857656139946) (lf 130857656139946)) (node (lf 3342703) (lf 118758396723238) (lf 3342703) (lf 3342703))) (node (node (lf 10625473221738958618640) (lf 92365822165020) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 129206375243971) (lf 1117024657037197370) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023603) (lf 882782499758440460) (lf 2023603) (lf 2023603)) (lf 1143997877296545816))) (node (node (node (lf 92919001391241) (lf 139647305891898) (lf 92919001391241) (lf 92919001391241)) (node (lf 58827831894059) (lf 9150404808059149271080) (lf 58827831894059) (lf 58827831894059)) (node (lf 186922681647124) (lf 1144046255204073574) (lf 186922681647124) (lf 186922681647124)) (node (lf 3375389) (lf 6125012669280108625942) (lf 3375389) (lf 3375389))) (node (node (lf 14027071633) (lf 1117024658043895920) (lf 14027071633) (lf 14027071633)) (node (lf 303125) (lf 128649974579244) (lf 303125) (lf 303125)) (node (lf 1859779) (lf 7305649318299359805448) (lf 1859779) (lf 1859779)) (node (lf 3375437) (lf 118757591416858) (lf 3375437) (lf 3375437))) (node (node (lf 119307817394313) (lf 918817891968155672) (lf 119307817394313) (lf 119307817394313)) (node (lf 14161584323) (lf 8265123229802647207990) (lf 14161584323) (lf 14161584323)) (node (lf 69826438324327) (lf 7305586270103599759372) (lf 69826438324327) (lf 69826438324327)) (node (lf 3473785) (lf 118759067811888) (lf 3473785) (lf 3473785))) (node (node (lf 11208532131) (lf 981884780365135900) (lf 11208532131) (lf 11208532131)) (node (lf 12249124497688531386380) (lf 128649974825032) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17114800375) (lf 7305586274501646270484) (lf 17114800375) (lf 17114800375)) (lf 131950724382748))))))
set_option maxRecDepth 524288 in
private def p32384 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9f483f46598552038483282910cb1445e214840ea22b02340708299008a0282889c09703a64432042c06501093f7e0258fdea22310d487d50b5a16a0a127e3c0991f8d3f4e0268fd2897312e47e4506385320384831501b81ee020a330c52d203502ee33080baa21f040421280d89f9b11b47e6510d8202442e21380d8a21316a422346eb8dd6191a883d0d103c544161bc90f0a20701740b5824d00e6001c1115079a0f202ea880c2af20c91e1608090fe8df31e1437c50ff81320aec06c43eb81360faa87ec31b06cd0fbe04d83eea1f701a415e80d8a1f342bc0f1444b89ca112a87bc42709c543d61889072981715d460540a580760292879c05d07760e9a32fc65f01751c2638484468cbf197c32480768ccb199405d50f18a8e0f5231dc05d0c7543be14782da8cb7196c05d50ad8176196c3c190aca1db41a4112476d82c641ca34ec78b0eda176232cc0a10cb21a72875c05d048600fc03950e9867a0d3a849c6490d7542160af80e304920aa4839c05d210a1ccc34e82230026001c839508580ba19343399092a0f3421411446e18eb61b8231cc019017641e431c46a98e661aa2873c2c10b3d439603381d7029d1ba63ba86e88de31b9437846518ca202ea871c2010439197632e80baa1c30b042dd50dfa15e077a86ec05521b707fc10e50d982160512140c33d0501435e23684bc8ecb01a43b250d581220a02869c7990da71e2c36950d1a1161a32353c75b0d4d433e35486598e66196284fc09501e6427a866c1f109ed18f631e870ea1970af411950c98c3e1de43c587888c8b191438c4765857a1d92863c46309d143163cc87298f161ca23bdc77d0ef5198e33180baa1871c9439f879e8e271e2c38950c184620c92313c5f50c4d42fe19c8964a17b0bd41a68340a17703c482e47958f2e1e5482550b98852036285bc049010d19060778640a16b02ec83c86a28d431e0c35050b383fa148411550b18eea1a62857c68d0c931dd432450ad8d6e0b7a368c7970da142ae06a8366a1531a8c84782dc8ca71e1432950a7a0c20b727e4c5d90c3e3f243b550a5a142189a851d04b2143187c7e48794a13f01440535099812201840fe909905061a5c844c7850d45421684486988d2b018484c46518cb61e0c3284641812a011c053463d8176190433246378d2a1a7431b863d0c8e1bbc84246ed8cbe02ea31dc0bb0cb6197c31b863b0c8e1bb4842d08500ed42763ba86eca13710b4271509983fa089284bc54707ea265284ac16320bd400e02490028cdf017c072825f02c602ec32d865f0c6e18ec323866f212701cc0028144a123028416d8653211f1e1435c508d8136108c06c5087a10e02ea845c7750cdd42263ba865ea10f198480081448d7f18f435f508580120e9a82ec09520b919b63c1866ca107017c01f80e302be417e03980bb20be191a840c75b0cf541fe80382daa0df41bc34a507d83820512041c065010541ee3c186948103019404046778f0a19da375c7830dd541e63c2865ca0ef077c05d905f0d11068e04b81a2a0eb043c0a646718ce21d6c34d5073828a01cc838c66d20df1e0c32346698d161e1433450678132419a7fdc09b1ff541b631e869ca0d71e643a7c78b0e9d41a634e80bb0c7a198a833c2c5051541960fe8222a0c70b6c830c0bb0d6e417e3c1865aa0bb013c053505b81860d9a3b2c1ff0465021e03280868c87190c3b246258bd618947dfcfbf0c15416601180350439415e0268fd8834f025c0d35055888214dc80c4ffd9ffa1b42104c2090416179a322c6450f01414e03f8188a0a30774274504f8bda14c4305504d832606c2825c5eb207d1b163c586c4a09317e41d2849ca08f18043085045840a00da821c5f70c4d410627387130f161cda81fc6150c4d40f63ca8ffd8f2e1b0a363c61f1ffa1b1a81dc579074a3e8a7d3c3a51f4d1dbe3b785d8a073115c2e050378d061c563be87148e4f1c9c3cb867ea06b17fc31950338e5e1cfc36c50318e2240be3cb8726a05b12f42ec872b0efa1dba815c49d20531c4438ec7970e39409e3be86c6a04b0bb417280d8a0470b14143502185860a2280fc39b081940761f0840ca037185431185af0f2a1e5c3b050198c16405e27384638ef61df439c445b88b60314231501588ce11f2809c01f00660e8a808c201050d403e03280f904da0202806c09b08560e0c1f7500b82da043c09950099a960ee46a250078d2a1e0c35b46dd8f061b72802c0c501aa07d2801c06501ee05e404150018eb619c27ffc0cb01a200da7fec77d0f19081610182050bcd0ea6035842b07513fee21683ee9ff317fc26c43b180d60ec27f3c06501fe3f9a7fbc5bb0b863fd61608ff3886a03627f8c11508f13fbe2138fed839a136a7f5c0f7039205cc0fa4fe981ee01947f3c17f01053f962ff86109fc713cc7f0c42708c13f7e03280f904da02127eec2c10b393f4604d837d1fa13f6e21284dd80d60dec1d544d989ba035426c4fd980ca03ec0424fd7839a13cc21384de9fab01947e74fd380ca03ec0414fd1880a108c1f34fcf884a0ea27e6c619079e15a47e5c4bb0c3e1c9c7e4c7970f0d3f1e163828a9f8b081c1434fc3853a3f0630f86b30ece1e3a7dfc7771f7b1e5c3ca4fbb895218420d0c11f03413ee62388473006d3ede10382c304753ed630c846d09753ece21e8441183d) (ReplayFast.packedGroup 6 0x15b41ff51758a0245d28d5c1d1033d46a62c780d8a34f15c441851a5825606d28cfc7530ee521c62f38857823a067a1a1c8711062467c42b808f012602442b8856b0ade228447388e909fa161c2ae863306920f841a188c70db21cbc25f51a3858a40428d0c4fd0a15467e047809110e2467630d878705e61b441a2519ba192182a7a5c2f306893ac6049808d087e0ffa750ceb11d420c347a548578bfe23bc301833310ad4666213845901b1465e23484c0a32b0184377909d20da1bb40078224a327024c20f865aa323025407880d8a31f007c10e476b8e921daa8c6c05301510d5e19e8356a3170fac1f7837d082546261bc83bd230f0e9c3758076a30b073407f910aa30706bc05051818082039413183c300ed45fe02083b7074e1bac03a517d808e02a28bdc2c10b7210a42cc4eb19d423ac2262c1cf022e067a0d0c4c5034145e62d285190b0945de1848144a2eb13fc01b5173851e07ec854517185de035c22f50e98a0a43a286cc31122450e1e1c383850bcd42d604882b1067a42d2837d06f044919c618890d90ce2088a8b7c24d220145b688783a2a29706ec8a5516b8bb6183a8b4c4330761459e0158154a2cb03cc82e516380ce075406c516189fa14228afc5870ac1457618391008d43035c22e4675867a0ac433a86a122ba004c142515d867a070c0cb515b857e07648864ff383b23fca8acc58901b1455e0878154a2ab01641d1511f83aa019c88f5153805e0ec28a8c04b0109453e0ea814ea29b007c041514b807606ac86f5149a2720cfa8a3c277043944f621a913ca28b10c426e5143863e0c5c2f34ff3859a3fca8a0c431075d19563358654a27f0c3483e8671045144f63189136a2770c3483e4deb85e60cfa6f0cde10a3a37aa89cc6d10f0d1c2632d8708a26f0b342ce513589fa158a899c64900ed44c621984dca25f043c0a6512d88660362854c2a721520a0a895c30d220219c483e51298e4a1762893c0ef0109102e07a840b015144968388072a21f0e041bf85e6a20b01cc838907ca207428431150f38f1a43c639e84e6a1db0aa411f908581c2011414c9084a17b03fc22e50b3821e053a852c7070f19428e0258082a133057c83e509181ea029a195c0511c5d0c8e19185df065541fe030907ea10b02348484659811a1962831c08d20c5420e03090eca0f3018483c50438c2a42923cbc04901051e4e07191028c6f018c31b4791837a420a33dc2b10cf50a0604882808f1f0aac16f478b812643c23c4c09322091e0e03190b28efb1854851477580d6443a3b7c1bd21091d9e20c90f2814b0234052475f855e42623aec61b2179189630a86248eb71854821407780ba01da039c05d00e501e602e807880eb017403a407b80ba01ea2a9c6170aa5153e30b854e8aa3185c2a8454d8c2e15322a5c6170a9512fe30c84be8977186425d4197811e065a111c06104450a0e04882828333023c0cc419b811e066a1d3c063074d028604680a087a7024c1e9422780c2089a115c06104550896030822484530184114414580be05121e8c09307a1028e04680a2850b024414243d581260f52311c6150c450cfe30d833e8983186426044bd8c3212f21a3c61b068d0d1630d83448687186c1a143418c360d02314c6150c511d663be876e8e8f1df43a347218efa1c8239fc78b0f111c063c587008d5f1e2c35746818f161a02365c7750d9519ae3ba866a8cb71e0c32d46358f0618d237bc7830eb11b9e3c186f68db71b9c36d46c98dce1b2235ac6e70d691a1e37386868e7b1cfc39e472f8e7e1cba392c73f0e491c6639f87188e0f1cfc38346858e7e1a123a9c7670ea51d263b387488e0b1d9c38246f58ece1bd231fc7970c7d1d363cb874c8e871e5c3a146e58dca1d7a387c6e50e1d1cce399875c8e971ccc3a546cf8e661b3a366c75b0d991a3e3ad868e8c3f1e4c30f478d8f22187a3c4c7890c3d1e1e3c3861e8ee71e3c30f47718f1a187a2ecc7730bb11dae3b885d88c7f1dac2ec40198c7e006231ac6350031437e071805d21bd448e19e81c305620d3a880c061220141f6085805f20f9432e03490caa1af186486b46278c2a189a810c0992041408e04c9022a02302648084fcf80d63f3a7f1c0ff1fc50f9e04d83e6815b0254056423380d208ca1f4c09b07d10fb604d83ec847701a411d423780d208da11ac069046908e60348238850f0264143428981320a22145c09905153f1604c8fc4851b0264146414d80ce05320a9c06702a5055603381548113019404440a9812a02a2055c095015505460338150829f019c0a741a1812e06820cfc097033d069604b81a4875b01ac1d643af80d60eba1d4c38307513fa60268fe89f6f01a47db5121808e03bc041511f859a42e288ec4ff0719437e86f8072a0eb0724033816d20e943a628180368d671d9c3594e2f81e2029e04a80a69b5736ac0d581a91acd36ae6d581ad1c5d423e18386988cf702440e1833d0cf6065a351d08f0d45434686881dea1b3070c030831121b13fbe2798fee8757009401983aaa0cb073427881f48edb073427146a784921db233dc2850d4e19ea371c7330dc51db6072876c8d330ad403081c321d21a648325119848e446288dc1c120e70c3483946998d321dd436f5119849a34a2750c30706123a8237ec6e50df9403e025900e8ceb1e0c33a507fa0ca)) (q (ReplayFast.packedGroup 6 0x3cf41868eaa91df23843f59217019603240638099107e200c6c58ecf12063dec46884cd24960d9c484859b11de23ea7bdc83f1d9e240c2b7880305ea064c925923311f5362e04d80991156027c6c5827d24b5362e70880c9018e025404c80971b1635dc0c9830911a23724266836691c3485c41487eb05ea238404d809924b620fc2b5827d24522344910819310053cce2fd84fb1f91238690b882911c21fac4608f7b107e026c04c913511f648947998f6d121209f417a861b0e2e1c443a986d10c7e496419f85e92479496e89a88faa4b315cc13e856b1e661532912c09b012a11f41c784109ef7026c04b846508d213244684f6d85ea3d461a68e2891c3485c414883f0fd638444704f3389f623c2470c8ab1182238406580c9017a0254017801d013200b444d83a308ba10ec1c88f511eda3774119829105263dec1338f329ea310ec1c88f51061a3aea73dc097012a48e4912830d1cf637d2923c43d0b5d35f69238d8307e635f2923c3f507ee3aea6d2c02b003a369409d8133242b129c3094853819200b411d48299052183a427c43f21e520a606580c70bfe13823f5c829248e214c914884f0c3648543c6871908ce11fc09587eaa48f491c3f55257a3ce13a292ad1bd1169491e0c98829242a186c92352538c2217fc27152518c36064c234924f8f0e40bc25e524d83e20612925c09b013244d2477c34d11dd48e66b8830d1b1117662ec871908f9485e91c9216a477026c04c856b226a1ff28a4c571229148e691c861b24760ccc90a884f0f0e48a481788532493064c86b52478f0e491681790d6a487176c2b152418ae618a291dd23924761c6404d8097025611fc232846906661324429523f8ae648f61a48632a477186c3c68333242948e61998828a44f026c04c8569226a20d26d2cda11b4a0cf491352378e66198a91ace21035635628d8d1b10c3d489e04a8097244e369273dc1af1cf548ce13e92209d9f026c04a8453081d389613e8da181323b3c6d081ab035a38926d0cecf012a02646ae81a91b41452604d80990ad64522918c46908fd48a604d8097245148be2fe8143024e127c916d02908fd48ae364871aa45311bc2645227a44a0c446fa8e7b035e35c2912c095012e3b3470581af1b11488e3b986430b5d488630d91390689487e2b5827d068a153490ec7530dad3b3e04a8099012e362c76781af1c19234e469834d10a5462620e9188a33f467c2a6521ba14218a2904c7730c8616ca8a4d13511453b4e04d809922bd20e641c88f70ade20d241cc5670ad620e2714c61b2291369604a80971b1f363c9048e29035a36926c7cd8f1da548662b6878ca42f0ccc3f55215813602642b5913510b5484e230840ea423191423f520f835e06a46cb520d81360254207520b8c861dca8b3d1bd08f9384606391669b1f38440d78d8ea41306a40d58d609b5f06b46d752078586081c11a5205a0e20512901c2bd03fe099c11a45c78b8e174c24e52018c2a15ac2bf873f0f3247f28a4c56b04fa4522106c20d041e179a8ffc4f109c118d603081f90c6947f62f98628a3f703f48fcc1cb01b147de07e91f5839a03628f9c433075d47c615d90109a5b47c4696824d1e8947c6130824704be34528f7c57918191e563ca8776a3db0fd41f98d62a3d7190c3bf50c5a18a12f200cc6fd003147a607f80f11ad1435615482ad1c91433e14880a1219e43528f3c73d0f19479604c82c501b1478e083810b1aa9478602c80368d470a9c16d86a321a9477e2108519074d477606b80c523b708d48ecc021010947362d482dea06f073c08b81549ed703cc05448ef84fa15dc7b548d78952184a45ac46708fd1f3e23387ce9143189c27487fb8e7a1e7a3e7c62708fe1c543cd43fd8c02183a09ec111033d04de09e801f026d0d0e2bb8628836706cc45a88a10ff60ff4477808f011a0d0c46b84a90f9e049c23381b50e8340dc23f43438ff6023c04691a50d061a1c38a87210e82119c80a834309cd06ce3fd83fd11de023c04688a10946129c46b87cf03ba41440d986810e6d23ce1c7847c911317842844343868623cc2fa849d076622228e3c46f091d46ee1639010a373177430848e98ee6190c2db48e786fa0e8a463c5db0a1522861fe861311dd20c62378490897f159c8dd43fd87fa1de439488e911421ddc7de834311e617ac30a808f01261cfc418856b11ce188c25f8573118e0f848dc51a788de1252474c3fd0ef20d0c4798615234e1cfa40ac46f073612521fec889068623cc2f591cd11ae182c29e88150a6e23a417485c3238e10dc1c78093011a476445a839b1142139c1fe87010e6d47668e3838f23b21c4480a51d9868623cc2f588890c1614dc474853d102a474c2b98fbd0c45475e13884fd0596167a8e9c2e90b79471e28491c709fa239a8e6d1cd1142475c8e9850aa3af0d0c4798615011a024410888310ae247567e082a0a3a70d0c47986150126024427c84fd11ce15a48e8c7730ea615428e7c5e10a16142402c837f074547361a188f30bd6182c44485370a7a23a440a91cb88a6472617485c2a38f1444108850909f2024c0468091106215ac15085510e9a1ab28e2c3e10991470e1cd850ea383114c27b51bf88fe46f638c878ca37715dc2a751b98ad6239c8dbc4fd0ab946d639b84e6a367140401b51b18d0e06d28d7c43f235b) (ReplayFast.packedGroup 6 0x46c609591b0a5a315e47df50fd81ce43f2141c2a70505065e1558196a59f075c0aa50b5838642d288dc24d223519660308658a52b05ac94a52778be649da839c24d20e51aae15586aaa39b03b48e6435785620d5a8bcc42122f119c615a86708d4f0aa435352ab81f61e5a93ec437255549d6084927ca4d30ef49345273a4e649d28fdc2bf23f547fe0e691fea307010c8c15177838a45da758c56d1d610a0615882808f1f03a43c74789883a1e223c1c2b30f054ade13492b687a3105c1e8529983a64a62942c1d3250949fe021927e82db07240b650cf83aa433a06ec2cb0475029606e80a4a44f15c491348058c362012893c047224d06860e981a09f8b0b0c7e243eb87d60fa423792cd86fa1252965c5210c6d4b2604780911e954b1e21a82c701b14b1621f84e6a587186c3b952c19f820a7a95fc12911694af61ae82d8846f07fc11b5187a30e089a95dc15f21e94ae62f28328a56f012c86d476584ce1d9295ac15322ae062a959c0f5015518de8c38636a56307e4120822289bf10d40ec863109bd0b4e0fe82d29dbb015409d4daf963615bc6244d999b3236bc76e52af9bee336c0ae8cc6a55b17e42f785f519014aae1dd928298174aac6058c04a55715e42bb8bfea5534aa4295853915294aa654d852f180549ae4c5852b130940269359008a4e3353c935d27124d54a9e09587cea1a3058408581ab01be4342952c1f9056a088a8bec0ef22f94a8e0e9813c9f7f17ac7df8622a54325ac19989cc87a30ddc1f983d0a043081c810529f856a0c1c83c529d81ee022294dc16b01c601ca868c1bd21a245da94cc42d098e137a94bc50307be157294ac1bf21bd165e0ff823a8b2b165406b8596a5270af411a529180a6029a702ccc702c63812947c04d010544ce2909132a51b11a423e423f83f208fa945c77925131c4c80a51e7a3ce13b2943c4ef096e136a942c4c7034d36660d781a91b314a0e94183c107863e82941cf91078a3e52940c1c521e949fe0d780df014549f602181ad025919e63358678a4f7142493cc5e1092949a61dc92688edf009400d813b094a04ca31ec3110edd12063898480889318f422452778af2148a93acf9307863e92939c3b7077a3e6a938c3bb077a3eb2937c1fd21051a561578694847f08fc910526d852634626a4cd4907ee32d22e3c5c70a4549ae7cf83c51f4949a61da8d3aa4cf1be434b50f5856a43d276bc1bd1aa519560d786549b27364c76b81ad1b51364e0d781a91b2549962f5862299c30f842ae4cbb86f20f42653c13b030132966528cbb194606ac65c4ca5994a329c0d68ce0994b06bc0d48ca48cab028c32a812ca30f005c0039186a4c70e3c284526188ce4122814c467209240a445a525980ce019492c517f86ea45fa92fc23f048634aa92ec0d1019a48dc27052599bee49640b3925b82c232da92cc0671bee0194666cccd02ba32ea929c025003604d26fbc16b02d2058c6fb503fa07e43c6878879e8fe7057c0b28e028f871fcc3e15243a08211f291ec7cd074a1ef291cd23906620cbc3d552398f660cd440452378bfe183a919c0692466097c12c8f18a46701a40328d0904a633e2894c5f922524122917c4672092139c38e8734a44b01a4033835d064548861549082a0e7058c83946378c6e089290bc177029d48360fc9133856e089287ec4450e1744cc38546fb809a021a374c6e90df53ffe7ff83b0a19f0b2487e5077881241be1be83e68ebf06fc83b4657821206b40cc42d98c0618ca0cbc33d0522195c0cb800500260b6232bc67d21021aa432b8281000e0282355c26105bd0b6615390ce85af0e2c2f3416d82da053a169c2af04550a0e03185210126151c0fe8283210608943af869f05ae1b942c2428385a60a0c35590890dca197416c858485a70b5416992370b0940b61d080550a1d3dee217855507160fa27a3c6d90e5e12f2396c7530e593c6e0c9921e8f871e9409587c28fe7049409487f29d6b019c0a7802b01b139ee0348235005a03626d2c941013e243a6c5c61905ea064c8164cd18bda182a477c5eb0c15239e27e913523761572470c3e10821234e285850900b2239a462c571013e22ee3b98705080522c625288309147014c056487f85a216c2429c4a70c21211e39f85cf08fd20a68378076900b185430b887f1da621d23f5c7eb100a21ec1998846900b1fac40288289087151c7a3483386123c6a402c8470fde184c25184a910d6210c3dd47eb8fd623844778853100a228c30888cb106620d2451c7e7094612a441687b11087119c91748338a82384406580c9018e17fc419859f06ce210c2bf834d1d6a0c347a7480590a6384406480c70132228c92587fd04fa22c430885ff06ce20141a68d8a916302f4015801d0132128c25481350f52020c0a18dfb02d23342451c8531c22032c06388b1096e064c9298097012a48e404f802b003a026425184a9026a39ec27a924b241a228c3e0827d02863a02458ce11118a22c413e924b1175232e04d8099248522ee04d8097119648a426488bb08ca1774917861109521f42462c34d11a6369404d8097099a132446284650bba48bc30884a90fc1234e91484a31fca234a6d2c34910a6234c2ff8da509e21842458c85305ea384406480c701320cfc36a87151b160d9c2ff84cd0c22128c25488b10f923aae09388b49b17))) (q (q (ReplayFast.packedGroup 6 0x516e13e833ea7a303049e85459a83a16f2a2bd41d283551560e7814ea84313f4285942128a7016428453d984020a32101c5e304064f62702ce0502d2057466d518f8062463aa28c37d006d513e1f684ff06fa143aa26d1b709fa5094a25c021006a4caaa24c337067224fa1c4c38907cd511e08d8154a29f125424b85dd0bca11cc7dc84a503fe0ca48a78324a7eb03049fa54458ae6157aa21c2c904694e8e9d184c8a8830b342cf5427a84e2d02a1fc4fd236e158c1009424a87b0ed46a2543ba7861322a1cc46d08ce30d2a1bc53315f950d62b88aaaa837170ca0d85bca8672a6c563843b155150c66028533153950be9678180a85b50948db542b865250a608d85e6a84f321c13e8be0a84b158ca11c58b050d508627e856321c6142aa0cc2f72831102e029840aa83f075c0c4541d818603142cf541b88521172a0cc2f9006d505e213845ca82b0b2c11a541388da4122a08c5e50649502617d85e689bf137ca044d2d9a5a0994130824f1a11044e08981150bcd503e17c8324a81b4aa454c8c010a663032a05c2f305e22d1aa04c1d70645501e0fe90b4a80b0b0431943d7881e462c1eb8ffaa8070cbca00c33112794ffe2f585f1174946e68dc84908893105c22453fd84ee428c13852418bd61e6492053fb8bde466a9fcc6150c2e31329fbc57525cd43162fa846d218a188a9fac0c509c5115622a844d01b14fce27d854ca18f076c86350a78b5a429a9f8c39509294fbe2eb84bca7db0ccc54053eb81da16a415690a6a7d315cc2a653e188da4f8425e53e785e217f43ac53e5887e479a9f1c46d0eb14f869b3849e8e5b1cb42a5512d80d644b29efc03508f14f761e783faa7b70e1c1d853d98a124f5e02c821ca7ab17f424f53d3818a13829e8c0d508b94f3e1d28fa4a79b035c26d53c7a78e139a999c7370f324cca9e5c2d50b6141068209014a79312b430953338bea4cca9e3c73d0ed11d863a18760a6834d0426453c58c2a185c643484789ce1cdc3898846a78710b41f453c1872240529dfc6170e7d4dee9bd91eb25fd304e38287169637304c2b885691635304e609856b160d4ef6010803507454eee2e4916698c3185c63053b9843614426d7cdaf0ace15ac58e53b78ade466a9dac5010432143a9d9c5f70c514ec622082d511d14ebe19b8a92a75b0b5414e53ab96f60cbc55b53a9866629ca9d3c33314ed4e9638e9048a74710b42705213812a026c05e80cb24254e861998940a73f17ac2f885ed17354e760a78322a61f4c3c86b539b89f615d42a6539983b64e5e1688370a72b15dc7df5393886a3fb29c8c0c509b54e3e21e88baa71b186430b8c5ea6234c44208538b85760a229c4c39b270f0df41f453758aee4992614c33326e92cfe614856b0ace2cfa9c2c33925412c3e58785690ad6159c588536fa6de15ac2b38b3ca7074e0c2b4856b16254e0e59c857118554e062b5856715d94dfe8789264970b0ccc5c2537d8bba121c3064b2d8ace15ac596537b8af214ac2d7537986662e2281dc43d20754dde102821ca6eb0ce44b04c618c2a186463053518c324d429b9c43f013e0ffa9b8c38b0a114dbe641856f167130a6642856f16752cde64788c4961f2c3c6148571166d4db60ee9256a6d70df41f64b0f8ada15bc5875369893a4d9e390872aa6cb17b48cd536381e61702855c0d721554d8621d84e6921f0ce4487535f8a020864285535da176104a9adc46f265b016402a8494a02f405c477506ba65a41ac9a9531ba636182a9acc4f90a114cce311933309cd4d5e0918300a6ab1e347e4871905fa11fa9a9c57f0be6188a9a8c46922cd255e578814312ad4d3e19b8a6aa63f438498f534d8e961bba865c02121954d2e3bf87490a454d2617885fb0c7d4d1e8b58508a68b13ec2bf92e6a1cf439c2dd51b38a22142c1cf91b2a6870ccc5b950e1a1c2170a873d0e70b8549c639e87250e3217d42339270a6831774307533f8422142a994c5d7071e4ca41805339a6721e3299ec12912254bde97b8300a6771a143aa53398e324afa99bc4530b754cd617582e301b14cce21b85730b754cc602880ac85af0e2416b532f8ee61d4c996c4fb0afe152a200c09f0801490692085baa6570e8c28753298422144271ace1f1c6a06ac6b752eb88464baa993c42307d14c968de8484a64704ac8df5321870610ac1f4531f885e167a393c727232d4c762028423091e11c423783eea6371de43948fb4a63303141f7531786660cdc4e8531586660cdc53e531386660cdc53d531187de108c20952cd813600dc09992cc88c713a4231860a822304440995033a0660d12987c72923694c3619b8ab8a617110429d85aea6130e2c1f753078f3e188a982c60306494c0e1c5837d0a114c0619b8ad4a5ff14ac668503da07a18a297ec5370c154bee2bc852b0c494be6108850ea5ef175c23f52f588264bce07f8460a5e317cc2bc8622a5df04ac0948924a4e311f424e83b309cd40268049270a06311a48cb903108f91c9e39391a4a5db113c975c42f0b814ad695a8188a5d30ce419b8938a5cf0e94291455389f615fc2a952e5825622d2971c7190f0223ba970c13f093d4b7e09583a51cc94b76527812b189d4b6e2bc91fca3a3185c8e852d98c2a1cfc3bc88eea5af1de4305492986660ce419b8928a5ab0b1c2de47cf869a1f3a969d0d30c51) (ReplayFast.packedGroup 6 0x13dc2138185116212440eb84e30bc2046c87f856302aa45ec95e4dc38d16194c7518dc302de49fc723459b83b64a3c09f84a509ee415c895812f037a08f4213806509ca078c346868b0d12422c858859b20fa051400680131e9e0dc413582e905c20c8c22f91130fd60e5420294871f9e3f74773805f1d420adc15a8f8e9d43088c32d8ea11dc53d3e24581d9027a3bee0ec84271df610147a74efb83b2109c77d8f4f8992138ca4486311e7b4af43f54efb884e117c04d8ff323a5166e947813f094a13dc82b912b025e122c21380650606166c1b881d90fd64a8ca438ff31df610148e9845e9df713242714ee5861a3b92750c41d08423bea2cdc3030df204fc82b842700ca09ac17482e108be0fc41ca84050fd6521c14580d91d423f3c4718379083a0f4c2a094630b360c341848f3d0a8e3d3a471c30d11c544ae25281849ed303ec0444c71840e0b0c1194b15822e5152586c15302a203048a64011a32a0e9c008801721052bde1c584c90a1a28f61be93c2938f31344e384a518e128ee0878150941f0b2c11c448189022c4c57b85311619144e1658596888f105c22344818c1e184c3008ae109022c1c2538331128d12063078b0d0c022b8430985e90bb6119c2898b0b0952251c57b814302520e9425085090e3e0e3c24045138c1e119c3008ae105e22c342f49237162a185457b912924e2144c983491b88ce4b8c23f438b8bc213241c593c290ab10b41f3481186e221543bf421f843e27743108a0f225628fc174881114820ff451d860f0b8616f450085db08520cc41a6891b242a28748f983a5043227c4a128a3d28820a3413e8f68a84b1424a1284051bad1dae3b5852290230bcc10887f9102217ac19983391402246c1748f3923a6170c2b98429295a0d241ac8629217203643cc80fb0d8a09dc180831b292552b61b890b9046252b2895ca0f22562904a598a3b0a563efa17ec46705f952ee30a921aa25728ec2bc85f307fa2804198834d12364b6c90a87990f3628ac50e86d30e421d1c233852d074a1d746f5852922561282a5cc5730c4952de97585890ab947f62c4855e9e73079c73cc35b06e1087e4ee94b5148217ac31087f91022475c51f94b3118e4d7c285851109f2178c27e84ff147616542958f3906660bfc5008e7900ae00dc0878329064e087c1a4852523fa1d243ce54b5918e183aa59c5791475475e17485c30b7a142c21491d6a95b0c8c1b88feb04ed45be1998a78a21701646e8510981da442232fc05d0cbd23fe186916e851703ec03281d92215083e1458287041e1572476c16502be37f246ec4fd0abd225e2c385bc9013237492e8809244a218c1978821295e237492e8809244a218c47f881101a202fc035806900ce225c23088ed088252b2a58c36d030152be0348065295d202646e881106660cdc404485f8b0e157a404c5ef00d2019491288091092415442f94af85d209daa56c3a51d7e0c347a954ab894e3f92a54c7130de5529e46e9225292a529c198925d0fb1529e92e8862a94b039403b54a38662218aa50c1890265527e2af827b1e95526e03480670645525619983390f6542be17983409e93119c24e48e386123d2246fd0af00e9237606880cd09c123561db8f9890ff04ac24248558c8621fa408c8d51022526c42a481180d2019c191834900ca5254408827724ba237c91282e911c64bec46e549d8c360bcc31f549ba4ba0ccc46f5499804a006c09d5495a92a0cdc1fe88dea423484430554978b0e46daa4ac32f10a952360ec8366a39b0ab48e6435783860d5a353c30d0d4d460e06f9182979b18545e64bdd8c2a2f720b6c10f02d9421e3008fba9e67185c79944b98c3212e283fc05f210d09fe13f907e8cab010c32a50bf860e4a92355c2ab0cc61afc3554b778782010403a4b6980964112308d0bf291a18445ad84a316ee119c5b4871f20922e5209ad01302691846a46861109ed523685f84ef1fc942fe5cf833916b642fc2778965291a2e7c5ca8531074a13441d78fa4a17f42fc4b2549382460602a48c057074542fe85f8b9f291b17fc7dd50bf8c2213dc2528b7716b6119c5b48779217d2da63898729099a2e0c94684bb071e0e441e6840d16d142fe8278b94a17303fc85c4611a17e13c4a468610a91f1294248548d8bfe42fe5cf81f1217d46a62c691a8a9170b048fb548986c20d7c06c5487894a07c427b842709a605540c4905700fe03641af935985c20dc217ec7710e2a11fc8b382fd071e4d647e447958f2a23ba2cdc0d301aa166aa42c09501361042a1ec09701361322939d2731a7a50f46a7548387523f3c2065481828e0ca2a3fc2cb0b7951f62ee85df024151ee1cd8508a8f30e7c9dc547789fe0e6428454759ba213220cbc0e1032d51ce288850b09fe0e8a669c16502b2334aa38c3a1277151be19182670a1651b62f185db064d51ae23484828053006c01483a29baf13f44698dd6a8d301fc13b54518a02512aa26c58b28be17027b1c27d05393cb602a821c9e4f2b348358ad28cd319a40964bdd8c36185c5ee4bcd8c32186c5e64f23873211c424a4dd7a87e51326dbcdb71e5a0a447914dd1813651426dccdb91ec6375c1498f2e9b7336e414782991ba136e66dc82911e4d519e21384e0a8cb14f42988acea8c70aec1455461a6060fa2a2fc2bb0582157aa2ec2bb050d)) (q (ReplayFast.packedGroup 6 0x13dc24684a5001613942cd81ab035e05641b488ed162a363c65c81bf00764a6c0b590f891db19a447681bd1162078c08280150d1a42744878b1183a6067a487ce151c321d9c65c48ed8cd232dc6ff8e03077626120acce0f03a62c540cf81591bfa041445846b983ae054a2cdc1db09ee1294251859a8d47059c334459b923a0ce4523415991da334c65e40d18b360b440ed84f7091a1294251800b06e20d240688159035606bc334894112b20a6417983011ffa0d02334c1db1bee496a0acc90f140d03460ed82d106e20764005809d020613dc24684a5090e13941ac835d0d4635c406881bb035619a47f98d7502b22c4410c89de82b311ec0ac831d221e1ae26bac47b062a0bdc58881588cd349643d240d183b613dc168837103b20d746b8809d091a121c005810306b21a8c0cf80d1062a0bdc811866900b2451a6b8c0cb12af48a427140d183b613dc24684a512ae0b441b8835903b2002c04e810301a203624abd2590f9903460ed82d106e2076404e84f7091a121c005810306b21a8c0cf835d0692128c068842d086a103c10785610b822c3c4ab85e7063a19a45888219159e1df45664b1180b20e6401b49578bb60e0419486b984120e8401b46a38056009417c80d90242132c0d1459b83b6002c04e82d1020613dc24684a500ce2c540eb90e502a600ac08c859b0d224e647f98359063e0364a15842d0a0e083c334469186360dc22cdc1db09ee12940eb815321ca00ac005809d020606ac34892bd0b36433c1b8469180ce3fcc1b8459b86e2046418f942b0a0e09d44ef400b83b601342cd80c101f603e427b84a5010e002c586814f05f20dc418f831b2856141c13846698d220a9c33446919dbe0bfc706466985220b6c35d86b92162194c34a91831c15056633480610552056435186911cd11a8e0d7828321da3a72348ce731c86106483141598552018404686910a421084910865920c6004c74c81591c7d1a4615480610d2206bc14190ed1d2d1a4671e8e630836418a334c6690d2239141418e9e8d230ab404680630842418c32c8f1c8cd33a9c1418e488cb30ab483091cc8cab07ec14786a28b53255c04f8b6f0286266a141c10702b103be01a80331b85002e0ed859b01f613dc252804d010e08f4077848d0946451407c84e508f60dc46bd800b1aea170414181bd02c2478c0f188b10d221afc2d486551abe35a48e68d6e8cab06a433445a99b2e36348e68d9a8507360c6b88d531af236140d481670b522482005c47b009a166c07d80ef01f2076c27b9145090e12342528087047a35ec1b884a3018a0304061806509ca19541818367099a18bc31885c100160a0c1438df920de196458881af008637d40b381e49beb1a3433583310259196602f81bd02b237d404681db035638d47078e191c1a106c708428383b6139423d81f7041208141068659037a05646fc906f1bea06ac71a8e0b1c1e38647068e151dca106c1414df9881e38041eb4df582c219a6199892282b306f40ac81af008619a40f14659811a37d40d780431bf206ec0f0868d0cd6059c096400b811a076c1b88105002637ec104820500151956046847b009a166c07d80ef01f2076c27b9145090e12342528087047a35ec1b880650caa04140098d751bf619647e282010017002c6fa81091bf30bfc73e400b801602346fc4dfb817a4b3401b84c927ea18bc1ae8dc385f6443a32cc00b020a02340268087047a03e407d80bd00ca00d46e1862f16d2082432c8df9837a041c0858e0f1c32387c704841b05324faa6e1c0c527ea132470093888cb3004c002808d1bea06bc0848e811d06196473f4d7581f203ec6ba46558b3603ec07c81db06e219546bac5c3227919562cd80fb01de03e40ed84f7090e123423d804d228a1294043823d1af6370c0468371018a019427285c11bf6408c7e281f7041a18bc6ba86551beb380c6ff8dfd1bea381c6fc841921aa06ec29090829bf708f4272847b1c02462c2668d75011a19547018dff1bfa37d46fd8e0700c610640dd8e1185224faa32ac1670ca938062af85e30a0a04849664dc383b60dc406184e5081e13249fa863106ba170410785610c2235d458881af13fe3f344fd4d7b83b60dc406080c309ca068c0cf84cd098e00c40828367081e0a1c1819135283a17046bd8d751b8522c60de88b09b87370c0b38b119c0638046fe8dfb1c0e0fd42d482911621370e32a8e031c0237ec84b8e068cab19540d789131242249481d891c9af735d46c18d531b0235e46bb8d850b52059c2a389c29aeb06f40b088b1a20e05122cdc1db251e166c26292a32255166e0ed928f02ae166c25284f720ae109c03284e51c2209ac17482e104da370c22f840b06060fc420288b10fd605bc7a780d90372078c34586531af635d47428e47060e39fa742c3071d1d35d61838d749af73a146bd8e951c8f06ac02280a29c23415c03283711c22076477d8f4f06b211cc0aa81849b87076c94781570b36129427b9057084e019427282e91b86117c0f18405037e06ec458816f1e9e3a12708d057084e01941b881d91df63d3c145846f030a38441ae84e29b871a3485881db251e129427b9057047a109c026806505d209b422f840b07e20e542028fcf1b8622c40b7812f1e9e0c8c3f58e47006e07dc11382230a3a0ad47574e479d364a9475948b1894a) (q (ReplayFast.packedGroup 6 0xe6c2474cff886a522a673c52d27ed338e02e805f00c6335216dc0a304aa0b6a66dcf3906ba0b641b881ed2351335e8ad90348dd317bc80c439386ee0f4c374839299a7015c2474ccba02a330e233902a99730d3417a833e984f0c1c6134cb7835e06a46c44c27856a08a248fc5dd2821243e28e801091bf108496547f7886a16623f9c2c705111e9621283ae8d871b0c130825b049e3c62361c6c30482094c7a246c39e62091c790468b83ae1ae4271835905b119ae33581ad0352369a335cd91035e3b520f0c1e11ac9037e06f8d5a8ca706ac707429781f63f3c017802301b202141ac9358850735ac70d81ab1c65079670981ab1c55078671681ab1c29037e70581ab1c4502960259376814700fc487404384c601ea005c03f00e9000606f800b008612340f08001014305840b58cda8003076c06f800b014a010c0f084e503ca1a343458653050619ac24684f7084e1a2432492a30146048c3f98001047a0624488890d05e60c0489a86c3123e1b4413e8f4b22963482000c7f303b6037c00580a50086078427281e50d1a1a2c32982830cd6123427b84270d12192495180a3052e1e9415287f711be028401d80010376338a46fc09d1b711fde246805703b6463ca5047a58fe6076c06f800b014a010c0f084e503ca1a343458653050619ac24684f7084e1a2432492a301460a5c24584c9013a0dc402b81d90312246409987a90f4a24348c784551b6e24541e79135123d1fce0ed80df0016029402181e1091a0a5c02b87f280030234000803b0cb633fc20e8d008fe706241b881330c6b00c4811457d806204ca14bc48d09ee040421387f305d206243098923066e242a051c0450142028c1f882970202117c1748189042a242a14bc045014244540468ead0afa0a5c6738d291a4e3f1408583790c6a34222bec211013a15f47e28db88cd7076c021848d1fb613da141c0a503b6010c24684f700ae026c2028fd102b2133c266866b0f4a109c099803105060dc481188dd1fe6116489b428389fa0a0a349c113026519ae0ed8043091a037c0f0800b031115f68758f4283c3076c021848d09ee122c02b80a501be002c033810f03ae078404d840506fa37440ac850522ae50642f3831f06e20a0ea2f910c83c3075c24581e1027a13220f0c48d09ee075c0878067086e015c0f0837105a204cc2be82830ae60b0488687f70fce1ffc30c923b24110a0e0eb842705064ad22bec1d700ce109c81285b90fd60a0e16c84e283c3123427b81d7021e109c02b813303c20a0c1ac9156852f011488a926d01410a0e0eb806709ee109c06c92b506ba4fd20f0c0bd11be1faa0ccc20d050d010e0cc816701be002c0528199008611ec272828303c2076c2d481e50d1a1a2c3358653025a49d40518105052e13bc8728cd919960fd49428cd6852f13dc65b8c271995078623d84e501be0664141804303b6002c2d480a502ca079434686490cd601cc93a83371246128c8238cb70d723a1a0ccc1db01be002c2d480a519a613dc251819903c2451401d829702d61a4a14bc1bb037a0a5c58a857d1c051a4e86f8337124519a673883bb1ccd078606f800b014a076c2d48cd3033233148a28cc1077233220ccc4e5122605ac6628669228a330420c80df162a439465c81050376078434586930cee1c3c0cc8445096e0fc41fa8cc319db10b48374cd381be002c05281db0b52334c676816b1225334e7ed8cd309de3992676c4ef198d334e06f800b09de331c1de8e74984f13bc0eb849117d311cc0a74539841a408a16dd09305b5029629c80a501be002c61392a3091a06ac7ed8be91de932f68459176984f029429c81af0356037c0058fdb184e32e470a83bd1c39309e6138cb783421242613c4ef01492fa667683bd1dfd243e12a807291db1a3c0f148df83ae0d741ac8d7122c51fce1cd845e8a73037c00581ab0a72123495184e50fe6055c06f8ced007601d4325864d0d1e1afc0f180b5037e3bb41b48eeb04be0b6c14882991dd2468c77047f3891a015c0d58133021e037c6768e87007606f40af88df03c514e606f800b03b616a41cd81af035614e2328c0c101aa117a29cc53912fe027c4a245a9894a062a0acc423270d029606f800b03b613dc251848d094a02940d79145035602740ac829703a6068c263840f0a7226642cdc09f12a915f61dd8dfe82b306bc0d585391315029606f800b035e076c27b848d094a45140d584e5014a056470a8e1919720a5c20c803b02d6251419b809f21f905660d7809d09ca074c58a81a3033e13342638105081e15f40ac8cc1198a330c1fa83a5184d05660d780df0b36380c0ac83030b51166e1dd8dff1cc2057c1fa899a8afb2c1404f8be8852f385470c83bb1971034617a8340814b03442b980a481a3037c8a2857d1f7e14c406840a581be45142be85eb014a1de4827860b01a314f406840a583b613dc25280a50b3618540d586d30e7e16ec4bc829712a5166e06f800b035e076c27b848d094a06ac29c457d814a037c00581db09ee1234252857c852f0bcc14b83448afb06bc0d585391312170c19b857b85d224b229cc16b0cd22c5465c40a583b613dc246914501be002c052852b0a72034619980d0814b06bc06f808d0f2a3efc96c81bf0afa15ec2d1856f0ada3314052805d0ca105663f988b11c050346068809d03b6) (ReplayFast.packedGroup 6 0x351c94180c103ae07640e681d31d863bdc7868f8921a24a446f346678892170a01ec5c3007a11267ef91a082cb0efc7cf41078952136201ec0290b76162487085c3011647dc24085a1201200f46a18cf1077e03ac69b810709b213949fa84e30fde3fcc0dc81d703a634346988ce319aa33a415a808f02ca43446584165a0ee014c0548d4107e21122083c5c30212041c3f78d0c821316ec2518109025b0f847bd88d28213239c8d041078902170c2dd90e10b1200a48fb8cf1020e074c27041078a8233a49a083e11ef6156468e81fd11a612342708cc103b204240d4867b1a6100f601485bb0b1243842e1808b23ee0f147849283090215043d987f108f6123424384e109b2398c0eb81d903a6059401e8ebf1f0e132477981070ab206a47b7812d0cea199a3f8c5c301161fbc7a982510b8643842dd87ef1ea600a42c491f71e12038c24091a100b21fc43fc82eb01b205ac0eb8ebf1fe606e487a8f868ff308748d047f1a34208649de942107c213623d9c0290b76162487085c3011647dc1e28f090f663d4c3f7d20323411ece25483c504a21eca3f3c937126224fc3e0c5f308ce188c86190488f67038c870848102d6183c30086b9291a3afc9408f8680531204032806700d201ac067925d00521f0480484a309520ff492984f1291a496491e87b311c63b0c66a83c51d7d1f0692e87c10fc7128c30947c18052170c92e861309521ef492987b186de49622a2c4ef0c2500a692e84530c26183c25185db00521422240cfe51da6161c66b85bb09de4972045c4810a8a022c19b88168a8b022c29984810a62203a139c23b04e512063f5854505d2170c24084b70f620d747f783708f6315142a491d28e830bcc27d8f1a8c7307c41b84549a496032c064859e8a8b222c449808b0a6223aa240c02b003a120409d92290a9112062a2854903b648a431c87b10fc61d04240880524ad1d06459889f0ff220bc233812b0e821f023f1c6392496222c45288f70ad2185c91488bd08ce4c8c3ff47d58c36185c43a46398c72026c04a8fe3081d18e604b809b09921194914808b1d9e1f5429888810c7222123eac8b70c7223623d8c1f10f611f0604f812b036d15162a285498116232429888828a8b152492585450ffa1f9c91d86170ee61acc3f782f31c520d241b882d105d23d8c10a87c08a8b025404b92291b42364c14187d50c2e15143c687710e32409c3f1812b264a4ca423f47e3905a09f443547d58116492c063833706661f4442d82e906e2170c1ae84ef28cd1526914924b0a9223dc3ff88bd0c2e36846c9812b0a8a4952304c12b1c691526045853710ce022c29b87f105e6368430d808b0a6e492c2a4827d1119152641c8d931b4248a40458835105a152430484671f911f063f188071c4a1f42141cd9905051ec63ea802b003a1ec49148d9d0266364c6928d1f0f811f4692588188f831f243e083cf24961f426c9c09b012a025c6d58d931db206bc6ca4d9d81160ce43d447b18faa007401581390116492c19c87a90fa21ec471287ba9b27026c04a80971b56385a68fc39b29091f560458d1f0faa222e04585370a56222a692c33901151f5619c87d490df186430d886e9a3f031c05e81f509e6345e1b785c28903452491384808e5b0f3c2b4872d097518e604d8095081e521421b838f2485064614982911c71022e04580cb22a5022e04581910c7220fc43d82f300da23c468b82e904f2084492591d311f615cc2b584fb04fa487c2a687510eae409c35a8803060206b41504d178c72364a201c09f080533ee2ce856099cb0ef494141918c720642655ce271b4606b47684903a46a38223d1cd9d1d9606b471046ab8196031c91484a309b518e61fe87ea8323022c1328822831f063c0c886388117032401687eb19f6022c11a83fd104632b4361408b8fd60ff467d883f11e2492c47d87a30196032404d80950116026404b887b04fa240c6728cab1a3e347468c80e10a321074692859f0b32345c2d081c30d55240e67d883f249623ec3f5887b04fa23c406580c9012a02646cf82691c02166448185751ece375414c8f2a9c03475c28585110b86180c1ae85e31fa60dc40b983269b3f33ec41f924b11f61fac43d827d019603246cf91d30b86167c1ae8371064613cc7f54d9f91e2492c47d80cb019202642cc89030aea367c7b94cfb8fd6492c06580c9013233ec1fe82e911f623c443d8599120620fc13e85751a4a3dcc1358d9f8a3a3cfa6c9c8f1120614b444d4cfb8fd60ff467d4d1b835a367a67dd24b11f600b4064823510f620fc13e883f1046007404c802d043a08541278f16995b0074016821c83c3364c0f04ca999f6346c654828f1959346e148829319f9345e04c8d1b0c623492683cd070a8e345a406c819100e09f44064cfb995633ec14c8d189bfb00d401982fa8a9715a430b846d079e4f9c3a8854a9bf70e6c93c91c29bf3185c2b4873e9beb00cc23a8dc3962213226dbc30d1161369e1ed855c9487131c7f6421f843e290a6cdca41025630fa0f7c45903dd365e0948a309b2300c411d4d8f8b1e16f26c6c2e3046209da6c4ccff0b75361609589dc83df07bc27b465981da19626c1c2f304fa0d126bdc5f70c2a0d3490d4d7599fe4af266bc5870b76335c2de4d718646503c8724d2988de1244693d2a30991348602780ac9a03))))) (q (q (q (ReplayFast.packedGroup 6 0x181c2594ce399c635aa6a0cd411b3b008c0424d99878636561d8837b1ac5364e8b48d6e9af30cf40cd4791837a06fc6a9831b1ac10ac608c9428801704046b48cf501b603e465180fd1aae35e46ad8091018a030c0058d650cea08d411d823d0f220ac46b0844b862a0c749ed400b81fa355c07c8ca302be06f4048805d020235a406d80c501820eec00586470c9e192432d870f0dbe0acc6b08d6f227a18c42d0844b09c135e60de82af20e505360ab815f029a354a6b9d0731ab535068ee83b09a67019407c80d89a630eec6b48d2589de35aa691c08f0f250f460808d6901b603140608d6323da2ddc1e086470c9e1b9c38783d1088a12dc27284da99d71e946b246eb877a09941d386eb00f51e4e0cf8d548dcb156414446df81220ac437642979ad6344414b8ca3082a052403387a51aca10742108d671ade13bc36f809b09c2136c6ad860309860c6416585e701b23dec2aa84570fed0a5e0bb82968dbf01b405b80b9082a051c0a483030dca35846758d57031613bc270862106aa1b7c32490b10f2533ae6758d6a8f0b0aa41578d5f0f0a357268ec4290c6213bc27046e58292019c20a841d0842359c6b7809b0c623fcc27084ef1a390a5e0b98cf51ad20a5c6b08317063e348c6b284210dca0b346b74d23870e3f3a68ecd0d031603ec688ccf51ad134368f48cf58832105c677c88b1ac90a5e14b80fb03150a5e0c581470292019c1818415052e359420e84211ace35bc04d80d905960b1c1608d5b1aba357c1238699250a3552675c17521c933a688791e0807301a405180731ab200e40ff8041006e443c6b14ce382fe03dc8324cd7837206f40dd8d531aaa05dc08b814e99ab35ac0bb90e4999b0c6c6ad4cc18a3a35b25e4c03f23112ede8ec8675818a19d2516c1ff04d208d2009c01304452436073807691b323641d348f787760ecc6518d6b1fd2358a475c2c7085e15641f480350511238e28c8d63076a477c46cd34d0a7d232e13590cb010923260a48326917b0ddc2408d62914b02449374885916e0adc2908421009603ec6b681b3110a0ed40418d631ad63fa40bb8d571aa603a40de830d20f12216025888501d2355c7f38d6a910b35b42d382b7116e229444248b7849635b2452c5210842427485883a7002e44ca44fc3731ad903b607682b704920eec46f4159880a0562449c08b1ad91b9620e84191ace35a404d828a8b0b224c6ae86950d3e1b942c285410a8e359c263900c912710c40ec806523ca03dc6ab81bd098a354a446c3a91ac920a6001800f1051222e1d48d668d4f1a9c6a946f79ac20dac6ab46c19f8a35721b9c37304c247321b9c3b9055a106435d86b70d82427437b870f23be45e4884837306f215041f893c31acd1bbe377864d23be002403b48858d760b7a441c1d502a621d4651888182ee35aa43ac3bd1ad921ae7ef82411ab1216e04585a50b4e35a46af82bf0ee920d606c91a9105f109c2e0482d85d6170c07d82789033206469e83bb1f2d20661d983b71a951fbe30b87ee900f38ec726828f1ca91ff63fe8238900b33d40b18e8a8fff1ffc149828f1af11ffe6b982911d251ff62cb82788ff34bbc4d247f18fe2049409489ee8fe32524095890c8fdf186430d8bc88fcf47b472f47b38f6639ac1fb8d688f670fe41f98d668e17039c38584468d47082ca254675806a0ec2333c0570275111e1f984468af724c4095890a8a8b07440904481809a0212224c4491e42099467c444984b2096c68a4047923a04a451640298c1e00a42408545008d04b6a2f81098b1616f2023c5dd084e3fe427093d103a64712014c0290c2500f630a861b176d00a62dd8589090200a40e984e10052074c2dd8589090204242714029807a170c014860f0c02011a085cdf70d463332023c04712b60cd41748a6e808f0cc4197857a807b16ec2408107094e04b49a040298b8611242dd9141007a011c08583b9077a199c0e98ceb03b234cc014858921c2170c92591f719e61fbc688851d056a093c0b0913e8ccf43842dd85890c26492c01480d9090219d2023c667228200f402383bd07723362023c667228200f402383bb19b9199e2dd86132496162487080290902075c33a80d8821700a42dd85c3228200f492580470776042c69a82ed1fe5042e18480290b76162487085c3228200f492591f7008e0eec67b81bd01d61064307860102c240940e98cef011e042c83f82b1056a348c7db8d14808f35342dd8613008e492c2c480290902183c2ee8667018219d69fa810909c1199e2dd858921c2170c8fb8f1302d6038c7fb8ff303ae074c7c58ec91dfa19d4184810b116213948c691c509b1011e8a0803d008e49a40548f99076e3532054c3bb076634fa023c5c30b76450401e86130b1200a424080f90c1e011c46591ff01063fdc7f9810702ee074c80e80a90ccd011e2e180f921c216ec00e804723ee3fdc7f981d703a6199e333867507663af47c28ddf1e0e434477846759dfa3e2c7648f1321a237ba333c3b507723e0c75d8f051dde43446ee403d8b7616242e18481007a3e8433390091a8e039c33a815709521fbc2708f5703ae07640e98ec31f123bdc15a911a8ceb00f401485bb0b1243842e186672012351c92591f71e1a15cc240867501b20bac3d987ef1eae05ac12687e68f67128c270467b87c24fd233ac03d0cce) (ReplayFast.packedGroup 6 0x1846668d528d4b355c06d8d5f00da040c0af81bd0606004c12f88ed028a4004325807b0d4a35b2476c105033e478a36ec23d002635b404586dd05ce43ea36ec43306a235921a7c64b0d9a191c36e81c502be4a541a7833a8d97106c15c86ec8d1b0924a5242458866004c16088931a65002634f907b0de2191c1d3800900f1071e21380fb1ad613bc2308065002635b404580d9038e0b946af41c79ada071c21380fb1ad613bc23082d10b79071e032842701f6004c0458d6b09de11848d484e08373004c15282ad1a66357a073c245049635647ef8d5e81bb039c0758c8c8027004c6b280d5075d004e06e8d5b0d1a354c0ea8d61056a004c6b481c91aae03ac0dc8ca3077610640e3868f849a18da0e3c0dd1982356a0dcc0dd1ab601840098d690d1a354c0e48d5701d610640e78d55011e06e40ea8d61056a1bb48588d6b02ee071c1818b0c8d1b004c6b4841901ba356c03081b9039a355c07581d903a635846aa91e3056a0c4404786ed20fe42c40ab815f1946071e06e8d5b0182428c0448d59047a4a92009c0dd1ab635b41278012821b008c04140138d1a004c6af81c7194603746ad80d51fbe356485f8d6103aa354c186810d13a51a360e38ca319c6355c34d90010d1a354c0b0868e8d1b35ac06e8d5b03aa35840e78d55038e328c06080d302ee020c847802101d30a1c6ae4013838e328c6718d5701d235b406e8d5b049606e406a80c1197a11842728e0702ae004c4768db71ac2078c34686cb060e309c295833a9b6f055c2728ce31aae03a406e8d5b03aa07446a991e31b6d23b60ab8ce31aae03a40dc88ed0d35381e06081c71946368e7e990a30a2132f62d0801381ba356c0e38ca31ada092c0098cbd05a209c2009cce31aae03a406e8d5b055206e406090a302ae0b7c35d908b216235ac0bb8d53061a004c0a2468f83b21a3c6b04cbd838e328c0608671a0ae45442884295852a359a0e3c1c71ad90a561c19168838f03746ad8251052a038c6ab81c9038e072c6a98d551ac20c447068cbd0ce24004003864b1b450a5606e8d5b04a20a526fbcfdb1ac50a5606e8d5b0372075c0ec81cd1aa60a546b046e58dca359a14ad2bb1aad037606e82951aae338c0e48e0b19451a961e183bd0d490a5606e829503b637dc651826b02c2354c0ea83709bef05ac06ec29501ba357c1358e0f1ad9377606a80c108c1037606e8dab81d20394646cd5719c6328a06ec0dd0d7619246468ca319c60b440ec83708d1f075c0e98d5323c645da06ec68f1c2e03746ac8fb71aba0a9c87740dd83fe03746b68d6f17930ab45e44c8d9ada0a5470b8c8d1abe099c6ac803f1b45323606a80e52302010c6b183bd0d8313746b2468f852a3234651868f04ce357c6b680e50d82191c8c080431ac60f141de8daa8d830a543478267060619b465e8e788d1f323465183031c2e356401f8d6d1b46191c33686c10d1d368e039807901ce0f0c1de8d690d4b368c6b1468f991a35646b68ca3007e0c0c70b81b90cda32f46ab80e31bba4a6c6a9864b02921a3c36681e3067613943524cbd8392071c6a9907d1aa91b060e581d503a2355c6fb8d5285b7039415582db051e1b02646c29519c609ac73c49d3875e3592352c607096635aa14ac1d7052a3842339c1611aad0a560608021010a354c65182950ce6354a14ac1631c22355c0e58d61038e478c6aa8e17191a07dc0ff82071ab2357419e89d3036e1a1c30f8295050232f435246739946057c7038d6f1c2219cc7044e079946057c07181b919de381c70e8003000a00fc83f8d59055a0acc6af91f11ab938760af8e171c0e038c0dc8e1d00e600349024e1d9c1a017470b81b901c6381c882905f1aaa0ae40e88d609c2f385c709426184c2357a70bc23d0182034c8ed4e139ada09946514e1181a608d2707c1d703b207346a98ddd1aad38360b58d570392382e0b18d5299df108420f8cee9c1337746b64e078606034c11c4ddfa40e35726eecca304ca35841848ca301c637746ac803f220a377a700d1f31ac937de84c8d5491c7238c6ac82db051e37be7db8d5c9bbf074c6aa4ddd83b6480c1b84bc98b4e0b7a471c1db0eca0dc246cc30304751d2e0208d948d9f02146514673840e35740ff8d59005a009c6b584351fe618c40ec800b23fe347408145ab854e002c6af453f83aa055228ac08b0a2a358429f8d5d017202c4152810121f61dd421484231aca35bc6b3851906f216ac651867318e21d9411e8bc91ab119ce18d8d5302c61baa2d5c2070935145615582b90a2914fe15382b30a2b357c6b78101085243ea24dc26b252512666b48fcf1ac90d4601f83c5121a19343a584351ade169428c853e844f358c1ba88e283bf09ac44f8d5e821b07e46608226802b018c6718d57037a058420c80eb1bba356c1848015021a19cc84586e30d9e1a3436f833b03be3574103834f011e02ec15582b91abe35bc1359414869f06d433f8fbd0da23d2c1a7835105724992086cce31aae06f40318145001a478c05d809703a60aac15c8d5f1ade03e4888401599c6355c075841902c206f464690010d1e051483e81df0936126400a810d036a1a0c34387590c3e35b428a85ab077223626eec30903f2090415a82230d3642c480086ed001a05126eac26b06e136766ce8fd49b5735a46d1cfdb1ac93686026901a9b3f)) (q (ReplayFast.packedGroup 6 0x3ec3528ca2850b02bc6a9808f038202d402f86ea850310946b4423f857e0b146af8d5d1b56092445241fd815e354c012802b0026456c0808d6121f60c446ad411784921a34003822281db0944414907881d319f437190d8815f00cc0768d6f197a03a40768d6f0582357c1658d5b048e0b346b082c71aba457407480ed1ade0b2c6ad8061022e35541668d61058e357419e81fd0582357c6d580af01ae023c05a810500661a5c85890890cee1bb4142819b083a150411f40ed85021a5c07480ed1abe0af46ad82bf1ac20aec6ae83131aca0c1c3c1431381d2035c1d54281822e355407480ed1abe0afc6b082bb1aba0cf415e8d5b03fa02bc06b80b5020a00cc8448677050a066c2a08547047f12dc1f78d6681db03a406b80330ece041408b8d5501d203b46ad82c91ac20b0c6ae833d015e36ac04780b5047e328c02e8421017642040cd84b70dc2097c16883530cb218846b48fd706e108fe07480ed1ab60b24671939681db03a4061801f01da08f412486ce832b36ac290823f1ab2227c4428d6881db00cc24c80611b5602bc07481171aaa023c05a80330cc641b40768d61015e045c6aa808f01d2035c01983b11aca148494f40ed81ae0b146ae81fd22661d9a057c0e901ae030c08b8d55023602d40198025005602bc0dd81c31aae35847f98ce323f60b246b78ca31abe356c12483b11aca237c07683b71a6235a46b58d63282e05d420284c90d1503a601983130ece06546b7873300560094009831301b2036c1408d6101d2356c08b8d55016a148421086a91aae06ec44046a981b6338c8f488f711be328a0cac73300560094009831301b2036c1408d6101d2356c03081171aaa023c08d8119016a00cc43588830a82309c6b386a9199a179c2ab83671aba0c0c0fe91010d2e42c484486f90dda0a140ca8d928d53004c14086a91ac1309e2aa86a90bcd220e4358313050251046b04881811e41e40088303110521ae14086311ac11d9e1d88d648e6700ac0748d5b06261af61878d6c8d5318b418f8366862703a46ad84b906260d5e2188d648627109c6b480e91ab618d41898d5d06ae1a3e21a8d6e86af07f400f91330a421a7c378835706f210b46b3463581ba18d225cc8b71abe09344358ca2862710540748d5b022e355405a83130376355c21a8431084e338c6b78d651ad2328c29088f70d1d0c4e20a80e91ab6018408b8d55011e02d43318733086a35bc189842b084635946b484b90a8245e46b644b980620a221abc0c50ece328c4408082862710d401891b705110a06613843505010c3e009824b04a2357c6998ca2850300ac012801301b21af48408c27191a045c6aa81c301d2356c08d8119020a00cc0188ccd0502359c6c882891ff6357425b8d78850300cc61391691aca323408b8d55011e02d40e180e91ab6018408c811b0056009400980d9199a199437e86630d521af43709081020a00c41bc8cf50512167c6ae86210c5607f419e83570502179c85a819b06260c3c27c856b097133d603080130a820f5425b8db70bce155c67a4db78c56138a6c9c54107aa0de465e4d9180c215042ac8cf5a80e3572666c01322d2359420c8d69199a10746b34ccd999a115c22c93c30b0e138235ecc27191a045c6aa81c301d2356c030808f016a02ec67a80330232046c61381171aaa070c04780b501d2356c0308c8d017600ac0128013082a036435e8d69221a03ec6af8ca304920b7c2d091691aca10746b38ccd8b3216742aa862b0bcd32f68b48d64991b0094015801301b6037406c84291ad1309e012802b002618ec6b780e91ab6018408b8d55011e02d40e18cef0cc641b401983ad1aca1484183929f256222dc1268d591abe1fce7ef8ca28933106c21084988dd7198c371912281d30094015801301d218ee06d80dd01b218d62138d6881d314546b28063022e35546c8831b1ac2070c08c811b0642179c181808f016a03a46b786351ad2106433186e30062448c6ae85570fe518d608b8d551b220c0c18d8d610a2a35940748d6f004a00ac00990b908520364080869081d3018c0e1808f016a00c421086630dc6448c074455b884208f40ef8ca3077618ec28c8d6c8a2b00cc1d642af8d7e2f2205ac031054a0abc05a823a8937338c13580fb00fe355c6af8d6902c216b41dc898885d7004c0a284e11ad613c433942b39ad247a408080fb1aae357c651815f077a010a05ac303056635bc24d8d6505d60abc05a80b1054a04140188235047a14546af82ab1ac20c6c6a9855b194609a48d0455b82c60514800864b10ea01ea28ac013240609ac6ac8ca31ada1b7428a8d688567126c6b282af017202c4152803105720ab46b08d5f0566359c1bc823b0636354c11a826b194635b40b185190dd50ace15782a5006208ec17582b31aba156c1568d5f0572358415780b1054a00c418182f906360c742f38d53023e355411a9203047a09ac6ac8ca3007e058c882449b855e02d405882a5020a00c431a8303184e358418d8d53191a35bc15982ad1aba357c8f88d59046a126c11e8ca302c600fc8928144991b00cc8b44c2780660ae46c94635855e0a946c842eb855e0bac6b782b320423572175c435055e0a94012802b0062004c06c82891aba0a9c6af859905d608d2157cd5b056a358415786351ab91e1615b8d6f002610a43c248ed80be) (ReplayFast.packedGroup 6 0x10ac6b78d671ada0f1412e85a50e1645146b140e391260376009800b21f502ee9018d588173191c336907d0169002e07e8d5702d6480c6ac801701723edc6ae800b259e354a05ccd6d020235a407e8d570f22480c6ac805d01b6005c009825d078a01ec32480b91aa60c6c6b08d230d9643946b782970dba1b7c6ef40b981b604046b483c52406356412e807b0c8e19b407e8d57060600fc005907d1aba0d3c10390231ac102ce27e850e81631a9c651407981c602e46ab4009811636ac6af80dd1ad2004c03680750eea35941de80b30162354c705910d00d209946ad851d061a002411440759946038c6ab8dab1abe03746b480db01ae0b0415e82bb1ade356c6ae851b04a21a5434f86f100f2359403a837906ea359c6b184051ad613d422e40799946038c6ab8079017302e40ba8d6a8173005c009814e80f3354c6d58d5f057a356c12882c11ade146c15d8d5d0d2a41ec323869b20020afc6b080dd1ad2058c8bb800500f20f0c6fb40b5a356355203ac3bd23bd01c600980690c9a1afc04580d921f60b2c6af8d6f1b56098c5e4405f994602cc05b80b900e201d4009805f015f0b048864075802e00b400e802f0136359c20e8fff1ac901c60348d7280bf355c6518d5f00be105400980d900e2356c03a86a51946057c05980b911c501d66ab8ca3082a004c02f863109c2004c8cc913c80e302cc05b80b920e5017e16582cd1ab618f46b04017806614546b280711aaa047408f8017082a108420e84191ade359c6b484c707de15542f3862b1a4a4a6200bc0751ab614546b280131ad6005c06e8dab06a635a46af80d709de07f416082bb09b635bc6ae852105a6499c0a040178a2a35940578d531ad601d46ad80b5004a00ac00b81bd038a355c6b08ce3050a328c6b7805f230a35a447b824d11bd017e06b835f23fd005e0578d5300ea356c186805f1ac202bc6a98d6b016a041405d80171ade03a4142867320fd017e28a8d65015e354c03a8d5b062202ec00b8d6f01d210d466080b500ea356c01586bd20f1005e05d80751ab601c46aa85151aca02bc6a9805f016a0414012852102861bb483f9079213a42c40ab88b70456357c00b81f922260e9c6ac8d690776403c65141438a2a359403a81431ab502ee03a8d5b0a2a359405d80911aba0b1c6b781438a4206ca05dc0bb1abe030c03a8d5b015e354c02f80b5020a007c376907f2162055c0a18d6f058e3574880823d0492020465141438a2a359405a8521116e08a205dc0751ab614546b280af1aa6017c05a82c1057635bc6ae8521012241a4169407580ea0b0c6ae82cb1ade024405a82bd1abe36ac0578d5300be0b246b081c50cca1bf40a0865b0d12198c37180d7002602ec6ab81c509b6138c272862103c6050c1aa414180e2355428a8d65096e131c3c48d66817701d41618d5d012202d415e8d5f1b5602bc6a9805f059235840e286650dfa0b2c6b780d700e2355428a8d651ad613c411f8fed1ace12dc3c44075832a0d4c0388d550a2a35940578d53016a00c46b58075028202ec6b781df1946057c6ab84f1047e359c049855b046902ee0578d5300ea05040a1835300e2355408e805f016a041401880e9086a08ec05d900105d618c4301832680eb06541a980af1aa602d4082803100ea328c6718d57037a077c6b780e90335077e28a8d650062077c11a4075815e354c0ca8353016a04140188075033606f40e286f6850b10d431891fe847f10b452140758a2a35941dd80711aaa00cc00980930006359c03a842d098e0f9c32784db07e21c3c27284448337236483f419586a601c46aa85151aca02bc6a9805f016a009401580131ad246142138d5701b206f46b584ef09b6131c6b380930cb6191c1598d6c81d300c404880930dca3572038c0e900e235bc1898d5b015e354c0e080b50056004c1608c8d032a34cc8398ca2832b01c434740e9815e354c1898d5b061a357c0748d6100e235bc0098d6b227a34742e140e981d236ac0388d6f0626356c0578d530382023c28a8d6500be02d4012802b0062004c0ca865d0cc60a1437c86e31aba10d414480d90a8215646b3837907aa12dc9fa862106a9065628a8d65015e354c012802b0026105420c80d91ad203ec8f48ca30c7a355a074cdab00e235bc1898d5b015e354c0e085151aca0414019801301ae0b341638d611aba0c4419e80e9050a066c20e84b71ace0fbc2c984e280e30c4c6ad80af1aa6070404785151aca02d4290842107560edc6af8dab032a01c46518311047e35821dbc3ab01ae14546b283131ab602bc6a981c1020a004c15d82bf1aba358419e83110f0601c46b5869701ba19dc6b4928703350eae1a980af1aa60c4c6ad830d00e314546b28421015e354c0e080b5011e017c33286f10cc641b41898d5b0a42041483f9079045622dc00b81f91abe0e9c6ac80710fe50d4e012802b002618ea189c0250056004c18980dd1b5635a46af82bd22190c4e18980af1aa60d4c16182c91aba3584184828486a70d4c6b7808f015e354c0e080b5031a14546b28031002608ec11a82f90ab604846b484771ad6109c27784da86a7023c0578d53038202d402f818d062602ec800947d020a00c4165823b06060be421a82eb0c620c9a189c5151aca02bc6a98025005600c40098415084210646b78d69059642e4886823b01b2))) (q (q (ReplayFast.packedGroup 6 0x4c03591e51aba038c323907b11fd002605b8d69016200bc6b2806b001200546ad82a90022328c12480170026055418180e30c8e41ec88082230452357400380990752137406c8d671ac60b1c03a8d6e81c702dc6b4802f1aca00446518009002a356c12480dd1b29003e05b8d69016200bc6b2806b001200546ad82a90022328c1248dab0026038c6ae80e71ac601041e080dd0cbe191c049800f20f6359c111842b23ca0c1c6b040e7805e35941bd802f1aca0ec4017835681c702dc6b480b1005e359400480151ab60aa40088ca3049236ac02e80910dda192406e8d6306f645a40cd40dd80820f0448640b7805e33aa058ccef1ade3804017c017002602c405b802f029e0a5c0aa40b1802a356c66080111946002412482a91b5601e603c8d6c80e305d40a7402f801200546ad801101610056004802f059635bc0388d69002a227c6b2401580e235a401782c31aba0b2c6b780d70022328c26e8d63075200546b34071805e0b0c6ae82cb1ade00246d58011194635b413185a700e235648b980dd0a82151c35d8d670c9205648c08d6280e300240178d6d00e200446518263059635bc6d583a91aca2f241de86bf0ddd01c60ff80090022328c01782c31aba0b2c6b780d7019201a400b8d670a8e01c48c08d6300b200dc1bd83811aca15941de851917fd00be0048011194600bc6b2825f01cd00be0718d6900d2004c21280d9005e3f3a073c011194621d40718d6900d235b40048dab0022328c009808b01b210a46b782af0ddd038e0348009002635b404580d9086235941b9868e81bb0a9c0a140098012357a03bc3bb121901d621b83c10f661c2c1bb890d0aea191c37383d280c305346ab40158a8e10dc20f804107821ecc1c940099ada004465180130116002400a80611ab601a406e92031ab201dc6b285191ade02bc03a40778022328c071828080c3002404580130a3614746b78d65058244b2004c0090022328c0358d65077a221a004c0111946099404580111946004c0308d5b01ba0af49018d59001201dc6b2877501c635a205dc209046901de0088ca3007e46246b3842300eb0d446b4406180c235bc04580111946004c15b80bb21fe03646ae80750d2a41ec32380771aca108403c40778022328c6cc801119461d2c03b40bb856e0044651841500120d5c03cc3bd0c6d00260088ca300f20022030c08b028100560088ca304a2097405d8d5a802301846b28d6d0116338c6ab80151ab6147407380c3018a036c07c80fb061e357c6b482a908320ee408f8ed70021039e6b6801501ce35bc0458065002606540748ff51abd03a66ad806101ce35bc6b6808b00ca004c0d380d9085203a46b441a79ada092c0308d650a3a039c6b78ce31aae0b1c1668d5d1ac21a54803878e832b35b40738d6f0116338c0328013032a357c2d68d69085203641668370832b039c6b78d6d011601940a0c0131fe900560738d6f002a338c6ab82cb141e481ca0a8a2d0f2235740108d59010a02440308d6500c635b406d80f901f6357c6b482a7051e095c20c90a680c3039c6b7801500c205046ad8675282905066b680e71ade09146af806101f635a42d682a90496050438686bf032905066b680e71ade09146af806101f635a42d68dab08660ec41bd83831ac6359c1df844680c3039c6b784331ada022c032801301b2338c6ab80e71ade0b346b081bf058e357404882451abe35b41658d5b049601841528dab002a05046b485ad0f1e1adc32d84170529039e6b680e70a32359428d8d5b002a069c06186750469069e6b6801501ce14646b2851b1a82356a0a1c28f05b9039e0a18d691ada039c6b2801520ae358c1da801501f635b48a88d5904b62a520a1c0e71aca35b41b98d5f01f2169400a8fdf0902356412d822681cf10c46b6814304c2050c6b6808b002603e487d80e71ab5050e6b6808b0026050c6ad81a71abe03e487d41a7802a050c6ad8bb719c6355c0d38d61037e071c6b4841b1ada169c1688573002a35a42df881d103619620d3cd6d0b4e0b442b980150116338c6ab82c9051608cc6b485bf0f2223b420d881d0cb1050e6b6808b0372338c6ab8013028602dc0df81bb1ac2355442d8584828735b404581b90286357c6d585a7032a01846b6808b00ca005c35d86b72162464c112920d1ace07dc6ac8383009600da0a1cd6d0116019400980f921fe34cc6ae82bf1ac20c1c34a86970df203e400a801700261a646aa81a7096e131c6b3841f117a1e2a00ac0151abe004c6b6808b02860b8469941438c6a00546af826b1ab635b40458013028634cc0ef82b70d1d077e6b6808b002600546af81431a661a3c6b6808b002600546af81431a6610541358d5b00c209b46ac823d19c6355c28d920d2162077c3768cd71ad5077e6b68d5b0a3606ca0a1c0151abe09ac6ad823d1ada338c6ab82a505820afc15d8d6f1ac2357428d81bf19de229200ac015038e35a200ad1411aca050c6ad811f1aa609a46ac823d1ada022c0328373002a35bc6b08ff3105a126a0cdc6591add050e00b80130286354c90b8d6a832b36ac16f4143855236ac11e8d6d19c6355c0de81431aca10641dc890e8287338c6ab81bd055201846b685ad1b5608f40a190ad082e222a0a1c0931115050607d8d9c823f005c66a40e99aca227c34740e3a406356401f80e30866) (ReplayFast.packedGroup 6 0x12743929306856f03cc1eb407180e23e7a15ac56f27590ace2f282f7033e51d2157c333172d0ab61568c7d0afe320a156c5770af231ea155cc81191215d464342a589f615fc29242a3837e1e5214bc09f1f820a8a14ac5710e7d0a162b1855d058e1672140cd890b8509a627a90bc83ef07dc3ff8d7684c3463c76e413580ae123409a425d85e60c0212dc61524a9095e1ae8326848b0c9c19482c9017508fe1a68af48467186c17a869c845700442f091c4845315fc9f9414da1d2158a0a2c14d0289089e23783e11a4e1252007c4fd002202cc470820100a2003a112c5f90e3a1d0c2e34223a096081e3cc86d30e524fbc1a041fd9a760fd469c41f99afa3ae20fbc09d0ffe3a4414c8ea883df00c401a91b32779011e023812b024a267a078c0f10155078e30d873e83bf161c95e41c782e60c8a0e2c42307cd010e13e80428383375419141bd83da414a0ddc3a52696413a0dcc54d243a0cfa0d3c50922c213fc988419b9b620fdc7834195870e0eb20afcc1d0ae22c9a0a6c24f08910516224824d048234120a1c035050e0a34163929682831414008411f82fa4aaa043c04b010d045e21f85ae81fb161c31940ed85c6363a074c58b22b1039e1ce849481c717242e291be81bb0154025818681b710f491140b9824e46fa05bc033004604ca05ac129024a28ba058c129024a28a2051c09b085a47d2003c0071bb236ec1478dd280f701ec701816919b101ee0ae8163198901e680284e080ef17742f2832680eb0ce44e5407190320f046a2406f89a207bc06c403980d200e2030c1011fc1017e050880480bb15c404f91d48087159c9cd40418baa13e41cd91c3092a08449ab403f8ae62372017d1a115ed005e2b7861e802b09f465c401383b21382008c3e10ac5003e05380c301ea4074144400d881a4244208400b8bc6176c1924009859a47e2003c0071eca0a4c798400785320a4479440058b2a1674217856280070014181800d1ab6003c6a980030012001c3b28d590b5635741738c70800f0014181800d1ab6000c6af82a71bdd00160078d530022328c0038d5702be000c00480db002e002c6af82ab000a35846b28d6d077a02e4021400b801a002c6ad400d8006005c15a8d61016a003c6a98003001202fc3c28d69001a004465180071aae057c06d913b2002192c03d83c51ad900360088e12800f000c00480fd1abe0aac6b082ad1ade0a146b5400580060aac6b082a71aba0aa46ad8009018a112c7db40038012000c6868003002200340048103000a359c003888c800b003c6a98011083e0012006c003001204046884007801e354c0048011083210846b491e9000b017c6b740038022328c0018d5b000a08f412f82591abe35640ff9292800b003c6a980111946058c002800f1aa607046aa800d002e46aa002c00d0006356c003800f1aa6002406d80111946017482f8005007e41fc6ac830300e1001e00b808f0169000e0088ca3001e354c0b1800d0006005432340038972002406d8011194601cc0098003000d0056336800f1aa6005c89d80b4802700240078d53037a355c8f480db0022328c5bb807b1ac623dc8a28d64800f12e400480db018a0044651805d0cb61bb482f86472162001c03d8225074a274a006c00f1aa6002406d8011194635840e2800d1abe03f46ab815f0026356c87a82511ad9004e006800b1abd003601780111946003412a824900c235640ff8d5a801b002406d8011194601740078d531ac2071400686ed2162422c32d8647005e03140098d630082356c18890f5022e005403780770d81010601780111946010401f8d5900e307fc00480c3047501060078d531ac207140088ca300ba002406d800d2129004e0088ca30082004a006c02f1ac2003c6a98009017e004465180170122024c001800d1aba359c0388d590402442c6b180610026191c336816322ed018600480c30022328c11e82490466356a009c00901b6004465180170026037403991e900c101c66b080111946003c6a981630022328c006800f1aa6071400480db061201c2017c02f1ac101c60a29071014500be017808f1aaa005c009819e802b003c6a980090022328c00b801323d20052017c00f1aa607140088ca3060600bc3378d5e807307fc674402f8012036c0088ca300ba003c6a981c50dda422c1818017002603f400acd5721321e4a007c00901b602fc05e80111946005c0098155029e0c0c0ab8297001e359400a8d5f005e356c18d832106323584155825f0072192c32686cd0d7e0cec16f80711ab207fc6748d6322fe14ac6b6407182ae004416d8ca2805f003c6b28cc1002a357c1548011194609240078d65002e004c0aa814f052e002406d8078802b003c6b28017002605540a7829702ae0c0c00480db0022328c0808d69077600546b0831b1ab6093403d864720f633048c34015801e359400b801302aa053c14b83030016356c660800901b6004465182b501fa355c0df81011ad20eec0768d6c80170024008800b1945003e00b801302aa053c14b8157001203140088ca3001e01c426e87a502060f44445400f802e004c0a780090022003c8f4818a801f005c009814f0012004400a800f1abd00560088437002e004c0a7800905a207b4081400f81fa062a004c02f1aca10c40178d650022328c00a8d5b001e00246a981c51ac2)) (q (ReplayFast.packedGroup 6 0xe3c80a46c1807a4fea35fc6bf065e0cc449646bf94de0cd44ad46bd896213da162c3390666256a09cc139058a083c1c485388273457c09c885e8d77225c2dd86b78036456c16c46a980624f7a34fc193013e06d234dc3a1205a12521cec0ad1146013c24a42b1815a228c02880b283fb0f8489e85608273140c42a411784f600fa01ec03d0c3618645d58117099a2eb208bc61b0c2e2ec401e811705622ed40ef81fc822f00f491b861b007a045c5d98bb502720d740fe41398c3600f430b8bb10c322eac09c86330bb6338209cc13903b6186c30e8573175e14ac40892fe822f186c5d98ba90d360ac45da8117007a186c16c839d16851a6e30d803d06ba2d0c1ce862f0c1d0e7630d83331769045e2b98baf0a564bfc8f58116856348dc01e41398c3600f409c9237176904e600d86190c362eac30b8bb1007a04e42c3839d0bb615741f1886709ae0ac21cec01b0c36185c5d8803d0c322eac09c886701fa13541b082b1a04a225a09cc61b1766186c09c852b175d07f61998b428273186430d8bab007a17142668463175901ae30c8fca80d30e54247406584a64212013c2b1029d00960fe8cae8037006c36080270d3e0e7200dc6c1004e009400d94a702721a6c3e186a90c0248e435d806b00d201941b7827680d71b0403592590f9a48f43e9852d1ccd1aa630780268d37009c3de833107fa212231dc4fb19cd0e763098026817f33740b58e8c80cf18ec7428e94804f02fc00d80250d8204cc3d8839d0d825254912806900ce009c1918349017e0ba436086be873b006c01286c102661b043ec80bf00d2019c92c836d0646528a067c16302c233da013c6c1004d03362e285cf2421009e013839c817f1a6c06786a9017e006c0128133004e49641b887d90f560d24a4a94af244a1afa05fc0cd017e13d40fa46a9819e1aa40f888088d53019c03281810ede20221cec6bd1041033e0338065004a006c067839d026638143ec40cf819e0e763548808819f009c06780bf00d2019c0328025003604cc1ce86bd0f86381413780a70f5e404431a439d804a006c099839d294d13ae0ed84ea8d37009c03480650d36202435b839d04ee20821cec065073a01a413b86bc8d6f1a6c404802500361adc09946bd86721eaa34dd49900ce019434d86bd0956061a35ec69b004e01a40338065096a381413b87aa8d37019c032869b0d7a1ef42588e048d7b01ac032900909621a6e033806503e20602013c337047a009c197869b0d7a218a360c80903e2019c03286a90ede060235fc7d90fa61f7c97d87cc8d7b0da4a4d40278036009c10e469b8d36093491946bb817e01a430982e909524ff235bc4a50d53019c03281f103111a9e25b83e68d4b15ac799469f8946529a34dc0652466090434cc24719f91a5e18483071d4918de31b8f4c8d2b119c2ec468f8ace15d42d7425584aa344a346c193261d02a60548d4d11aa3e82345c5ed0be229e2344c55d0ac60b1c0cc40a9a4fa02a46a3467d873649ea33cc3cd20d519de07b817f0902125a33ac56d248d19ce089848b06ad19b628081ff0a1506ae3368902835306a40d681ab1c6106a600181a91b5919be1998b5c8cdb1e8c0d781a91b0d199604f800282cb0ed40b246639f363e941d98fac8cbf21fc09584148cbb378c7ce83f71f210e26261842d0711066e0cd8f0e8cb73ee424a449387a6124a23ac5e708ee11d401b41f99afa07e46c083f91d89196631984e28caf13f4142464f89163fc2326cedd0cce143a325c4590b81192630a861b17c1191e04c92c68c7b2d5c1d28b8a8c770c344194637861a3aca31ac0031ca60a4472d45d5816a04ac49041918322000a2e3ccff0c6516fe080846085570ab415545ab812202346e545a988a6170c20780f30b4f103c948840c87d702dc1f545a5a02a52a41e3458b89f617622c2cd010bc2470a2b2c46d2251156e91592308aab1b5438a92308897112c3bc452581ee454228ac42f07cd141697787f9024a28ca25cc033004604ea1a9cf4701a1088e0c98222859301dc16483528937285c0958bc4832f06b40cb4499a026199a058c0b102562672225c7132461112622481251b2d11264d1812b1245111e89c875c888b1cfc39b839108764c9427681af117510ce2198f010b4e3c52219c5ad0b4a3c0a218d1210df63da4209442b8a1e02cc1c5442588a6170a210c421141604a44884421825604944b7441f978204ac5094419942204ac5df44179f6e08ec16588dc882b48ac180441189fa142c46988e687eb046429f43dd88da12721ebc34d0c4d0f562fa85fd174d0f4e0978131006d002607f8008854b17cc15243d183b234721dbc5f50c4502a61dc80a887570f746fa43a78ad63d8a1cec1f10b51070e06993cc832f070c0cb4393883a32ea1c3c0f911950e160be87968707188495643818c0e4ab21bdc06516d10dde199940286eb0dec1c2849486e7195c33c927486af0154822435583ce0dc21a9c5dd257101c640c80711f2506562ed85e303290d4639f844123690d3e11a920306831404285433ba18e182a190c46525c201da189c56d109d01e60e68078822f15b408b430f874a332a175d44722ae1242171c2310b310b760c9924e824f049c90842db8ade1dc2169c1d103450026214800880a7014c71742c386de170215fc471016e4fc215dc5f508ce) (q (ReplayFast.packedGroup 6 0xd6c419448b811605c40a38742865319b41924223828e0ca495b8113030d052e111867c81bb03740a582e923a6475c2e1941b085242f407d87f9283a09dc27e916111ce375c18a831d109241ba1c5c9eb0ae228621bdc50922aa142a1b6c4870bcd088e087813300aa06f20a5c0dd02961bc41bd822309160e2c2f0836d021e12421b6c5010bb6178c2f0808b037a1d941b6438b8a12142c1d0918f026620c40a780d5071641bca10448b810e017c80290bd1a2d0e2e06a93d121cd088e06e8493277a4f5c06e8493277a052c378837b0916021c46c850b2342178c2ed8a3306920c6c0a284c50716088c45b449381ba052c378837b0916021c28491610a22178c2ed8501146623dc262834911b20e2c11183691a5a22da245c087026e38121bdc14b1b3d0db6a3b808b06ae06f20a5c37b029603744e9836d106213621bdc0dd0296274c0a3836d037a0dec02c85070292122c8058a1686f751dc04585090bc21404249436d828e473c542905904c2080c1b691550a110db604585db0a020dec1b64a858a22142ca3994510932178c2ed804d06db28cc0c581ed06da506a4e9c1710a12142c02c90db06460dac1b488830b8505c62f189d28297037430384ab0296051c0a48175037a05c42438507142f450c045837105da505c37048b78c2a2a3454a8a97116e2a420b8c6070956052c0b8927a844714f42988a8513be088c55e41bd8116144428583a10e85052e0a58203121a176c284848d00b2436c191836b06d2060482b85c28297144428584870bc6176c12240dd829603740de8889142d290e045890e942f51e49af82e923a6170c2148457010636342cf8a1389fa5092043c0870df61442378c6f10a6614f44c246f1925a14c449b414b81ba06f44448a1311b2052c8c790e48297022c50b8397073e1bdc37d9145071e222428586f103de176c0a58a3306920d6418d88df028a49048049289151d28ce1928a2d846a505417285bc942f1444284850111ee002c1ad918f029d22261cd88891a01284e06e81bd14250cb628885090bc6176c28088f70659284e045813714160e5c1cf91450df61bdc702890d0bb6142c8c7821d0cda0c8c1ac835b11be067c2e19009213e0db4141891294171444284820313a7176c486490f806e1d0c481c3970a111db604585258a220e5c37842818406142a0decd9f01bb181c47684ab01ba0ba40de91d281bb022c06e8397073e1bdc140808b0a161bc42f085db12050a0606e828120ae3f7c2e142818c0e03741cf808b072e23b425582610a4a131410e866d0dee062c48785dd0502101422784c90ed9243e1b583248a4b061c2928184921b0ca419381cb8cda510a06ec60711da12ac04585110a12178c2ed80dd27721d0c3f9814704624adc0c48327030e42ec0e588df0825037628485db0bc6178404580dd0e86240e0a3824481bb181c47684ab0a22012c02a85090a02022c06e818b029223dc005835906da23fe46f85c291ef505490185bc91db022c471d477073619f428488e18a020f4a46fc457089e036246cd4652861235619b8a9c91971dbc45ec4590b8522de2b483cf265d229699b8453263e16a235dc08b0b0e1aea44fc76f01b2115c2e1489384f60172446c85b0b4d222e19c89c090530ba404585c323a610a4414488781160ba42de85c306e218e421480ff03d6036416593fc8dcf1b9c1b84885867224da0dec8850b860d6479c808b085203640de80fb063609da442c2e91e720dc44428d8d0596071a442c08b0b861c341b84561885a218a107c20f0ac1220e0c2818900923f62440c45d217a04041b84875894a4332435cd85155d219e0c084810929218e2378d2690b703049e9484988de179a41ad2890f3120ce0a483229053116406c42b7856e1092410c1e90311207666984909037022c229828123810d5e1ab84949033076406c4811886a4af2404c35d257a0dc43fc843505820362402c571052d02e623380b88fff0d6417086388ff30b9c1b847f385f252023adc56d27c91056233812b082a11fa103c34d0eb6064c10341b183e24702000c1b1000206d2223c193088d0fae1f593c28f7b09f43de47df841a0a323ecc2ed20711f4e198898a8f9b135426b87c38dc61c923dec3cf08da064c81984c0827304e407e47b185ce0b8406c47af86ba4af405783708f571fdc3194027804e0c8a3d1c16302ba33223c9c1c902a5171e903856287f30db42e3402583f2058c0128d4907e60fe4659479186ba1fac387478fa72618ca3c5c4a31fc91e2637b83288f0b37f49ed478382564cf23bac4d10dc519ce07980aa8037006c339465b8036196a323c01b0c8d11d600d84748927006c249435780360d5a2e3c01b0b8d0f4e00d83d28567006c159400980360022140c01b05011dbe00d9334829b006c0a640a38036028a0f7c01b03dd01be00d806e81d3006c0744767803642323b2c01b19d11d3e00d910a815f006c057474b803620d23a1c01b22e91cce00d8d748e4b006c66d470f80365222386c01b21711c2e00d91a88dfb006c6e846f98036453a22ac01b08a91bde00d94188de3006c8d946ef803643fa376c01b23211bae00d91988dcf006c8c246e580363fca371c01b20491b8600d8ff681b3006c06c4037803600da36fc01b1f711b763a787448d9f2d6419889848d9b4acc9b180aa8d97) (ReplayFast.packedGroup 6 0x467a26fc3670666002401e8b5b15be2d0c5ac84fb0ad609f4295919f16ba122e2b991d286db14c429b836700120ccc5a48b75172e280c5ca8ae90c3609f4095856b258646fc3a985d327d2474a1b3c36706660024537853316b10d9e004853d0a6245ba194c3330672259a18acce524d234dc1df8d4285a709f404f8dcc852f0ba42e1941b27a2474c21480c306ce220212bd3d106cd06c625281b084470ccc53742078c36185c5ec41bd826e000a08dc11b1756301a08dc5670ade2bfa06ec5cf08f901be56a8a8713c2081c55f400981160374301800900de13f435d916128ee0e8437b85e710524d7c36f406f81ba0d7406e811b037a01bc30184de837b046c03780dd04460c5208dc6f100df01bc00480dd011606f4a3b821b04321b7c3018af70dee046a0dec00901ba142c16981bc82370f4c0a385e7064e04842838365234e068a037c82901160374004811b0382134c252806e8237037430180090236463c10182570652163414b43578a0e0db214bc603121a052426d42579092141c1ab411b801214441d0848b0a15002606e860301160a5c00484fd234245849af86e705f2179c08d82568dcf13f43a7432d8c36185c579400981ba0d7419680dd0c06002414b822309bf18cc3d582c1018608c49fe432d81ba0a5c00483158c06022c1ae83150f560ba418cc6e70b850c5606180d303ea2022004c0dd00120d7406e82970446180c3ff87aa8447134c04581c109a2232c06c4009852e03743018607011612ac00483190436088c3f9874315ee240c1ae8493065a180c8b688110566136a111c29704360374045822305a61d0a111c2970436037430384ab0012180c045822315ee240c284829704620374301916d062a1eaa18cc6070956142c27f8319052e0374045851128e65244026818b0e6609e218cc0dd0a161db4169c14705a50026301808b065222dc10d83190e86051c3f9946d24064adc2e1800903110c6645b821b065216349af86030116142446c822314861d9418c84df1191088e17c822291b322dc10d83290b1a4d7c301808b08ea0be4521831909ae23262c6808b0e161dbca344319a4064adc18c85c3217a062245bc3290b1a0704301808b0a1620b42f180d90d6f0d94464437b91ba44d42c883e6865b458430192bd0f560b2c5424297852e20a2194c08b0b761adc2de429781ba23640e0860306ba0a5c45b905906f50a5e045829700b20e5c37b8328852f0cb40eb829691b3037428585010bc6180c1ae8a328efb2cc446c42d98bc60912169c35d28d90a5e04588df0b86427c20941c186c6163c16c40dd8672037429b852b176207041c7839b17c615b429b803d0a56287c3c38fbd05a646841088afd118a16b414b42d38a5614dc602937517fd07065d880dd0a5614dc30381c122c200f46028c0b16ee2ea20e0c8ed24d5037619c80dd15320b4c0459161176251dc9af91a104361b7c57b839b166614c44c48c0f160200f45f283d30296051c2b88bf924ae1df40ed834903820602599c0dd05a645845d89145137a31fc30a8b3285a70ce41694baf88e62bda5d4d0a1076d0b4e06e8ba901ba2da45d88bc50a62301c169839b17ca03742988c0f0ad22eba5e2c0dd16d22ec41699145166730041cd8a4518460e3c4518b33118a027c1dc843b1bca129463342d397622a6428882190116086c36f94770a121bdc57b83d3028e469c09082d328d92ea65d489bc97632f145d885370a562fb25e2cbb10a6e0e0401e85370a562bf45dbc56f05f92ec619c80dd17622f145db8c210a62468454c80dd17922622610cbc5176e468454c80dd137a2f2627e87ff202200125e2cbb722c203745e28531181e2edc8b08bc5071e17bc80a8ccb0e2214647de83b6978b03741c785ef18ce405466587130e6e139c1dc8c00976f03745d88bb70a6203745b485ef180e03745d582fc976f17bc06e8b6911b20bf25d8cc430a622fc25d7c7871f7a4d4a5d5c56b16012ea629889889663159c2b78b3092a7270c2b5895296ef159c2b68c2096d3185430b8c848e9f2bdc3a7837f0d112bde10d8219006d2b4636f814a800b001446e4abd8316415c27b4aa386b20c8a54cc0dd10512a5e2848a910cf92a5606980c105dd2a462ed85e30bc20914087814f01a6075445b4a8d94ce15ac56848d998f215ac59948299052181c9548a990a663002414c53d0a6e14c4565481ba86a29aa0a5c3d3291d037606e882901ba236440d85bb10ea052c21a85c305da4384a3b808b21ce0364a1084cf07cd282e00f83a106ae06f20a5c39b0296282a46cc0dd1052037422984371036236430a8a8d071e14448c78356951b2a4454a8a8d118a50dc52c4a8d951a14cc5f14a9593aa14cc50f4357a8ee022c28485e10bb60d5a40dc0dd1052206a542c00b0a11221e6c680d89053474c44382cd06b620a250bc1e90301206e40d8a1715092a4629e853114c6277c4628aa2950b037440d808b06f6178c2ed8501145a05c454285c30b7a116488f8324950b206c1bd8501145a0da40054a1988b211448b1481b81ba181c99b881b084a22942d484b1058246842c483e1069e3f7c542826114312a160a484e2943352c41914a17806a285a378c3390de1285e011821d28e5274e90394150abd0ca61948a3291ef1c4c39f8485163522de2808235001520ce30d8bc48927)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa1466d8b9d8852169a592cc43074a2fc206ec0dd0e7d1916477864516111b36055941d0d992c268cd8c1916364a3458485691649282e23e8b1a92a3282c4a84aeba7022bac2b78b9c97cb46840a5425184a23d0a4a9c9530ace2f921abc357234d082e1058743019208d232cc659051935569258d489aa703049c84d35935a0f3c4cc4311862234d24f6c9e51552027c53449eb93de27b49e089ea9a9b12ac7bf4393916a297200cc37900320e4a6a4c5930b2203626a1c27d1c5248fc4654d4180a23daa583cb07182a15c458e4b078ade15b45834d3d868a465c69dc27b16d70f3489a4aed95da15c45b54a2988ce11b45144a8794ae240c54348158bfa17e45cc40f5902a03d252dca5b14ce15c45534d39a24e38bc0c54a5f94be492452b4d3187c2239a697c0d5033d306658d85710ad64a3460c4d25a2c2052a1c6c38d162615b459e4a5b8ade15b452d4d238386404268ec455081d346e1d28c108d6f180c35b4d1988ce120a68bc39f0a1d265e62283a517e5217e4cb942c8fcf330406b87e6845f08bc1188cc08cd7158c2ae859320210df630190e5064d07961bd837d2269071633581e5000504e6a4b8139038a176c42f4d158c36185c5ed4d119f8e419c31944af82a212ba32cc2872046034c06b85930cb112be25792ae9a1f074c0d1438d8ae215bc6164243871a090a027d311009e4244053840d018a4c22686c1911c6d215631588550ab9341e269870a9a0b2f74681c381233533fe3f7919a99fb03a42af4cf582ea0c8a133c2670b790d8e3018363218133be2f4919a99d710d414241c58b0e225c2dd945d006a071209cc587027133a64a59231129108ae13d818d0455339ea0e864a8cd319a46644ce58c2a18646324ca9875244c42ae41f7886a138a0adc1f702b632a2671c9c5139215dc4e64cdda3e61e942dd4cd99fbe336245ed0a31fbe22f2659d41f25692236a33888c84e308ec1384b3198962cc45e141438a06050c6594cdb818603142ce4b218c2a440a331cc510ade2c8215ec6150c322e220b2c66302ca3e5c1dc8f9284eb09e415e827498033ecc6004cd980fe506a66bc0cd01c5066e0fc8161033533561d891690752035c10746fd8dfa50b2669c0331979333630c861b179533061438004997b0f946e14cbb8bea410a65bc2e1108532ce1ef8562995f3af41d98ec2994711045b54c8da262402263cc92f0ae24b6212fc27d1429039612f80e498e330842df424d994a093406f4c278ad6466a610c0d7018a0bba0d5c1ab19492cce5998ad28a8b3c4c1dd8f0c889f170c2de8457089e0b3488f854501b1065e7bf8eff1ef23e3473a81971be12ffe5ff8cdc980f1b942e047e7a0de0a123d9c7b30fce3972602cc05087611045534c05958a10f455042a9855230141df83c11a9d30166a583c31f5930066068be7087e2fea121c98912fe10fc4c141ab8356090c06f4bff9d920f0475e431199ba0c4468a438d871a26d421e899096ef0ea48f991b6932f47f41f3484397b20dc21c6c43b0882265a18ac2c7050d0aa67cd8f97078a34f212ac25524be340c1248f2e84ab3d0c12a8f1e80e70aa403942df95864104558406f80de29ea12fc247049a2dda072c31504be210a039c0e504920b7c8498072819f47cc1c640bf819e02fa5f2c9c30ade25425ecc0c317b12f8e8558ddd20b611825ecc0d303e92f2627d85750ed52f16132824d1eae0eec7ad4bb1849a3d825d5c25f04b2093478c4b77a23234bc2a38d1890873cec4218f40862b341c68740a9862a02a25a4c10122e12d0e1cd845a96672aa41e78ac0966309f458f4aff887630b22dbd3c70b6d2bce160859895ab1c1455fc43d0722100a55ed00525e52a96296843d07df0e442d240f59bf60e6c791931100a2029c06280f507de407a54cc46f14220df426440e381c6466a542c4f925f1290e10882a0825f347c6fd91c3025e04c43a14a33869a4b6a0f4c4a5092e07a433b8abc8b5323642d49337084a10bc3b784cf07dd07a625284910316061c23981e902a90ade15b86e0942311bca1d4a0b8ad615a44a345d58ad2296a05ac5d5016a2682347c4410d1d24362b5856915c10af615e823a9207185c2b5873e87ab17bc1ea43dd8bea0f720f7c02d03dd1a8e0ff86a28c9f114c209437f86fe193a46cc4ff12050fd618b83f4831f023c0c742dd8c360b72465c617233d0be630c90f285670be415941bb8a6206ea1a7c2bd069d23262b893728c7717e431d48b78e261b2a2b0c8630ac20fa2414c42908bd2026a318270824f052c30d85c50b9e185c5088bbf024e25da3ffc61b0c2e0cb46488a11013e2ee23f9c349272d1db623682dc83ab4ad40ea81888ecb048c8d3474f86662812399c18b021e0622386c2f116991bc63fe827681bf037c65b8d1b1d991b9e30d8617150d1aee1998009066e29e22e9c2e904f209dca3f85968a7b36944ae45338c2a185c5d044df8ad62a921b3d3d10e19052e26f83670a660ccc50594770a6214f4004808b14f24d7c36f814b0672258a299c367066651dc298853d0012022c5018b8b14f22e54574947126be185c2b5878d067200dc3838963025e23b45b3843b013e23141ff838f079e469c5c0436d943e14ac510436786da0d9c199800916b214ac5ae436786da0d9c1998009007a2d6c56f8b4316b213ec2b5827d0916) (ReplayFast.packedGroup 6 0x2982080c10101b211441774cb787b6083a630c5ef20a9301684d85a6977f09f47b84885866e221259dc3391ac51f8619c87e09613034c06a859e872b052450b40cf872a4a5c1ef80ce95e733ac2ae4a97952a0dc2538cd491b4d29b61f08d288e5b1cb431c4a6b894a21d498e8d2894c71cb41b84a5f894a13da3d5c1f10f5621d22e0c5c10ae63efa52ccdc50a42379a52bc2f10829286625891c093b318644ec46118c222e822e0c453099e3b3c3ec85c10b4e0f643714a0b83d63572386c2f30e19112e22588ee92a318543b8491b866e0ccc53848f7866e4fb2470c3371585107620e814a912f0ccc4ac48438256335a416c4b90759009e01380d880cb07cc3fc402786ba180c95e85930462019401341bb8af206ea3fbc2e705c2133c06c47ab894a471c82b8cb288bf03ec22f476780620a32396c2e705c21fac06c4725866e209233bc67706e213cc2e046cd85e6105233bc64b0b8211443c8467588de334a034c47100d1195e1cd8a968acb18642b2465586ba4c12322c0d70cad1756801867688cb17d481f41bb8bde06ea215c1ed06e11076a4b8139912e161c17282ed0b761d9c26b813887d70bc41798a6c86f313ec236872c86c7246c55943419146348405591a727e90cb62bc8674862f03eca0d42d79bfa0b5a16cc6732566170a159c39101b90a9e2f388e109210a568e391a707a612ca06ec0dd0ef2182c2e293ba81bb1c4c06e427f8c36185c5df420b8bb6178c192827f028e082a13fc5e105b109ae3d58af310850956810828900624e72122c6eb09ed06261358188832b0e64247418f83d639e20b9c195228a143a0b8c1130c99016e285834f0015001e00391a10baa05c41a0805a82e346845f28173161e3412070c34f0925016e1ae92bd05821fdc17494150016142a003c00723421754303817100b60d74408837107d607340c780e109b5063e1ae8371039a4af430184f30b861eac165800b004d016e8d0817117ca016c5878bdd031d016e0b891a117ca475ca24805b25b207ee2b592e880b7016c96c4171800e46842ea8f3902e207ec1ae8603257a20443d5863906e20b2c7f6800b064a247c287869b056507ee0b891a1161e2f9468241718baa05cc1ae87250c7200b40b8827e82e746845f291d717ba0e0430587790e7e0cdc14a416f89c2519c21a85c082db129443a8d2921ed049e8a2900881c312cc694405b86722542003c007234217545f2805b02e22c3c682835d257a20441718127038e09ba02dc607000e12ac8d08be500b6116c6a685110a16473c79b8fad1146176c3ef8253180a36e452c405b8c0e175400384ab28a2016c07081c106ba180c11a8d7080b7181c2ea91a128a20a3400384ab17ca09fc1c086cd0c1636e43bc87130e5227ac0fd8db90a1e17842f185db048a13142158a5f00b6433c1b5825502de0a0a02dc5db0bc2178c122814706e2002c0b9816d00b6082a13fcf3903820d744088725046a136c48f943c83f7468430385d528a20a3400384ab114636e41968f392026067c1c78be50702182c3bc871316124e8c2328a0b2335049e093818f06ba4af465b87f6831f43244454171905a506a072c1710a15038609b91a128a20a342d085d506062f9436694491b7223bc3f8877f000639047298e5b0e9203840fd82532152295c531827f0549001e003851080cb176c2f1835d06c61eaa022c4c50489001e8a288a309320c5c80993bd071e46842ea8be50c0e23dca27828d0fde06943228007047a03942588db90fe239040018e531cca396c7368e1b008a03840fd82a700c619541bc841d031e0192072cbe50baa468418b88f70fde2c3c31c835d1a05001e9de828d11461264a398007009a039425887f11ce9039631c835d2886165453580e5167523de18b91a1161e2f942668d048d2309bc3488180862f12649de91a10baa2f9430388a3062e07041ae84cd1a1e0a2431c84b1032d0c5e24c838f234217545f291d719ce120447b8c610c8a51240f8837103020d6418b831f22da007450c85c291ef475c24088a309324ef41c791a10baa2f943038bdd051a35a42588db90fe2512447788f70ef135a60f8837103020d6418b831f22da007426591628c8b17ac32241c7838e0dc240dc3371035222e4778cd11115359e8a181889acb3f1448f4a5b866e296a6b1c33712752d2e1b8832303e207ac0a74aed96962bb25a2c6190c362d12119c4f90465275e45a949d0e2107264eb89d5072207225a5c56f0ada2b82585c337274d2a0e2c388dc94f7186c54145d596962f9419b833314e229542b88a6d0c364fea26fc56d0ade2c2a14ac2950baa299214ac61d052a137a486c90d14f5358607c8089090202142528d608eeb134c3ba4d618262125a6afc37103b2138a6aec1f301d1194643a8651084e117c07d81f1094a4ad2545c61b1515304e609840096972d2c8eb82e901da4d7c1384bb99062471c1cc85608a670ccc2994b4b969646845878be5040f081c9fd4b4b97ca2d2c5dc860b25fe17c45b34bb98ef24684587873f03c6185c5dc4b4b97ca17bc30591a1161e1de40f18df906662d2a6adcb691ab32c3c8cd4d57816e1582645c60727090836106853928ba0dc24edc9db007928360f381ed1aa9276e6458c99077632724ecc61b141907264ed928d13b1061e0c581870392055260cc3e119c2)) (q (ReplayFast.packedGroup 6 0x1da62e284d886330704174835d06311cee631815f18be0ba48eb91d309fa170c10c947b28491ce61cd81a6839b12cc6424127839a0cdc09345b7825e001a093c1cd07fa049c2db8b2f187e0854520868f8d9a2f4a2dbc127039a08f42d083fd0b6e1a3c1c6936f0ddb0f84a10468f8d1e110495e8573278e4c2a347c4410b421a3c2b7838d26de2c7c1f091350c8a4044288838f20811a3e29d868f0c924ec22dbc3fd039a08f42db86b707fa049c22086ed0ade2c7c593846909ce1cdc3898d0908fd1bb62208ca68b6f110429d84eb0ade0b542db44eb866a2552093c1cd0a7608f42d083fd024e1a64597821505aa1bb423784eb0c06137c5e9869b025e31bc3ef87e108b609f479244eb87fa1a6459782d50ade31dc30a84ea8ddb2cbc2b785a118b218644748787086e1f84817901f079a3ed2275c5a10b9e1db226fc46f09d5049e1fe81cd09be14ec22085a1024e180c95e85730d364dbc68a9222824f07341fe84df024e110429d85a10b9e0e3422d8c9f0a764ec4347cb410f122cd22e7c23d073604bc2e7867c824f08f42d0846f096620c48e38d01216e116c09346818ade4ec226fc1cd0b42137a2e7d16121ba2ec226fc23d19ae1362171c0090f2a191c00883491ac909ae13585c480f312cc642845b1f5a01e412141cd839a0ff41718ac714c215bc00485ef14f6466a171c1cd05c616842f783390b9e137c596856f1656253497e87790e26033c58b92e513e1033e27e839b025e4ed410d86df0cb6033c1e945cf8bde00248cd92fd0c36173c3bb93a5179d16d66ba8d0285c707341fe8b2f0ade0b8c61f8467148231a4824812b24590b8e2da85a108de1a04135c603257a0d7440884d70d361ec414a8bb905c62a3413546818b4231dc30a8c690e7e1dc42968d5d074a1d1481387e1008249da2dac5b50b8b0d74408885b1fda075ca378e788b6b31dc2fa8d6d18d113ae9ad9376839b13ac0e685a119a641542b785c506a113ae0e6844107fa29a42b784eb1511164e296868e852b0e6c9da83ab0529073639c83fd18c211040e6852d166a2f5c2b784eb8c3643ca0e6d2bd0ae620441ae85a109d615bc1c6936f15ea164c27387370e761a0432185b505a20dc40ed8a0d25e607343768d81081e0f846be44eba57a15cc2d792230ed23454666873d09d635223c4c4410f111ce66cf873899cb13f460c473988820ff439c856f19c91ce622084e721e61ce430a85cf0e4241246404d9f87024152672cb410fe22cd2653cce521e532160348585175e34023afc5730def13f467044438ade14bc2bc86f6887349c4930922f0f3e1c7c390844308720edc31387130e72160c45a84e902561d7a5b4c56f0def482c9e542a788de471c40e83990dee0a9a4e9c27d1ee51fee2fc8b69190a13ec6af47f189ce1fec97846618af219820ffc1ff13a51e262968d5c8d3711bc27e88490cea1a6c37b40b58fe215bc05a404b809605dc3c4431ba8860c6c0108031194d35460b58cc499eb08d435480ba951b33d41b845c7923e130c2e34a65951a15bc2b38a64976316541558f611762091c6a88fdf1b3136760428144817302e455b4d998b2a0aac7c04d979a42062a6caca951e71364e5ed8a4d0d9a312a6c8c0e90b75363e3d086268eb30bcc2fa8615032611b486292490ae61cac39887590db613e4a4f4d89949a04ac6254d87988a04ac52340458c8e47142f185db008936164f28d63156d174630a85d118a61054529437d82562ada15ac7730c861acc15a82d506f9342658f812b13ed33e632f892297570cd44e44a8b866a262a34cc335136d0df613d94450b61096630a8a8a8323000c0c882991c95094e1298bab0d3233e2129c253048209646844375816e0dd217bc03105ee0df267dc0cb0192026c04c8cfa9b0327dc09289549afb27dc8268b269af3064c8574b9da38a13140e98857064d083e06283db173a083a6a4d2bd06ba135c3fc8d489aeb185430d8bd49ae70ba46b7d45723a509ae95e835d102209aa602c3832435167606a80d30b3a083c1f380350a06330258ac0d901d24bac107485b9022136a03cc46f1ade12cc40e885b00f2020c02f444d818a0f6c22685a694db0dc473c835908aa08369fa8c0483fb11bc8e28c1914da13c458a85db28da08340fe4d6f962a075c3dd4d6d8af22c826b5c719202935a654b84e29ac7119c9914a21981e4a9c51048338c2a20ca41ac61521e51d8641a83b68d1f1d843474d5f88ce4d526aec6150af2488a6a6c12b25ed341e23385f90bb133ae2f9830e98030f8434448218c2a15e45d447618ec218ea0a4c14910412bfe46f80d925da169a437c19f0f751f866008c7315fe3032323cce10022471442d81d30c8d1f2668d8c808f7711bc9d147a998ba309421d82f88edb300447440658fc2025c063809b005600240a78065099233ac03b4065867221bc3e487bb0eda1ea2013d2bd06ba204426980651a0e009a19dc7b10bde0cec1b84d29866e0ce44934a6b894a29b45354189952e433421381889a0b002431c8ceb86921e5254bc35d1022134c4e7c7b10c7106260f88d5f09c6124c0a4818887270cdc4e783928f9b1f3435b49cf94ba04ac4e746b786ba20447f684db152e204435b84db05ee28b424946b790221adc26d420985ee180c104865499af0d744088fed152e136a669ca6718c2) (ReplayFast.packedGroup 6 0x2f9c2b88ba9022e0172022cc11144601145da875917ed06fe590904321e6495c2b985810b0606fc07588dd11261c22103c07907fa2c0c0ef8a9b042a00f460682d50ade1cfc7e187730ec609ec3598bb5074e302446e8573281a16c20efc2070572077c03c83fd17f22bec2b7803d00120d941358a1d17d6038e09580e286cb2ff457d856f0677002496c42b985720cec0ef42b9840e077c151c079001200f41c082a3181e4edc58242a3870200241b2803d27f61e547df8463202e15bc2b882b9054603ac20d888f11221c221b2cb0125a22bf2112c98925e226120efc1df040f0ff40e341df83be01e41fe8b03181a15bc01e826b1446358c5f941fb998208bca2f827683bf0ff403c8c11181a300c581856f104106661178aa3198105be9e2936f0e7e1e6415583b7024f321ca1381c1190101e60b780790332049c0ef83fd03f61f3447085ef0012182c10387790e260cdc55792e513b9081e19b85ef0012182c3bb871d14c2504c55d8045154215c42da41fb866e0ce449a41df866e2b120ccc3fd0332071e18c81c6833301e40b78009024e0ff419c8c67136a066495e8573147e09ac1d28c3d044a1c44972419998ea319c2f6800919a21dfc3bb87490e3a4d14a098c6d18ae3394003821b0432066207ec6030b0e03f454191b706ca14e421684c309b501e6206807902de002410381df0f9a07ec97488850c2e4d92103c127081a05bc59d807900121adc23a8363040d11d6301835d09fa171c34d8689173a234a206c07902de0cee408835d0012171426b833a87cb0cdc567439383f61cfa1b1c33714c90b8e19b8ad884134d7ca3c890e800b13f4002413d87c2370a03cc16f00120e0430587810ef2082409e807905c6206c3898337072615c49388a9e85c7466c19b825880f3136403c816f041204f400483810c161de41718bdd0e7e0d8c1adc713066e0e4c1f2856b06b50b8e1fe84ab02de13f417182c728910f96389833707262a1c2b582f3156610544f04363a69e15ac980435b85fe0d8a09ec3fd041205bc26c8045000e463c9ad813d06b621ba09ec4b3026620c2022c46f1a02011409e84b283f707ec694420b87364582104c07907fa071a0e6c8e30399071e9af82e923a6170c21482091426167ca0e9441046236340e393fc8413475c10d82e90b864244104947723a64d7c53d87391ae613f442f4079824e05bc03c8009167613641f28d9504150f9620684fd28420f84469420b91c61eec105800680f3049c0b780090bde182c3c083fd09b201e41f284ab08ea10345bb93ce881b17bc3058781081a11d6621927118fd10362068c51167e1fea206c5ef0c161e0496c92711b5d0f9600485ef052a001c10d82191ab6066627e8af307ca00dc1178cc1028e2a8a03cc5ef0c161e0403c8198863b451420642559846504c60d41998672272c93889a082df049c1fe819918e605bc18c83fd158e1f3434c416f83320ff40938c7314822cbc26c816f158e1a6410a82550d1e30fa12acc69158e14d41d28c770bea2cbc5e9825518de15ac2bf827d09f64d1436e854c84ab11bc5978ac7042a29045bb80450562307c1ad809f274636d4105d18f033d05be1fe816f04130a5418e41c189f6232a0ccc199066a049c2d2874107fa08243a085a509aa06641d781c1047a0ff43e6835d09ae077c27584b3137e25ec12a875f13890826301823d17562cf410a835d09ae2f7c52782f3082a313c23784df0d360824288812f15320e8442b820b08e916961fe8199066a173c3b4876d09561d0411e87d7042a17442d282c71b2615ac3ed8a5318a61b345f047db8e7e1e343cc927126a631122d2c3350fb630bc6408c5308760e4429a8d1b0b491f6e4f888a9114e305c21c8c24858f13f4022800f00221bdc1f08477073e199c90382c71a72124c46f840e8faf2d0441e883b163e10e459a476d939a1f5c3ed89a3087226fa09ec0f506b604f43dd476987fa066419a874108de1da411e835b0f76067c262918f01c90d6e1ad83550926480c02d476989d627342598d0113e226622e7c7410332049c1fe8bab19121f7c3b688ed0b9d1d06093819909b21da419a823d07fa1f3495e81df09d626b449189bf0ae625ec3a089c48ed308f41fe86b7175519e627e9059287e07fc1f3849301ae031431ad01119f906663b486350cf20ff40cc812715ae2b3426a84ab075e0e943e68449026e39920ccc12707fa2b5c0e0860309aa11bc0cc83fd14d22a240938ad715062b4c13e8acd075e0e947b887cd096519e618c86788ebf0e945df4679824e0ff433c875e9763116c7cf4b2d82e239923afcc4f25ba40a463e467987fa09aa31ac76907fa18d453486790ebd2cae27e8c00951b15c4222475f956e2b6c30a8d8513e249c42b58aa90f3e2b4c3af83b68cf30ff43b48adb14d227c4554839b234e2b342378adb008a2b4c693856b0cf127c62b8843b106918d63b489f107fa049c3ef816fa6be12ac17491d723a6170c108821b212229ec54686351e7205ba31ac449026e18d2546cb1f13ee1b3457a4a7ba8463f1a3efcc890fbe313c30a92710f3e1e341db875f26dd27c61fe8769052a049c3ef831d85d2474c6b985c3283610a434d888101f60c7413b47df99121db63f0838d10691da609383fd09b21da456b8a6915822b3495e81df0ae62a244f2874115a5))) (q (q (ReplayFast.packedGroup 6 0xa0419240798c060bdca0a8d7080ef03e4240405b86d601da025c05b00f203a402280b9009601f417280df01c2124c080805b008a01e4025807d01d202e417280df01c2124c37040e18d4608d206fc875094a35840a4810080fb063c31c835908a1012e05c805b008a01e40f883fd01d2030406282ed08b2339c32583af0c7221d415885730692040c866817d00fa038482c918f256e012c0cf85e901be18a43e481e114a5037e3cc879b0e261c8429c80e501be28c49308a2281bf078406f8997048e32ac09586530005039655b92611535038627e94512656143c01986fc8173016c022807901d2114c044864101c2169c05c905d085a0e5437140e1808a03a403c805b011219040f881b107fa0bb43ec8ce727ea18e42b98d310636094c56d8acd156e1f0454d408988a6103c21680890172038437140b9831e18e41ac8afe81130bb433d8ce680b701140748079010e0ff4044838d1b2a07c432481fb029e039405c8c211fba0bbc87d86ef06b20c8c46e805b098a130c7ef868904c2093205cc38d017103960f8838d018a0ebc05c8b4901f20394130849900b602a418d814515350396072814fa662228c28840e5818a0ebc0f88649071a07ec2c080b901f2060426281e1132e1f242e383831ad902e6324863908220d241558c050985022602280e900f2021c1fe808901e202e41308525028e0392078c0a7003e014429240b9808a0ff403c81f101d2021c04491411b2a02e42658ce501b24dbc2ca82ab09860d6431c805b21f61bbc8c78fdf123e0e9c0cf8dc3049a0f3479340b983e2021c04488d91b2a069c1cf84810302051c23c87430172308427140b9a28618e2044d3f519ca1032043cd9503e221d4252842709c629ac1538b4911060c7c31c407981d20ff40228087089204dc03c80b9143203c4176836509620224719816b198d03c60c7837109620d6412240b981d20ff4022808700f204dc22482e303d607cc05c836501e2000c1b784b10112381472d814f0532463c72040b9826e112422985a7096202241d48e6f1cca331c1dd8a8b153501e622480790c2a0b8c0ef80b9127a08541ad40b980f2185419a80b913c9021e07480450592021c0e5836901d2104c0eb834f0645104e07485d08683114c1cd8413213e41746fd41cb831e0dc41ac81cb0682114422c810327ea42dc37d91a688a303642288c0683970dc41ac818f07362bfc536800f19cd021e16480e907fa077c334865706d201e40438689039634b2344c615159a2b5c55480db153519a61b88a950ba30dc402d834f231e4e72164c36f06d603a402281eb0ba207cc2e782c9152242cc81683230266481c0188cfd046a355c06b84e2859301140f981eb0b86114427a80d909222fa416445cf83e6114c1cd84130b9e417407a45d1808a07cc1fe80e90ba207cc1718bab05aa0224545853b06de366469684fd03fe46822e8c93d13ca04942798ad7159a2a6c04491410a5a195c33480a9026a40222e7c4530587282c16145c798062cd429c8c25148e2b5438b431d87521e9418e45c588a2221a0fdca23148e293c5298a2701b714b42bc80da81d301140fd82e9031e0c648e985c308a2116407480d9288208c431c93fc851b12c42248137051916d609990b3006206621d3ca23149a291c50a83a713ed1696279935c8a83190433984eba66209e21b2c36512a907ee02281fb210e062454b864909d60e342a08c0d191231f46168c4f0bea160e1d28391199515062a08c111902314c61787c9154916066068b3d149e31f496e8c2d189e0e9404f8391000612646ed454187061e3438c8d6d0a73300c62293c1184913ae8438a9708be103615584c326de1032261c2ab0c9232246088c8118a62f8464387c9255a14b423382f308eb13ec3b5445f952e13f42268c19045e124c6b4418983e2129443a8c850312132c23782a70fee117c2ed8d670c7107ee022802707fa07ec258813708920a342a084fd16ee39944cb8475071a113460c828528720f3423f8711205e130c2b78fb50e75130e7da8b2688eb04dc2588449051a2ddc732899719264952146c2ab0b2a39da0fdc04503f60ff41c680d326dd07ee0228027051a0d041fe81fb191230445a089cd1902294c61783a5024a10f404f8003016e0eb46f28de309ea047c6d4816b196107ee01383fd070607ec1558b2083f713f48d0935f03f6330406190a2883714b4196428d87fa009c1cd82bf276a0eb406982ab0b2a0a342068c111902509c1d28f72881b0e0c59043a7874a274a069c39b276a009c27e80b31982066410d80d321661be21c9c337067231e21b2c999026e1124055866512450d6e30f86c9064309744bd42e389d629a2163c64101e2365a103c2150d99077e07e8bab0ade13aa07ecad70ade29a203ccadb066a2732022c079007a077c02280090bde4ebc103860b0ef20b1c3e680fd07250b1e03c81df008a4ebc00488d51f7e15cc1039017086e16ea15cc35b0ef10a8e8f888dc840f011403c81df040e17bc1ae80090c161ddc38e83210c0600f49fd84630236296c0ed8b2b06e22a5442d4207854601120dfc2e30ade4d3a022c079007a077c1fe8a9b17f62c0c44c88951516085410385a10f9a300c9568c11144609ac604804509b212ac16381bf0ae22f9a135c57f0ad62c82022cc1114462a6c10a803d008a) (ReplayFast.packedGroup 6 0x18dc12782651a1504e611f8aee805f131c1c4802f029e04e42dd8f7b0a1228f4901819503ae0ba410185e7064605ba0cac42d01361b8a0c7c14f0136170c2dd842f1ef6142483784cf0dc505be0148604829f053c0b74189a3e216f20bac975069a27020b7d32702b24dc20a7c4fd0136053c0b7812d0dd505be2118880829f108c8b0906f099e4f4209cc13926064f0a0a3c7b302ba07e2084c201050e47c408493d8821b003c1cd8b7b071e04345d386f70ae61d82086ca0717321bdc2c884fd021a051c007846f08ee13745bd864d16be12ac96f414787c21bdc31581472269052630d8b4e828f47140e9855710e104362668b9919ca13345d383e108a6103c2d380f30c962d7c2b983a50576407c5bd410384f644d2080d1350c8a4042074c785076103964aa827d12f503861978b9081bf1aa410240d39aa6505a064c24b1a5502e606186a08133354c7f04087994a021c1dd81e0812f0ebc1d680c5021902561ba83ac810326341d289c080cb4f64404405b9bf6001a004c00900ca492c02d8095003a0264016808107fa087404b8ecf000e22ac43d88fb1046200c41f809f04fa08546d940978012016c06580c7017a032473d809b012e02e41ae885b123e132205cc05b001202e41fe924b0116034c2f787250c160ae496c40d390f6208c40188c1040e20fa05cc0090196031c914885b09c50206004806524961f5406580c9018e026c2cc92bd0102421c0f8816d017102060048065249603240658599257a016c05e801d010a020202dc00900b6492c06980cb01924af41ae859905d218e2069c00924961f5402d81f107fa032c06480c70136167c0b691d3017320e405c85ef0116466a05cc02b003a04ec06580c90b3e025404b890911820ab4304880280b7002492583fd012e022c06580c9018e026c04a802b003a026405c92bd06ba216c2cc922905d204ec1b8819702ea016c26440b98196492c064859f23a620e43ea808b27f605ba040c0bd019611840648599018e39ec00e8099005a034c3e88817103e2094409880f101a15fc2208f7680cb002405e801d00ca020406580c7019239ec0168eb506460ff405c821d06d2094a069c2ef043a094a05cc7ad0672208a032c0650012492c06580c9018e02f495e835d0b320ba42e1837109e607d2032c0090192032c925859f23a620e41fe80b900ca0a3205cc0cb018e255a028c051262102d62bc8760810f06a40438eda8113110491740878352483c70c407d82ce354203cc617237901d61d28de6809732848cd4045894a2b4436f8194801712946424009801601e404480b50096001c0228075010e0984108800911de4b643bc86c50e2601f47ef83950dc6132c33c8b1b066e4bdc09581c880fb002431c807d069252e43254089816a012c03c8007008a002c03a80e1010e09849a788d5261a02241e6943f01720b947ef839502020bb437040b981c2339c03e4089866e279c05c8aaa810f21d422c807d05ca037a03cc0450096002c03a80e1016a002422980890c8201e42e08d05010e083203cc04500ea002c07088a5009602d40228075001603841f288d5011219040d884530702113403c86e3010f45941ca407983e2063c31c820d063634c40078253071e0c3c55c400b80ea02d46ca804503e201e430184cd257a0d740054079808a01d405a804b0012021c03c8a5b0702182c069877880f302d40258079037e012c05a804500ea34146108fdd06c60a8c8d0407980960e0405a800900f21bb45e6919a81c3134c40887c2816b011403a80b505d2170c22c807c816b011403a804b016a001c10c8211152e0e040c480090c161de43bb86c50e261c740698b0f160e4bdc27e812b0332330411789eb0716051c1ac891f0ae215bc12a8cbd15ed034e96c873f0c3620cc24d80cc816b011403a845f152e012c1c081890012182c3bc87770e263ef403c8b3f1b5e1df497880b50ad64b9452540b5a5ca27d203ccbdd0702034a03ac04500ea009c95e835d00f101d60258075016a512400483931a5102d60258075016a512400480450b82012c05a80450c0e114c0708a1903d60832070c5cf27ea0d0453640d38012466a05ac04b00ea34a459d856f0676512203ac045009601d4174818f016a001c2e188bd08b2171205ac045239601d6022804b00ea02d400380090702034c5ee8d5881a7086427e84cb045e33043fb80c327f902d60258075179a034c003821100120e04305919b0ef22c1c05a86c50e264bda069c04b00ea001c5e682190436002436f83811ab213f42ce87e70b6a125203ac0450096181c0698075099e132c3d88ce50b2a03841b8835908aa1af2070c7b103e60dac06c823116961d9c1674075808a012c069800909ca32141cd81fd234e0e0444585a50efe1d240708075067226f44c4934513850386070888b0efe1d2423d80e5067226344e3863b13810396445877f0c861de436280e5181616c43f9862481cb11bc19c804103764e544dd40e18672254a069c0d300962f3423d80090702222c8cd8779016a1c4c45a40d38096011407080d306722682070c045179a012c004838101a6182c3bc87130e7e02d42b7833919d1034e1cd80d3057e4c4407a9165217629b205cc57127820e44609404b808a03a4025860309a6133495e835d00f207c4005c6390f5e0b0443a8cf50016)) (q (ReplayFast.packedGroup 6 0xa06610828083a32c5c0048b7305162ef40e88c3d0ade078c3cc8c39146648dc62041d180122dcc0e8828b866630fa0e8c28d177a0a2c61d8c3900120ba445986130c1e176c2e9812d0b8652dc07d811f075e2fac2568b15074a05fc1aa81d1145619040f0428b80122dcc1458f6d18810a36146800916e50a361978aae851748dc61f828b11660c649a1428b955e48dc19b8c3e822f15bc10a8b69022e3f0a133c5970596099a140c2ef0e1e5012138c78522d106a62b5827d05ea06a2070c0e1158d09961798f1a84ab3d6c7d785211f41093e7ae851d1f45032668980c91a9d093621a86312881092e2e18fdf0a1508fe2dd8029246e10d48734115826e04cc08a848e846b08448d0422b8bee0d3431487990da632e4115875c80c71e0c4c08125143500660318093003108961ed9117236d04f6237813c834f40f41804011834e00446128009173223c419888e3137d00461f88225002200245cc832f159a08be17485c3283603ec2e94225948e2cd40088c6918fa0894612809f087e116c117838f11462cda117c2250022116c601800917320bc463e8c69184a10fc59a8a47013e15bc0d3851104224cc46478771204e0c0409191a70f5108960d38b3518fa15bc0088a4700122e644788bd70c361e34397832f159a0a549248c5c834f31145238b3500122e641788d87116a105438a81a7184a15c411a9254834f2cd411281a718f9089610a8acd04220024478822f0412475c174858f006209c20d3cb35046a0b6a008c01118ba11b45238b3517ae069c612857105b9069e0088c5d148e064c0048b9905e22cd4478832f06622b344df800b188a361c20a92310e221c6c3688687068a0a4c8d24011844a13f411f844d07c2004426681a7050908fe59a8c250ae200245cc8bd7099a32041a68cba844b00245cc823f049629ac112424b97ae31ec59a827d047e00245cc82f1148e23c46228d870662119c4df841508fe08543888acd0da216a419f840d0692134c26589ce847f31ec30b8c25047e31140048b9905e2291c40a846718060e4420a85d90422091627c850a847f2cd45238c25013e11bc5dc839d094a26fc6ab8125000508d630d8bd6833f17dc0cf423184f62dac26041c785d210940e3422f842a474c5664225866226fa111cc8d05510836503812b16f5081e87883b68407109c40c41fb8bc2178c09041c9839207ec6578ec883f70ed41dc8eba83933b0c75f83bf1d6d06465ff8191199e146c66f4191878a0f0c75d415b82b6064468641b1804215f20bac17503620ef41dc8cf283633c241e28cf082371a5c31b40e3896e1362068c6e503b2116427040b58376002405a81f90332046c0688333000e2b7c5a88219043608444fc856d109600f404f805d100a1dcc3828643036210fc2d68b57008a038c5a941b184f615b48d683cd226a052c5ad85470b5d034605a8b030392046c05a8be7037600f406881fb17f606c41b881db0eb506c601e81bb023602d45f3856d01a207ec3b9864324321cbc3f0845b1136066416885b311d206c46088203144619cc3d888c518064504216838f0a3219720d8c0b50361080e5118bb509ae49245fb41fb839202d444d800916be06640fc8639176a0d34608810389a2134c3d840d1839206ec08d80b517ce15b40048b5f05e2226c0cc81f9007a2ed4511809f0ee61e1c71487050da230246f580d1020609ec0c983cd11ba2fdc8d7842f17f61fdc31c41c98376046c05a8be70ada00245af82f1007a0d240e48bfb1606288c90c8787013e1c1c36891af079a2ed4081ce291bd6040c60441c9816a07e458183490376046c5f3856d00122d7c178889b007a0724608835f06c22ed40fd8bf308ce1dc43c38e2927ce1b4460484f91bd609ec469913483f707c452f84a505164ad20e4c0b50376046c5f3856d00122d7c01e85f70362486a08dc11b001207ec1998b5313f200f40e48d6283fb1c5497241c9801207ec19981c9037507ee05a811b17e6119c511812b037600f423f871505b62c0a08dc0b5033207e400481bb007a347c476800b019e0a5408d86c116be20545818c0917ee300c17882db09f64f8a0fcc009058a00243e98b5e83eb002435f41df80122d5c1978a9283a724b42538a8e839315bc56f40b5801206ec05a81c90f321e7c389873d03a60cc40ef87e3257e2d4a0efc00906622d5c82889f883a7183c2f485db12b6261417881d30fc6260c962947b12fd074e389803d1302119c34e84fb130e1b2c8b041c9816a48dc0dd81c9044a26320e5c56f2645072691b800906622d849788b58816b485430785e9246e06ec05a8bf517da2be42bc856f164102d630785e90bb648dc0e481cb0ade142457e838f0169072e233803d2646287c30792370bd220840e4c03d176e2c120dfc56d104106ee0dd8c0d001219ba0ddc009246e303c5ae8bb3069a06ec4c4921514422fc20ddc00906622d720d8d1ef180506a61a681b8834f04248d0419f802a0d34969419983320656004819483330cdc0048222832f035431a419596be0cbc54d414fa80229fa04dc32f16d900be04d814f260600bc1f683e7018a03546c8402f829e00bc2e141758a8a33da0b7c181021606540b7803d12fe2514402891282df0c8c5e2819702de0c4429a8174832f257429e8961087632d20cac259124e242c402892e82df) (q (ReplayFast.packedGroup 6 0x184c2ed805700ea02d404a807b161a0134284407b8012012c01280470c26183c2ed805700ea02d404a807d0f2601ec09a850880fb184c30785db00ae01d405a91410a1204d403e817480eb183c2ed80350c2648dc0048cdd0a1614242dd85c30496084409a851305a20ba41b78d4106d2463c0a8816e80af00d400493d10a12054c09a8fd30216401413440258096011c01a8009029e08bc023804b017e00d4004845b016a025401280a100ea036c737809700ae44bc0b580c10106352a06dc16902ce352c6d08f10814300d48b080a101b6448425982a881b701d47cb8ded07ee3eaa03ac0350965009605a803508b6011c05f8025224201348b08075028e028699084b302c901d68b09121016a00d422d80470012400c3cb80c528c201d40cd404d809a020c07b80a1026a036c744815d1c61036e0b081671c05028676381611e21009601a845b008e02fc03d8123004a04d40508096804b02d401a845b008e458405493211a42009205fc00906722db204bc0091e2239bc83a90031d8e058c6a540958876328a031c14b08c5012e02380350546053c01a804b2426082400f8047032207740e6806280eb3494008852d1745018e0238191006a002409b8125096a38cc5ec836f20361bc2025c047006a0024151814f05d251e42e184570129011e004804712ca185c03a89690296018c9fd4047801200d44b0807512d217bc031804709fa51ec4ae895b096610ec02588350a6e25ac20e896680eb0024023807512ba45aca3d40758012256c91b896b006a2584031843b26c2081c39b87350ae61c047de807512ca45848db838f079a0fea03ac00926a6258a031c0470012018c4b284fd28f625742b8894080c700242b58940808f00d40048047059612d44b4895b00c60ba42e180750a62258a03ac94112d21edc6508f7f00ea15c414d895d1be2115c0784075a33617b44b1406392c2256c4b38537194225042b78350808f4f2401ac009006a02fc02389690fc6183c4ad895f0bb617a44b183a524c6332a023c035017e011c491860f0bb614241c78913123a0e942f487e31996245a023c03500c601d491b87e30c1e17a402389931336263c2338947012e0e3c8b0899524020c143524097806a25fc1d28ccb131d011e03a860f0bb61f8c91b803505e2011c04b89a101634cfc20a409780522292023c075006a1f8c09b9237012e267c4a78047138215bc12d40978b4202d42969237074a025c4a489a50ade18542bc914112de3ea473384470b2a08ac05840978b4202d41d2852d05e204ac20a8e67042205ca03ac009006a02fc03189990596472c1788075254225ec30d89c912aa15bc46c80db138a025c18581290cfa51ec1cd84cd009d04a601a80bf05fa268a06dc4fd099a4584a3d89ad071e4d444d14097817e00d4714897a80eb25ec30d89c912aa15bc31085f7069a111c4d68ce5138a516c869834280c702fc01a806312aa1f8c3078945129217a42c1894e80c702fc01a812900c601d44e482e9013e02fc1f88541037a00240e440958106174a03ac12907e21504031809f017e00d400881bd13160254296807480c70fc409485410ae2027c91b87e3026e000c2828063008e185417f80db0fc604a404f83f1006a002452b8981133e26841d285d305b22c3404b8d7f1b6a0c3495b8dbe8253078c30a8571017e00d419791bd0251078e05f8035065e24f491b893e825324f43f1892d278224c205fc607001200d419981e3000e25749988da5128215c40fc85ef025202fc19441e3806a00241998607059625048e589670ade25640f1877912c6413c0fc41bd889206f20a7c335001224a40a74295a2fa13aa148c00904ba2d3a094c5371922466a01ac339006902fe45e8294806b0cc40948191024a02fc09b800900222d7c25883a5006a399205fc12903220a440048331024a00445af8095074a02fc733852d17460ba40e4c5d328e2170c22c8082817f04a4008833100122d7c1d28291012a28ec14c848d0392174c0548ba309ea14b405f41c985220254198812900122d7c00883a514760a6424687972556400c17381c90b860dc40b08ba3227a10cc78642999d82058c0b08d4520063c2a148c33102520024494833514fd064619880090672281a094c0090fc6183c2ed8137066206444fc8a0313fa0e940948335006a2744733852d140a0ba42e985091fa6170a0c8c009246e1f8c19882f7024a183c2f48299052206445cb8b9b16ea185423393230ade2ba20c8c0090fc604dc19882f7024a183c2f4829905220e9401a8e670a5a40a45bc40358012451404b87a5075e0eb48f980d701aa00d40a9823b00f606440b187a3077e32fa14cc7e306620bdc004833514f229cc75587110e3a4982148c13700120ba42e984252242025c1488ae115c6160c574429185d21094001809f16ce0e9472b8299052238f472791d3043229ea17bc137001202d4031833514de2b7c17485d3084a44843328b5085c71c447de87170e9214b42bc8629060e14a2165c00912520ddc4b442c98e561b5469e42c5871e3492160c00926290aee07a839b094a04c403482b9a622029c98c800c855b17bc1cd8d250dd24c6c21b83cd203d0a9e004832881cf183c30985d30bba12b4041879701cd0a8e30786130bb651ec25642958012174c494428da0ae092a145c3a51445) (ReplayFast.packedGroup 6 0x8fe03a801d03be18544988467124e15bc991890a829b01d400e81df0ada17d401e843d0cc224da03ac14d00ea12b20a6c0751262025449a814d03be18347f284670bb624fc99985090e2623ca0a6c937007a01d44988089126901d649a8075127e025401e893702ba077c0a680291271057622087f080eb025449a815d00ea07d401e8441005a0be449982a3125e116c11f893916ee24dc1d28c97062508fe01e823f12690a8e01e89350736003c49c823f8b2624da0fac56f124d05767f28094829b24d403a8fe50c1a24fc2ed93530a121e643cf838f0e261cf40a68889007a4d84497414da02a24c203ac1df005b00b491b82a300ea4f44a33402d83ea17d491b83fd094e183c2ee85db2666142428580f10e261ca41c790e320b208748c79015074600b40ae8a5d04d62acc0a68647079a3ed455641f5a46e0ff454082f103ea129c3078ab90bb6142c108841513cd07d6198893e83bf0bdc09181df060a2ad20efc1f503be299c11f8ac52956129c4298ad90bba34040dd89f1154d0bde1608ad7001229f4185833105ee24ea185cab513c604ac182c8b50e221c740dd92611595077e0ef893a85ef129c8dc400b9a3e002a16cc00911ed0b360048c8a859715c420042c39a3e321215bcd1f11c50aa62f788148537075ca23402b8056113a14cc157095d0a2e2ed885484d318545d442678ae2100a12dc56927b908fe0ef893b03e207d4254908709ee32cc7ec8883003e4b3a0fac2c115ad077e198800914f9074e00493a8807b06640ef803d095207d201ec1d3153a2a4c4ea823f151e04ac01e85f524aa22d438887131f7a1cdc31184e70ae610dc2d185bb037508fe0ef8199094e07d20efc6130331074e91b81988253002405a801d025208f419b832f032a07d40e981de825302d40048129109629bc01291d3047e09362e9807f049908fe0948009016a29bc11f91d32392007421b857316be2d5c9bf8b60847f02d4012801d00122d5c0e9c60f246e48542ed8b61047e2d4a094c0b5003a0ccc1988129032a2a4c91b86130c1e074c54e85db047f4ccc117c8b70a1104a617880b5045e08fc30792370bb61424285838f042240543888fbd23a615cc1db8128847f02d411783310666002444d898b23a62ed4511812b0ba601fc11f824d80fa079c385423f8f9e3042117c0b506620ccc00e8009045e226c4c58bf305d2238ca0d807f0ba508be05a801d0c1e184c91b85db0a1208bc2568057073635ca117c0b526be183c2ed850b02ea14242f49237003a48545f68bf515f208bc13588e717dd03b607691a0845f0ba48e4827701f6368c2028cd8845717e429a92e6844b186416d419780122c2a062c4fd287e4c0c1f380d7018a065a100c56f0f1907e6004832f1745011e0048b47008e0ccc5e98613094e07441fe860f246e2d1c5e785dd0bb607e43889263202907e65ea861503a2119c5d6871d2692504c27d8bc717a2191c6eb91a10203234c08041f794b237ca0f1d389234d07762958531037507362bb8206818f031c42d87ea8393470c00341ab8c0e02520cdc56d157d05a626b870a82c7116c64741518bfe12c2068c00902c5007600e84cd003a05440c884cb099e50f40a781690ede170c2de80d106e105a60a7800902d213bc22c8671196600d20b4c01d099605a20c8c46f239d063e1d28c0883130cbc5c34175945a0ff4133416f9a6a27120b3c2f11a0d03c6a29850a814f293451b8a270a96281a04dc09b1551007600e816f0b79007617480a702ea00740a781670b76075c27788830069029e0ba80a701e105d600e87750cee1dd40b7c14f014e09341b8416b8b720dc20b4c0a721cd059e9fa90f70dc103c658481f6803b032c06384e31e7a032c06384e302ce00b405e801d043a03c20b3c0cb018e48dc271416395a60cbc5cf4161a6063fea0aecb75065e2ac20a8c45302a213342698ecf014e0ada0a8c0a71149053e0f8803481e3029c2b9870b1d9e001c00888fb11560de44684095812a0b2a053d24b01e2114c161814f05d2053c27e80f102a2427c079850f073e029a0a8c14f069e03c4112924b09fa114ca26815101b2075c0ec84d30c9e0e6c0a7807709ee08fc19184b10c0a05c450b415185da053e21280f0828f28c4513828b07dd04d60d580db03c104b62b887708253105451240f1a34203c447341259332166c49140f181e2492c2e1845909fa04b4101818e81e303c41b4818e81e313f48d091f10ac503b60c488dc81cf17cc13540db80220e9454d40978402025a05fca07065e2792050c0ed113d025e144938b25a902560ab814e80fb0ba41b885c30b7a0d8416680fb0e95011e0128035008e0cc403dc009185226da023c025006a48dc19889b9008e0d344b94047806a0094198923713720cbc49a89b1008e01ec4d984fb129a06a44b9407b804a0cc401a860f1362260c1d285db0bba0cbc49a92371372015c4da92db0a5a1e6c3ce87210c860f7419689a70c8e264202bc60f0bb600d400482e90ba6170ca5b80fb01ce1172023c5730af2474c4da4025806a0024023802506722e4401a8009004a2b9c0128009006a011c19a8a770c1e48dc5c986150bb62e2c309807b0e7e4ce43b181d128f62d5c5b280572392106c5c7407b801215c41518b64809b04345c3404b96de10fc5d240258096011c00480250c1e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6434281b50002027498841099246005c4e289a3011e13344d68093832615546c1408f802e27142b589cd003a338c0474057802e048c07a8448802f015c09e8211012604f4108892300ae186c08489c9002e26644aa8125006a26dc103805d0e0e09ec5b591ae802f07dc36480570c3604244e4801712a907de15f839b027a08443ee8321024602545d78494827b04f4059838f00ae186c08489c903ee0e6c0948999024a4e3a0fbc13d00ae186c4d1844924a906ce0c9946b0e2a0b2209ec109139215bc4aa408f9af6023a084c01d136e04244cc81290876025427e81091332474c284858712aa0e3c4e68571024a185445d4109846a082c02b809385e6268c67c8091871e4582047c00912d102362b582288083159c9df4029801207dc004808f005206cc09e8329043601040148093011a02448e481092122374c6e68fd11a4906ce18f800900520ccc3da413d805200242db833300822144426813d0fd1023e02082cb0052023c00482f510a206cc5f2860a8367186404680910422209c2b791d4811f00a42f8808f00122112047c00925921b6439780290be21724020808f012613044284041801206cc014808f01220ccc43088450082209a0d9c0090126023404881f705d247248e9935f03660c546e98f75080e0a520fbc02906660cb440541b3a3a64724014814b17ca349427e85131952102c0d9833b07c207da196c33700510ca6199886085971de400482ca85eb0ccc01442cb8da64b240148333108909ae2668c1883fb3ed423685f9074a4da209ec08f0126023439340418ade4672014c0290082184c25184a9027a0c7c3e2413d8c2612a409e831f0f4d04f609e81fd0d0504f6047808d234901060148801008223e400e8901027a22fc2b38617011e02348d8413d900220f402088f9005200744808567011e024c046809110f2360c36b86b30e0a1d4c16582a1150a1542020c801107a00a4047808d012221e496486d70db21acc3828685234a22fc00e82cb120202cc2b78a42805300a402088cf01263ed401480410e621b6c96488788083023c020813d063e435c39886db25921ee209ec041063e1f1a020c613011e02342538041115e21b496486d90d0a46943fa40418c26129c02087310db64b24020872b0e4221a44329261036501060498fb480530cb419c80290c260104023887d0c2a04f41358869094e1ee49b687ec84d7023c04691b10fd904f62b7882a808300a4020808f011a024496486d90d0a46948ce856f0fc90106309804103a2129c194404180520024020861325921b5c3828eb104d6129c09e831f0f7d04f623783e1027a47140ce888c84d700a42d08ce511390106049809104d64b2436b8753008222e425f88c280834b2436b87051d621b6c3d087530daa409c049809108de0bd447e88ad0ace01042a842f58126024425f83d710b109ae049809111ca236c964921d097d00a61358029120a21dc17a800910c10bd6047809105ea0d341a3833f8db6363a0fbc1b3011a02440fb833f1b7a36fc47585191b8d07de0d9833b011a02446e988eb03ed0cfe046851b0a3a37a42ac85aa8677024c0468de11b8109ae19d8093012209ac472804711b64b2436b87530aa606ca135c33f10fa21cc1fe88450bee06cc135882a867f0cfc047809123390cfe19f88fd0ad6210219fd2c90da64cca19dc08f012221dc47a919d0ad620da19cc801065a241c30a808f011a20f419c861f0f1a46c43438707117e06d41658764867320f4483856b0ae223e4454800f11320e3c1cd81b319d622fa196c08f011a48dc43c92c90dae1b643828685100246940da88bf0246469c41e82cb871e024c165839b11510ca618f87ca864b035c65b431f86620c7a032d02100c90c8e5d28b930b262e8218fc157004906862af85150ac504460d0881d0222124218dc46f21ed0c462fc85fd14f10c2e30a844285f30ea48f9855c85ef336c41442b997360cbc567416d87d2370a098c87521ee05b498e8bb880d301a407a839b0262471c15c42a3857e013a103c61b0401073630a8313022b04542d082a3069a002405a844102ba073410384e70ae61cdc394924917021bdc5ca42a38b42119422080b4822b168405a844102ba11941a6800916cd015e11f82a312fa0c2c300897512b204544bc82f900ae25dc2bf84fb06160bdc151897512fa17a41db879b0e8e148c187c3a502510c2e307823e822b0a8c4be8115008e0c160ae8128822b0c2c4bb801d12f2159c1828115061e25bc151897d0c2a108492a430f847e128c1cd91c6822b0c2c182823f061e128c1cd80f50b0a015408a430f92220c2c4b88977054625f430a896f08d200744bc856726450c2e00e8979060a0a8c4be861522c20e3c1cd896f128635ac1004305825225b4151897d05ee00744bc856d087a35744ba42f9865e01c217bc23f05ee48dc4be42f7847e04a44ba852d12f214d403883fd12b2015c4bb89430bf609aa151d237047d015e02b823f92f6002444b4115822a125a0fac585000d05361a693b280bf017c1298071812a01d400e81df00e224fc0a6892f126e00f421e83a50a5a0fbc3c58930829b24dc03a8071127e133401e831d0f160e944998137121615ec4958d0f03263852038c075003a077c2fa814d125e00f4218823f09460e6c0349483126e01c40fa84370cc1) (ReplayFast.packedGroup 6 0x11f44f7856f145d0506161801d056e12ca096c6d1205e064c1188f4a821b04ac2ad830081c3074420a8a40804b009419b80e0804b48dc11e810d004a48540c281178c1e17742ed850b0a1203c482c918f043a438c1d181411b860f640ac90e6804b0cbc012410d816a043419a8009065e04b44b3896b0c2a045c4a0412d816a0434272832f001248540c2812d16fa2e9429d844117360c8c1d284fd07de30645b7412d821a485405a832f066a002430a81bd022e0574574410d865e0cd4004810d12d62584004832f066a25044b1830b003a259a086c613065e002490a84a903a22b9c10a832f0012502c20a8a0081c3002419780e115dd03a619f8dea81c30024070832f066a06144b440e1847a002407480e1065e08540f1833512d204b45bd8195140e0834546810d16d9045e29d868081d308f419781e300120cd44b4801d00ae03a40ca84cd0a762e9c57782d5022e2da42bb8b9e825b0cbc0048a07047a00243d580e1032a0cbc0f1846f025a12541c78188825b08f409681e38c36021a096c32f00122bbc10a812303d22db40f1812c83d30cbc0048aef042a048c086c10d173e15ac3b881e3a04e0a420c4c39b16da10ec4628aee830b0cbc074c33701d208f40c28613031106f60048b79174a2e5c42e8028831306640048b4f08da0044503904926ce4922083c0090dd20ab408340e9866e03a2083c43b123503a6197823d020e0614004819503122d3c0748b9109560adc5b6843b0d1a281a074c23d00320654004801d174614ec31784d101d22bbc1b4801105aa0e947be4189830a186400483d509b2129400e8b7b17460bf42b78aee820f48dc0834185865e00240c28337170d061691b811b00122e043078025242a176c5b8850916aa0e3c6754029805210e20b7c11b0bfe3eec01a416da46e046a0b4c56b05e6350a0b2c011146e2f2c61a94390bf204ac4eb4161a39200620aac00917090516004813d866e0ccc53a4125933a0cc45b8411b824a319408d921507fa183c61b8b890bb60bc42858211082a28e2092c00926f1046e18f89ae8223044412482631ebd04461288f7e82130094199800081fb18ac2ae40f3a0b2463c0b6409d8296466a024c09d1581006691b808f0092333400c8057001203cc070810903b6044407e925682233334004832f15de15bc92b4109809200640798371152a308426d40f3a46e023c0248009010e03cc5608a7f13ca11b42fe819306a60c249f040f3810e0254004809d065e2bbc50382150326435c39590270522048c0f4820c81cb17bc00480e4811f0064160804900120cdc345808f01cb182c3bd833314ea089452a40c3801245ba047c52b0d75006691b804900120aa406180f3246e025400487eb01ca012404782e50031023e072808f06aa1c2c41784da81e7002491b80110552012404380f3158229fc4f2846d1b1613ec06880ed8b0e03b2079d2370092002415480c281cb07c43ba837081870cdc0048011032a14d41d2809d08da07f482483cd0e3e1c8ca4b86af0e92034427d822b0a4e150c2a382470442090414e8aee813b00240c4409b93ca29a40428b3301a20b4c544408f85da10aa043c009169e0cbc54440858012026a02bc1f903bd012600487eb00ae0214024923703da1334255808f2282142c2ed84d5010d023e0049151231e09840c34087a46e015c02481ed010a1334255863302d24bcc05a822309020592042c0570092133400494ab245217540f680850c660fe40b484d5141e4bcc05a82711a5a137c0548053056e16dc3f089ed01b6378a042c62b00ae176c02481e703da48a426a80d906de0024078850b046e438c16740578092133418f8009012a01c494e86130bfe40d42568a0f0d560fe426f82528093012491b80948093015c2668009009248dc2558cb28093015c266804900ef48dc255404986e203e40428049003e00240c284d702a9015e004846f06e2015c24780771965015e26684d52452135c3718c71010e030c14085db28be015c1c28077234d015e05a846f0012015c433903703c61322043d4ab09aa48a426b86e3016a133463880090472036469980f300ae469c0c09145206e0554043918f028a018e4e8833313c9015e237848d1a4e0ea40544019a46e025400c81ed032e1a2c0ed80a31fda10d48db80628033065c345823906e21fac6a982ef003203b42dd814b086e406200ccd530e16161c2dc81d702960584373811b2336169c4864017863e00060008019002e11bc04783cd099212cc0884017800226dc02b89c9013a266400b89c50ad2185c0b787730e0a04948d740579246005c4e28057002e27144aa80e5013a266400b89c50ad2185c02e88cb042a15cc8e9893c813b006400084b31111006600b89c512aa15ac04e83f1124604dc224808f0002268c30b861f0ee21b2438a83210426085c25a9323246221fc23589ad00320e3c1d594831cc902764aa8999026e1124491808f002e027c1b281bd018603cc45192b3266202b40108289100e0fcc71f8e59051e3942047c017138a039400b89c512aa15ac8e8805789f60042000c001024a005c02b816f133227142b48617003a2724094843d214a0ffa02bc057003a272202bc4cd139a005c4e28577000226642b48268800308fc4aa8001099a023a000c05712aa042415f8923002e27144d681931b06)) (q (ReplayFast.packedGroup 6 0xe5c1cf8053026e020ca3e8037019206ac066c219045a09ba064c1f303d6028c68e40c780de180c3f5862f018300640818370811f180c27b815109a21cb2037c5e90bb6006c303809d01da01bc1af83610c5a068c8db88dd20220a1c5f28007039202cc02c80310c9a0e3c204836b0506276405e406f813a006c06480c7013a03b42ed806f0a1e19ac19583db25e901be2ed809d011e031c0668b77028603b492586030bbe177400d8607073612ac06980c103da03fc0d18153026e276c03740d38bb60274063924b0036034c7f6406f82422bdc5f2806e81a7035453840cda496006c07b9161073e020c0f38a7109b5031e047809d0bb6032c063850b04da0dc2065c01b0193001c69181e522c1031e047809d01da180c2ed85dd0c0e2ddc1b882e705c2083c2309161018e0e6c25540c79a02031c0c587330c99031e06381dd20121b3a063c9db00dd02f6514815925ad023e04e801b2342348c46e862d011d027604e860301770c7c30387eb0136042204ec60300361fbc04e407d886a18ca03bc07d0ba5006e00d84cd0c0e12ac03b40b98c161de43899317004a4b940e940a98152025e04b93fa8153186c30b827f0832033203bc01b00ee02a40a54077803601dc054c4fd234219ac1f080a7a34213f4052c8d30cd501de03b80090fd6328404d809d812e022a04dc03b049a474a04bc33315d5022e2f7809c80ef181c039c31f021101be004831f054e4fec2b793a0803713343038073003612cc0fa401ba6b601cc914846f099a01bc41891c71a020e64283801b0362349c6ab821d09ae0f8c315862f0f6223741b88bd9202101be0378073899a00e415b845b0b6e11bc03b8bb9011601cc8d3817d1a4e4c8405480b4811711bc82c918f01e634bc50840778b6e458433a80770b6e48a410c807307a620c203bd35b08de4ddc87188dd0c5a0062039c5b70a0e00e4914821909ae01cc004866b082e06241f187b104ee3fa41b84073891a0e6c451814b161e2a643ff885719de0d5a037c607099a12ca016c01d0056184c1fe806f242a183c2ed850b0a1208441c78025005a0fac32f816a80df00ac031c31f004a01c2015c2e9003a16f42e180630c2601bc07d811f1b46506c91b860f02fe15242ee85df041200ac1b8406f80c64d7c13b817504f1018e037803b0b8600741fe860f2792176ca3d80b904ae018a037c03b0b7a0ff450785c3086e007490a8613022e183c0118bcd0bb617a40788509051a0e3c1d184051a5a508416f806f005a0fac27d869480c700ec2e185bd0852007401780b92842167a011c02320b251dc46c947280bf093c28d85191ea50166255812f0965009e54b8026807b0bc427d86a502d211a45e5403b807a01dc04b805f007203b400e9141246e12ac02c9009081603fc04a815703ce009425590090b42022c6a78f5f1be2018c01d80730b723dfa045c08b02961c2c00880db1f4e146c7aa4059a28201dc04b805f001200e4076801d09564024205838f00b245ec01280630296036c0088a7f156e32647aa851702cd018e7d28f5f1f62036c29080c280b312ac2de858f1f8e016408880c880b31fac255809b1b72463c82c805900c60e8c47f8edd09560a641418071039e060a04dca55066629a203bc51120b20eb404b8039003a00f403b9272807b009401e4097813614242ed80968137415c2e185bb0b1a03e43c88018812f144428485e10149017e3368a2c805b007401681d0807303b409e839b073200e42ed850b00ea017c5088b11231e18ac8e940758a1600747ef83170495017e01c85db0a16180c00e813d073603b49b580970bfe0e84056805f0136052c083405f8c06174a01cc0ed027a0e6c1d080ad073200740638039142213540c684c516220674371856103ee34445dc8031023a16f4a0d85c309f2141c2b9858f07a203ec0038327003a08ec13986c300be01d44298ad314d22a241f5921e80bf056c1988a548073032c1b0835d003a070c06380d305da170c07d85d3027a0e840768039003a0e6c05e80c70386032c1ae836101a6017c17685c301f616f42b98d0f228a02b49bb80bb0a16001c27c874303f61ae44298135014d017e17685c301f60d841ae848d22ae174c3fe81d526ee017a069c0d90e16109c2dd40cb827a00741cd80d302c1031e91480c6817b061c05e80cb24521e443c7418787f216f42e1858f06cd00e61cc839b003a17842f2937d032211cc1bf84870a16031c57b80390caa0a340c3809483ef0e6c1cc8a1110920474588413d81da04f48d3846f1a4e4c0c2b091c7003a0adca3d916b096507a602a937682d7277400e802c827b05ac1ae813d03d214442c687910a12178407d8501092a174c79641e982d604f42c6801d018e0d8437185c283c711c488e416b83c600743c7813d02d605820f1c5db0a1104f628485db0c660d8495e87eb003a070c6a982030dc1026e012809a820f00940cb803d020e04f20d0c1a1161d06e668b8006832b41648c7847883130864811863111b9023651888c1011a004458f82110632474c5bd85730b0e2f0c59882f1189615ac27d854d0372487c3a887570696064c81386b5066209741b982a0811b08648e491d31426314c30a8b1f189615ac3c3874d1896314c58f8011166202320c2d013277a0bea0c1c6670956060a085c10b030200020acc7130e7e) (q (ReplayFast.packedGroup 6 0xc7c01280711352057401589aa80f30c7c4d3406f878204a202fc3bb0251016e1e2812880af0ef4094404f89e250ba026c30927a900ee27e850b043200de8e98a13239100ce10d81b88003006c2ff80170002176c01991a101e2438c315855e806718ac0198001099a46dc01b8fd122c100de01981f10c5e134c0474001803600cc00e84cd0bfe00449c68001190613ec2ff8033003a133401b80112872180c5d193490e224b7445a4001806613342ff938d000200ec01985ff099a50e4008860315de13ec2f482f10d3a1d1431d8b02807717fc59c4001806613342ff80110c0618840008611170e15d42ff801109f6180c5038265169d000601984cd0bfe50e4008803705e200043528c2b1812063c5524001806617fc00880010aea30240c7831d0a5a13342ff8c5f09a629340d18bdb03263bda000c2f10bfe00441978033099a50e42f4803b00021a94569403ba71a04a462f852d074a11d2000c033063a0bc426685ff271a50e400885e90662000401d852d074a1dac27d88fb09a607c452681a317b618bc0c98371011e02bc77c403b85e21a946044037806613342ff86030bd2007400d8011287230d45bd8c4f0c320bc401b8c4b09f61a743a2863b17e500de2ff801b0c062dec019832f156e2304198800103e2231c0c480c08067006c2ff804d00ae00dc01d8033009e017c2b385ff00b6004202fc01118de0224604404f8066013402b80370bfe004402f81d0806700cc2ff85db00de013c627406f8066013402b8079006e17fc68a806e80f31774a1e803709aa17fc00884fb1906135c050406f807617a42ed82f124c61a5202dc2f108ce3cca01dc04d00ae12dc2ff80110c0617a42ed8b7b0076119c30b84fb169e0bcc93185d880af17fc301805716f62db402d8ba30bfe180c037839116bd01be2b685ff0c06119c0a4916680b717fc30185db0a1203b41c79383173e01e480a40578bfe015c60f805b18e615b40e8846705e200442ed8b2f00de31bc52080e1056204ac04f821100061264287406f85e23cca02bc05700b700cc2ff86030bb60cc4000850b19b2174a02bc5ff0022015c627805b00bf312c2c98bf280b717fc02b8c17189e10fc255899716ee2ec202bc05700b6017c23382f10bfe004430185e900de17648a284ab08b61f849de8f9f082e147c7ac406f8bfe12ac22d87e11939017e02d805708ce0bc42ff85e9002212ac22d87e1228a3e7c64e858b031d016e02b84670bfe0e348b384ab1929015e23382f10bfe00441c7838d00a23ccc8b08c2a80a30e44094404f811a142a026c04d025217fca1c80330022180c2f485db00a2013c2858509011a0e3c23e93a50e2101469c694390a5a01445c88c6f074a0bc45e440518882164c9178c4a809f320c5d18c6309f60bc42b2404d8bfe004402680ed18c606ec2ed81fd079a03f2026c5ff009a07442d084ab17e6265c5bb844101323e7a026c5ff0022013c2d0804c809f17fc62c9439148204ac45a8711025a011a026c089016900de2ed862b19c100ce01b85cd0c3a00ca01dc04d173d00de01b803b0bfe004430185db009e4684108805105e2105405f405194fe2bbc297856f0569013e01b803b0b4217fc301936f08ce4c8c05f4037806e00ee2ff8603275500de01b85ff00ad00de2ff80110c0603b468a803705e20094569819908ce13ec8944037804a29fa019c5ff0bd200940438ab70c36357a011d23700e6008c004935f082e28340f691b7006609dc17080a28067283446e81f122c246847f48179014e20c46914023a46e008c076845b09fa006c00887e1234214240ff91450066283404a403380be0952011c1eb03e63554266836b0c66008c145401b806e00ec00d8009006602ec27f814b00a2141c054804f01e9014602d806e806700ec01b8051017600cc03781c901ea0b0c10c811309125022037c14b01510146004801b007600dc028805b00dd01de01280e5058101be2f7814b0171016e0e4812f00b60e6c1514051806e00ec019918f00a203d402a813303d212240344051a0b200dc01d80330036037c10e839f00a100de004803701660e3c27e81c917ca03b400d85ef066601bc3a781550e1a2de45a6812b036501be5a2860b276e1ddc56e8ae513d2014e236812c806f00dc00d803301be13f4a3d803a806f00ec27e947b09fa00cc00d85ef006e00cc27e81710cd6142400d80330cb22374318803b07b603b49258607071e1014204805309a635543d881f30c721af2029cd0f0c0e1e3c2558283145227640ac80bd0ef207741b692fd148900ee019801b000e002401d84fd0cd60e2416b82050cb20dea01dc03b003a014a01dc0cb007600e4029c01b0fde2c3c045403b8036001c10887ef00762c3c00480b50e7e1cdc02981d126c20d4460a405382960acc8cd85cb0be22d8c08689fa807700ec01980090fd6061c03b403b8076006c0038d2320b20dec3f78b0f0012065c48d884f058100de8c780df032a5022019c09d0036177403780370066001c2ed866b11a61294676848e8067014c01b800700de00742f485db00364cc40418033016e3c8c0d28151050602944ec814b1ab1020e01b806f003a17a42ed801b01060dec0d0814b19fd020e01b800700360a2c9ec4053829e01ba01bc06f0c06176c00d87eb018e07ac0f981f106de068c0a985090736) (ReplayFast.packedGroup 6 0xca01ec0070079021600380848217001c085411f800e083208ec00706f9036e00380da8237001c0a34117800e04e2008c0070021045600394328227001c0934111800e3422086c00725b9041e00387e08203001c1c640fd800e192207dc007089103e600382aa81ef001ca1340f5800e4e0a079c007100503c600388c081db001c60b40e5800e2db2070c0071625037e0038c2c81bb001c60f40d3800e2792068c007144d032e0038a408193001c52740c7800e27da062c00716f5030e0038ac68183001c56d40bf800e2c7a05ec007167902ee0038b2e8173001c5a040b7800e31ca05ac007172102be0038c888153001c62940a7800e2eea052c00715e9028e0038bde8143001c5a7409d800e2f0a04cc00715dd025e0038a14812b001c529408f800e2aa2046c00714d1022e0038a7e810f001c5034069800e2ada022c007146100e60038c4e802f001c0348d8918962ce400b801d011a1c5445a4017800e01a46c48bdb05e6005c6438c6f00122e7c02280390bee03448eb91d3042215cc0d34069800e01a400e8c6f0252021c0a080d0810f001c59c8017190e27c46154069800e01cc5268bdb002e321c64180691856021c0e68c6e810f00240434069800e293400b83f100d21294045408d800e005c9e282db190500e60038017190e320c9b781290f12004200bc00717b6005c0038009173e17f4179861b149a312c6c488b508ce10543888211048a18fa00bc0070c36005c63781290072320c9b78350802f001c00b800701a2001c00e84cd11f6009c5cf82f1011a0aec328408d800e02342668029149a0434625408d800e2934266802911f608440398bdb03262ce410a8ad3004e02346258d89116a4914388408d803a04bc328408b800e320c643811518dd02262378028808331340208c508107181416b407ba65a4dda003c009000d01de6848b310256097c6c4404b9532469a022cb9f17b60d346434037899a00a2019c5fd140d003e1769458800f181c03b800700e6003c15b80390037007414b400f80ee020c003801b001e4d7c1998033006e2e82019c00700ee122c003808300ee0ccc00788ef0f021cf43128349239210dc9af801d23a6472417483711426076c2768b8c801f006c8eb82110666003c47792d90ef215ac362871315c635344f4400f80362df45788a090ad6210a003c0070106025c00d8532800f01dc92584fd0096003c0038033003613f40804033843200cc0228034801f012c03b84fd0066492c303800f0392002c1cd82190cb6006c3028692801f020c00d800f06662e945be8af1141215bc421400f8096020c03d85eb0c161de438983330e9e2de443f812b071e112c007802880f717ac30a8333276e2b8c4f4812b00f6112c014407b89fa09aa025c333010604a4025801b00f62bb496c8b7d05662dba03dc04b00360224041812900f62df4578856f01ba0e3c00782bd273e4eda03dc8ef0f024b642b78ae324e22b9a025c089249601dc18f86070252012c067807b12c6250400d84410ade4dec166404b8106116c57692d915da006c5788b9316de012c1588a09013e323c6814089a496020c03b831f02520a9c00d833327fe2e9430a860b0ef202240678aed0e7d022619981bd171d020e09485370a620abc0a5860700e62f9403b801d0ba601c466c40778fd601dc989801b05b217ac0a5860b0efe1d243bc8025018615fc1528625060e240c52a4077804a04a403b8531018501de00d82d90bd60094094860b0efe1ddc321871d00ee020c044839b044e00a4a0980c28113181c03185b700360224160860509be0312044c91b00360b6401281290836030a041c02503a501de00d82d90bd6182c3c0812900ee49c40cb407780360b642f5860b0ef21c4c094801d2782246c03b800f071e4a2a03cc1d7094a4932032c66d082d01262968128807b15e4008402b887a04a2014c009005201e402480790052005c014807900ca30740158b270ade2e1c51b82b7186a04ac5e580830236000466682f10ee2409c18082112342004401e8c5e810715bc17889511ea2409c62f82350601019603c8029164e28dc01585a107e2027c0418c59087e333422d88c5071e2f2c59391610a82019462f827d1b9d020e014807901062c9a043c3f10ca1020e014807907e200ac2d08083186a194400b4083825200a403c8a37005604ac0cd83910e061c5468c40798036046c01581290bd6185429b8333276e2b92015c02900562e1c63182f1164e01e4041803902362f2c7a88c5f00e20122041c07900522c9c5c38083023601248e980710ae6317c0cf8bca810703b462f801109f6059203cc029003a316451b8c1d02be01e461a8ccd088a04a203cc01d18b22c9c60e8039023627c4094402b8036046c03c8155066600744ff8b7f15ca00ac5b1407982aa006c08d85eb0c2a01e4199814b15ca309c5c14079828a01c627e947b007500ae09486150ae210ec46282c525b100a60158613005212a418f802d135500ae30980290952128c092802902de119c30984a90c2a0c7c48c81cb129500a6038802b02ae04a403c8083005a23340b6802918b5020e0b68129005601c403c861524e205741008b2280f348540168c33186248dc0ae811a80e300ac90a8129146a2dfc0e885fd025622d462a83a5005a48dc62b82e3023500ae0b680790252)))) (q (q (ReplayFast.packedGroup 6 0x3dc07240238002186c00d873f0f32008c0048038804700240148023003600f60b780868047006c30d80290ee61d4c004803d002e15dc6bd8023013100f6179861b003604ac09240018036186c3c687190f0e1b440008043007a000c1798e290076051c00b4043817e044445a403d8692006401485a10006000427292130282186c00d81450f620dc40ed925680030004001861b003600a43c386d1205e13942d0846d097a12ec16e83cd018e0094069803b06920cf403e86330ae600f40938016807b28341b887f90b7e169a01dc2f31bd638a413d9135002d00e601480a9007a0312014c0290086474c2b9803904364d7c00e82110136006c01d80170022152409184fb038e01dc0258301022203c407981a9023d012e07e86c6808700a401c82110136006c07e86c7008500e60128029027201a423380290136030430a801b023a46fa014c0a30072186c00d878d0e32043445a4027828e00a42f08af28037009c0128009029e040402585710036023a025c0250012006c0464045809a189a013c045002e15ac013809b017202fc06392a70012045a013c045002e15ac01380bc808b009c022803901220462022c07102860eb400e84ab013613f400480250c0a036c08e8b2c80870024012811d0115009e008856f004e13942d081010ace005c03f84fd0fe202e400081710222050c66a84ab061e3992015d0152952007a013c56f0176001c2b780a50ace005c2d08101089a02fc06384fd08ce11fc388812d006e051c1424003804e000c0a7809b0c36139408390f2803f0c3c024815e8007026c00180df016e00dc01382f308da02f4064809f03261ef400381b5002e04b433f4003803e000c18f81090012001c01b8017004e026c328802b01c2031c05f83cf03260144818402b804e005c021802b00a61d5c3aa86870e0e1a7c12d80510089010e068809301d9000e0138009003e005c0a780dd0176502c05a827d00ba04cc065809f00060a8435886ad204e1b443a6825d1e96153c090818d0095000e04f801704fa084417f804305a2518c339829f1b92000c35683090e9a35dc2a7854d098a043c27c850d0096199a021c37103b600440db933b0085017600f8017004e0d24a2d86d70ea6008a029c017004e008e0218010803f014c012805d011a13f401b831f0212002404d802309a619440a480e1017e007c0638001010a01440b881c4810b00040779013030a02b202ec053010a009c0048037063e042402e8001002213f401184d30292007c0b88b7701f60c3c0f080d0810b009c00480fb0109017604d865080a7009c06e80bb0196027c053805d00a61bfa053c0bb01ba032c04f809b0562050400883af012f116c083830f1bc501760158267235a0e3c1e683cf002e44d405991bb236d009e0b180a7014a026c0518009063e04240138047000e1944015846d013a014424187170e0a099c04b4027804e053c053809b014648643838163014a025c46483cf00ba005a0b1c027013600dc05180a5008e029c100873d2589009e30b80170562025c013809b0146029c30c8037008e10fc0b1414f813604020a6c1df0056023a0a5d3c3005104963b890270602084409241378932000a078c0f1015100fe01f808680af331473880571cc5048e04d800f026e506a08dc11502c9022e180802505e2022a08cc0110bf2040e1878cca81cb0044072801681f700dc2368011000e040c1f8809b01f5040e0c9809f025a19fc0da40fb806a19440158049023500f601e814c80bb1dcc8d087050422232469d805c81e7025c095809c81cb03e40e040ad8296179a03fc0bb026a02f2027c1df0af2030200fc03503e245f41638673015a4cc4690801f0d22013a03cc0fd24a900fe04c809f01c9009e01380a4806704642f34027813e029a003c14f000e005646b8034800f05a403c812301f6001c00a8037000211a409580f3012e009c269811f006613443d886390f2201fc0c0813f05360fd424f85e704661c7a00ac00701e204ac04b861500f204440b6861f0db600fc00b8015020500fe03c811102da185430f86db0012047c1a68cb90bee09ec01f94ba81e304ac04a400780f205a4088816d01e202a430a804502ea0ba4168809d030606b400384351fb9060e03c811102da185430f86db0eba040e004811e800f0444960827b11ba001a078c16902ea01e4078810282eb05a403c804501e203ec31c8349013a05d401b802708da064c1a9811e82eb01e404e811102da02a400e810d0012047c0b7c03d1af505b62b7801d021905a603c806311ae009408ec11d01a501e609187e302d201cc43a948f00f20c6a0b4c4d3024600240b484a505d649320b5c16b00be056467b416b99e2016c78641698fc601ca0b3c00900350596047808d118a034a0b0c08909210556024815503bd04a61e4812882bf0f1c094415d879604a20adc3b3025105661dc812882ab14d40944153877e04a20a8c3c30251052e25b8478829312dc0d14029899200a20a3c3e10051051626b80288283135401440cfa496033a09ec39903c504e604d91d68237046c094413785d2087209ac441025104ce2ba8010824f0704008412581660e3c99240a1815203141a6809c8137002401687eb013601ca03bc2f305e20282025c3f1079a0f3c01488630095001e00380768243001c6cd4033800e) (ReplayFast.packedGroup 6 0x44004800b002608f4006800703a2087c30785e9001e005400184850e221c7400d8181027e007432f8211002d007600480130bae0bc431e84a080370004008823d000e002c00981d1001e005400184850e221c74004860f0bd2003410f81570972006c1d6827502d6084476e80eb0cbe04142eb82f10c7a22c4250400380160e3c0a9806f000620b4664400f802208f40038009003a003c00d827504220094002c38f000900960068011002608f410f800b03a2001c0118009090a197c38b82f10dea2e2c00f8b8e801f003c02b8e71198a45140a88e5e803b0074011c02d00010076036801300461c5c00e86f518ce0014187838f0251008e00880130016074411e80071169007600680130e2e1c5437a801900920c3c0ae401998d62ca430a82da802b000430981770012002c00980150c1e176c002838f003204d40e884850e361b24285821128160c0200cc0010c2605f40bb8011086e47240028001002a183c2f485db0012002c006838f228a00645928b791bfe0c3428592b71c89006645a84670e22332c1878b97004e31fa00ac001002208f40038135086e0024005800d0c1e176c2f4801d06e2170c1a490ab083e005431380e9226e1e643cd827b20861c4c3908019202a056c7a4401d802208f4003813505fe002400582e91fbe0e1c00e812b16f20da4033401d8002004411e8007026a183c2f482ff00162914517830f199645040a98f348023018c000802500160034011801115622ae4182802e802300040118025001a007445a92e5005a00444f389df0fe2077a00ec71108ce00742fe8303001a009c01482b8805f00b40ef402988ce1c4438e830f0939009e38e8fbd0089008e000801d0bfa009400588d7001a2b0c00381d115920c3c233847f0e223ef438e84a1005a0c2496d81de803b0094005800914e629e44e88311061e330c9724015801a002c628812b14a1001e003800d00160744095821e8023001c00581df026a21aa007c0090002005407f861309ea0074008846101ae2af40bf800e8043002c8f381d0802300040058613095a05fc008401d800200b40008613002a00940068259001613d407f81db086e118422d8429064a29948f381d11ac6277200ac001005a000400a800d00122f8c03083708037002c0108031027500662af8dae802f09d40f793b480270054000400b801600141cd88a2801700043098005094e1f8c0058fd30012018c2e98b42802300041fe85d28017000430984a700c6002418f80050736002c00080050c263fa425387e317b2003e1b786f08017000430984a7000a451424687e3001a4724005400da46e0002005c243001600340408615061e26f44d88313132500367318de3035e3c22005c915123a24840df8924800b4d1c00040038006016c0a981591a6d000e0018d3f02b6351a001c06f00be3e52000c0050032003c00082e90136002c6b7400180e6000400682b700050036007801100020e6c68f812f276a086c32d83d30012020c0064011800a03e407a82690225002e002800f000200d4009800b0021004e01a84a501360ba431c81d902610016039800f0002033c002400b801e00040058034800b000400b83ad00360074002801180121942002c0090036041c0018011000a012405780b7020220d2002c01b020e116c00b83ad001e004400282d105ce0404055830f012e004c64b88e8802702f406f809f0191001600186050036041c22d8017075a004400980d701aa13f415880051f6e0c3c04b8f53007e0c341838ebf1f0e14fca2380328027006c0018cfb0046004c0078017075a00740f681e702fe0364066841704ed008e0078001002e0eb400d800319f6007401181ed03ce0364013816107a605e4066402780061a9c32240238006004e0098370803b004401a84b308b6041c1878f9e8037003c0018166802f0004281801705f204f200bc3df00060024041400f802e006c00e8023004e003c02a8cad231e1d0ca3d8000804f006c00e8001004e01642c240278036005c00e8023804a0234060808f018604542b88834801f009c00b801b000203f4011838f003a19f408d83a10a164684280800f145a3672013c01b0002005c01183a10cfa007428390e300ea009ca1088dd0b12004c01740278036000400b867d003a003ca0d80010cfa51dc00e80e30112052c1b784c50215008e93d80008037005c00d91a10b2a03e40b9801102aa0c3c7d4401b802e41641d68019004a00440aa804f01b605347d482f71f41006600082b700e5005e000800328f60e6c2f085db00f61442000c001002e011c014809d01e6006c09a8846802f005c0038001003600dc04e861924a9005e000809d0036001c03c40018052006c00080230032002400b803d0129005e00d861b0002008c0048019002e495405040178036186c1798001004600643c386d1005216846bc90af031a00ec01c945b004e005a01dc61b00361e1c3688deb05e6187c364800100460c04108803928b60a4c00b82b1026e02ca01cc01b24aa02fa011c00702410066011801b0c361e1c3688039008611b426984d100d60b7400c83cd018e0d2401d4043803600040e89251019500e600d861b000200dc92a81d08047006c30d8073000207c40e8812124a900660048a6300310006039801b0c3600a417985a10002008c05480f1024a)) (q (ReplayFast.packedGroup 3 0xc0ed80230012004c11e800d001e087c5c782f10161003e274822f0e6d0016024830f1ccd000e002801d0016003c0118011001a2c746288c430006039c6248025002a002427e935f00ca09dc1708cc0804b002c0068c51188600245bc85fb207e007e1a68bc0803b000c09a800f0016003401180170cc6311c024830f003e1bcc39f804100372ddc64d4017826a002c18288350ade2c62007c0010006008c30785e9002e003c0818a44801f04d4006901500561c64524800f13e5005e0008003002e183c2f48023001221fc32f871305e21cdc00d813509cd006e0818b96802f000410894b4801f185410040038002) (q (ReplayFast.packedGroup 2 0x4c00593c88007004c005800503a20034011800303b600240038b7918a2007c45040078026002c00281d10006076c011800d002e04d43318c4700420124187801b27f10016000860f0bb6000c0ed800f0002119c00a80110c26000c0bd8013047a0034003847f0e2a00648a08004802b0004008860f0bb6) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32384 : (runProg 6 (evenMask 217) (s32384,get4 s32384 0) p32384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h43 h44 h46 h64 h94 h96 h100 h107 h111 h114 h115 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u50 := (R u114 Z2560 114)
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
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s32384 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4115 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z843 65),(R Z4959 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1949 u46 46),(R (R Z5699 u100 100) u115 115),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z3048 121),Z7047,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z188,(R Z4476 u100 100),Z188,Z188⟩,⟨Z1044,Z5101,Z1044,Z1044⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5868 u115 115),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3452,Z7176,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z370 71),Z4723,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R Z5255 u86 86) u100 100),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6800,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3672,Z7439,Z3672,Z3672⟩⟩,⟨⟨(R Z593 u92 92),(R Z4839 u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1695 65),(R Z5483 u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2842,Z6911,Z2842,Z2842⟩,⟨Z3863,(R Z7732 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4182,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R (R Z4999 u78 78) u100 100),Z926,Z926⟩,⟨(R u7 Z1996 7),(R Z5743 u115 115),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3211,Z7068,Z3211,Z3211⟩⟩,⟨⟨Z268,(R Z4535 u115 115),Z268,Z268⟩,⟨(R Z1101 u30 30),Z5141,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R u43 Z2213 43) u44 44),(R (R Z6695 u44 44) u116 116),(R (R u43 Z2213 43) u44 44),(R (R u43 Z2213 43) u44 44)⟩,⟨Z3517,Z7221,Z3517,Z3517⟩⟩,⟨⟨Z436,(R Z4748 u78 78),Z436,Z436⟩,⟨Z1387,(R Z5276 u86 86),Z1387,Z1387⟩,⟨Z2632,(R Z6825 u44 44),Z2632,Z2632⟩,⟨Z3719,(R Z7499 u116 116),Z3719,Z3719⟩⟩,⟨⟨(R Z647 u78 78),Z4865,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u114 Z1758 114),Z5505,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2878,Z6934,Z2878,Z2878⟩,⟨Z3886,(R Z7825 u116 116),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4251 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z972 28),(R Z5040 u78 78),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2047,Z5773,Z2047,Z2047⟩,⟨Z3328,(R Z7091 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z320 71),Z4584,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),Z5170,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2320 u46 46),Z6741,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3551,(R Z7274 u44 44),Z3551,Z3551⟩⟩,⟨⟨(R u43 Z500 43),(R Z4769 u86 86),(R u43 Z500 43),(R u43 Z500 43)⟩,⟨(R Z1470 u30 30),(R Z5312 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2719,Z6863,Z2719,Z2719⟩,⟨Z3764,Z7582,Z3764,Z3764⟩⟩,⟨⟨(R u7 Z716 7),(R Z4897 u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1831,(R Z5548 u93 93),Z1831,Z1831⟩,⟨(R (R Z2928 u118 118) u128 128),Z6965,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4359,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z988 28),(R Z5066 u86 86),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z2081 u100 100),Z5834,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3386,Z7152,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z337 7),Z4668,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 Z1213 96),(R Z5211 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u111 (R Z2452 u107 107) 111),Z6764,(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,⟨Z3610,(R Z7316 u44 44),Z3610,Z3610⟩⟩,⟨⟨(R u28 Z552 28),Z4806,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u96 Z1589 96),(R Z5453 u100 100),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6892,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3826,(R Z7632 u116 116),Z3826,Z3826⟩⟩,⟨⟨(R Z782 u32 32),(R Z4917 u78 78),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1905,(R Z5586 u93 93),Z1905,Z1905⟩,⟨(R u121 Z2961 121),Z7016,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4130,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z4965 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1957,(R Z5703 u100 100),Z1957,Z1957⟩,⟨(R u28 Z3080 28),Z7054,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R Z192 u100 100),(R (R Z4495 u100 100) u115 115),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1072 u86 86),(R Z5113 u93 93),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2166,Z5872,Z2166,Z2166⟩,⟨Z3469,Z7197,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z392 1),Z4732,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1347 28),(R Z5260 u86 86),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122),Z6807,(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122),(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122)⟩,⟨Z3689,Z7469,Z3689,Z3689⟩⟩,⟨⟨(R Z597 u92 92),(R Z4846 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1703 65),Z5487,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2854,Z6919,Z2854,Z2854⟩,⟨Z3874,(R Z7780 u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4196 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z942,(R Z5013 u78 78),Z942,Z942⟩,⟨(R u71 Z2013 71),Z5747,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3237 u47 47),Z7073,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z295 u78 78),Z4547,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1135 7),Z5146,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2287,Z6717,Z2287,Z2287⟩,⟨Z3524,Z7227,Z3524,Z3524⟩⟩,⟨⟨(R u26 Z456 26),Z4753,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1391 u92 92),(R (R Z5293 u86 86) u115 115),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2638,Z6833,Z2638,Z2638⟩,⟨Z3735,(R Z7510 u116 116),Z3735,Z3735⟩⟩,⟨⟨Z653,(R Z4878 u115 115),Z653,Z653⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5521 u93 93) u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2888,Z6939,Z2888,Z2888⟩,⟨(R Z3976 u78 78),(R Z7832 u116 116),(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4322 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z976,(R (R Z5050 u78 78) u115 115),Z976,Z976⟩,⟨Z2054,Z5783,Z2054,Z2054⟩,⟨Z3353,Z7106,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z325 71),(R Z4632 u115 115),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z5177,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6746 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3570,(R Z7285 u116 116),Z3570,Z3570⟩⟩,⟨⟨Z525,(R Z4774 u86 86),Z525,Z525⟩,⟨Z1553,(R (R Z5426 u93 93) u115 115),Z1553,Z1553⟩,⟨Z2738,Z6869,Z2738,Z2738⟩,⟨Z3789,Z7598,Z3789,Z3789⟩⟩,⟨⟨(R u71 Z736 71),Z4901,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1840 u44 44),(R Z5562 u93 93),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u57 Z2940 57),Z6973,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4020⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4383 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,(R Z5071 u86 86),Z999,Z999⟩,⟨(R u57 Z2089 57),(R Z5845 u115 115),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3413,Z7157,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z342 7),(R Z4699 u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1226 96),(R (R Z5217 u86 86) u115 115),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),Z6772,(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3635,(R Z7339 u44 44),Z3635,Z3635⟩⟩,⟨⟨(R u28 Z560 28),Z4811,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5460,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u62 Z2780 62),Z6896,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3831,Z7653,Z3831,Z3831⟩⟩,⟨⟨Z791,(R (R Z4922 u78 78) u86 86),Z791,Z791⟩,⟨Z1920,(R Z5662 u100 100),Z1920,Z1920⟩,⟨Z3018,Z7021,Z3018,Z3018⟩,(R Z4063 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4162,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R (R Z4975 u78 78) u93 93),Z864,Z864⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5707 u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7059,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4503 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R Z5130 u100 100),Z1079,Z1079⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6095 u116 116),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3473,Z7203,Z3473,Z3473⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4737 u78 78) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,(R Z5265 u86 86),Z1358,Z1358⟩,⟨(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122),Z6813,(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122),(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122)⟩,⟨Z3707,(R Z7479 u44 44),Z3707,Z3707⟩⟩,⟨⟨Z605,Z4852,Z605,Z605⟩,⟨Z1723,Z5492,Z1723,Z1723⟩,⟨Z2865,Z6924,Z2865,Z2865⟩,⟨Z3878,Z7798,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4235 u86 86) u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z948,(R Z5019 u78 78),Z948,Z948⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5763 u115 115),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u111 Z3257 111),Z7077,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u7 Z305 7),Z4560,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R Z5152 u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2292 u100 100) u107 107),Z6724,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3530,Z7259,Z3530,Z3530⟩⟩,⟨⟨Z481,Z4758,Z481,Z481⟩,⟨(R u28 (R u26 Z1397 26) 28),(R (R Z5303 u86 86) u115 115),(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨Z2674,Z6849,Z2674,Z2674⟩,⟨Z3741,(R Z7520 u116 116),Z3741,Z3741⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4884 u115 115),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1817 u107 107) u115 115),(R (R Z5528 u93 93) u100 100),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R Z2900 u64 64),(R Z6944 u116 116),(R Z2900 u64 64),(R Z2900 u64 64)⟩,⟨(R Z3984 u86 86),(R (R Z7851 u44 44) u116 116),(R Z3984 u86 86),(R Z3984 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4339,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z980,(R Z5055 u78 78),Z980,Z980⟩,⟨Z2064,Z5787,Z2064,Z2064⟩,⟨Z3372,Z7113,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z329 71),Z4644,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,Z5187,Z1182,Z1182⟩,⟨(R u111 Z2435 111),Z6752,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3589,Z7296,Z3589,Z3589⟩⟩,⟨⟨(R Z543 u107 107),(R Z4780 u86 86),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1576 u32 32),(R Z5443 u100 100),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2744,(R Z6883 u116 116),Z2744,Z2744⟩,⟨Z3805,Z7607,Z3805,Z3805⟩⟩,⟨⟨(R u71 Z745 71),(R Z4906 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1893,(R Z5568 u93 93),Z1893,Z1893⟩,⟨(R u57 Z2944 57),(R Z6978 u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4036⟩⟩,⟨⟨⟨Z161,(R (R Z4403 u93 93) u115 115),Z161,Z161⟩,⟨(R (R Z1018 u92 92) u116 116),Z5091,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u121 Z2117 121),Z5849,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3427,(R Z7165 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z362 71),(R Z4704 u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5221 u86 86),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u111 Z2487 111),Z6786,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3651,(R Z7375 u116 116),Z3651,Z3651⟩⟩,⟨⟨Z576,(R Z4818 u93 93),Z576,Z576⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z5465,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u62 Z2792 62),Z6901,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3839,(R Z7669 u44 44),Z3839,Z3839⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4930 u78 78) u86 86),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1924,(R Z5669 u100 100),Z1924,Z1924⟩,⟨(R u57 Z3022 57),(R (R Z7032 u44 44) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4076 u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4176,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u114 Z894 114),(R (R Z4991 u78 78) u100 100),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u7 Z1984 7),Z5728,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7063,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4507 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R Z5135 u100 100),Z1088,Z1088⟩,⟨(R u43 Z2204 43),(R Z6639 u44 44),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3501,Z7210,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z427 65),(R Z4743 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,(R (R Z5272 u86 86) u115 115),Z1381,Z1381⟩,⟨Z2619,Z6818,Z2619,Z2619⟩,⟨Z3713,Z7490,Z3713,Z3713⟩⟩,⟨⟨Z621,Z4857,Z621,Z621⟩,⟨(R u114 Z1746 114),(R Z5501 u115 115),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R Z2874 u115 115),(R Z6928 u44 44),(R Z2874 u115 115),(R Z2874 u115 115)⟩,⟨Z3882,(R Z7810 u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z35,(R Z4244 u86 86),Z35,Z35⟩,⟨(R Z968 u115 115),(R Z5035 u78 78),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z2035,(R Z5769 u115 115),Z2035,Z2035⟩,⟨Z3319,Z7084,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z316 7),Z4575,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),Z5156,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2313,Z6732,Z2313,Z2313⟩,⟨Z3546,Z7266,Z3546,Z3546⟩⟩,⟨⟨(R Z490 u90 90),Z4764,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u28 (R u26 Z1410 26) 28),(R Z5308 u86 86),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨Z2684,Z6857,Z2684,Z2684⟩,⟨Z3760,(R Z7566 u116 116),Z3760,Z3760⟩⟩,⟨⟨Z705,Z4888,Z705,Z705⟩,⟨Z1824,(R Z5538 u93 93),Z1824,Z1824⟩,⟨Z2914,(R Z6955 u44 44),Z2914,Z2914⟩,(R Z3995 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4355,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z984 28),(R (R Z5061 u86 86) u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2076,Z5821,Z2076,Z2076⟩,⟨Z3378,Z7123,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z333 71),(R Z4656 u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1201,Z5191,Z1201,Z1201⟩,⟨(R u111 (R Z2448 u107 107) 111),Z6759,(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,⟨Z3595,Z7301,Z3595,Z3595⟩⟩,⟨⟨Z547,(R Z4799 u93 93),Z547,Z547⟩,⟨(R u96 Z1584 96),(R (R Z5449 u100 100) u115 115),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2761,Z6887,Z2761,Z2761⟩,⟨Z3818,(R Z7623 u44 44),Z3818,Z3818⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z4911 u78 78),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1899,(R Z5581 u93 93),Z1899,Z1899⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6990 u116 116),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,Z4042⟩⟩,⟨⟨⟨Z165,(R Z4415 u93 93),Z165,Z165⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5097 u115 115),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R Z2131 u107 107),(R Z5863 u115 115),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3445,(R Z7172 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z366 71),Z4715,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),(R (R Z5248 u86 86) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2507,Z6793,Z2507,Z2507⟩,⟨Z3663,Z7382,Z3663,Z3663⟩⟩,⟨⟨Z583,(R Z4823 u93 93),Z583,Z583⟩,⟨(R u1 Z1672 1),Z5470,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2830,Z6906,Z2830,Z2830⟩,⟨Z3859,(R (R Z7683 u44 44) u116 116),Z3859,Z3859⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4954 u78 78) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,(R Z5690 u100 100),Z1937,Z1937⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7040,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩,(R Z4096 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4116 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R (R Z4961 u78 78) u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1950 u46 46),(R (R Z5700 u100 100) u115 115),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z3057 121),Z7048,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4484 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1046,(R Z5108 u93 93),Z1046,Z1046⟩,⟨(R (R Z2161 u46 46) u58 58),Z5869,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3454,Z7177,Z3454,Z3454⟩⟩,⟨⟨Z386,Z4724,Z386,Z386⟩,⟨Z1341,(R (R Z5256 u86 86) u100 100),Z1341,Z1341⟩,⟨(R u121 Z2550 121),(R Z6802 u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3674,Z7443,Z3674,Z3674⟩⟩,⟨⟨Z594,(R Z4842 u100 100),Z594,Z594⟩,⟨(R u65 Z1698 65),Z5484,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2843,Z6912,Z2843,Z2843⟩,⟨Z3866,Z7771,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4184,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z938,(R (R Z5000 u78 78) u100 100),Z938,Z938⟩,⟨(R u71 Z2007 71),(R Z5744 u115 115),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7069,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z269,Z4540,Z269,Z269⟩,⟨(R Z1102 u30 30),(R Z5143 u115 115),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2280,Z6713,Z2280,Z2280⟩,⟨Z3519,(R Z7223 u44 44),Z3519,Z3519⟩⟩,⟨⟨Z440,(R Z4749 u78 78),Z440,Z440⟩,⟨(R Z1388 u92 92),(R (R Z5287 u86 86) u115 115),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2634,(R Z6827 u116 116),Z2634,Z2634⟩,⟨Z3721,Z7506,Z3721,Z3721⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4866,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1760 u100 100),Z5506,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2881,Z6935,Z2881,Z2881⟩,⟨Z3966,Z7826,Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4252 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,(R Z5041 u78 78),Z973,Z973⟩,⟨Z2048,(R Z5780 u115 115),Z2048,Z2048⟩,⟨Z3335,Z7094,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z321 71),Z4587,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R Z5173 u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u111 Z2332 111),Z6742,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3563,(R Z7276 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u43 Z503 43),(R (R Z4770 u86 86) u93 93),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R Z1471 u30 30),(R (R Z5419 u93 93) u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2722,Z6864,Z2722,Z2722⟩,⟨Z3784,(R Z7584 u44 44),Z3784,Z3784⟩⟩,⟨⟨(R u7 Z719 7),Z4898,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1834,(R Z5549 u93 93),Z1834,Z1834⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z6967 u44 44),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4362,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z989,(R (R Z5068 u86 86) u115 115),Z989,Z989⟩,⟨(R Z2082 u100 100),Z5835,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3388,Z7153,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z339 7),Z4670,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1215,(R Z5212 u86 86),Z1215,Z1215⟩,⟨(R u111 (R Z2453 u107 107) 111),Z6765,(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,⟨Z3611,Z7325,Z3611,Z3611⟩⟩,⟨⟨(R u28 Z554 28),(R Z4808 u115 115),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1597,Z5456,Z1597,Z1597⟩,⟨(R (R Z2770 u118 118) u125 125),Z6893,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3827,(R Z7639 u44 44),Z3827,Z3827⟩⟩,⟨⟨(R Z783 u32 32),(R Z4918 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1911,(R (R Z5658 u100 100) u115 115),Z1911,Z1911⟩,⟨(R u121 Z2962 121),Z7017,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4131,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z853 65),(R (R Z4969 u78 78) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1963,(R Z5704 u100 100),Z1963,Z1963⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7055,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z194,(R (R Z4496 u100 100) u115 115),Z194,Z194⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5114 u93 93),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2171,(R Z6015 u44 44),Z2171,Z2171⟩,⟨Z3470,(R Z7198 u44 44),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z398 1),(R Z4733 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1348 28),(R Z5261 u86 86),(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122),Z6809,(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122),(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122)⟩,⟨Z3691,(R Z7470 u44 44),Z3691,Z3691⟩⟩,⟨⟨(R Z598 u92 92),(R Z4847 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u65 Z1704 65),(R Z5489 u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2855,Z6920,Z2855,Z2855⟩,⟨Z3875,(R Z7789 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4199 u86 86) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,(R Z5014 u78 78),Z943,Z943⟩,⟨(R u71 Z2016 71),Z5748,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u111 Z3254 111),Z7074,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4548,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u7 Z1137 7),Z5147,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6719,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3525,Z7229,Z3525,Z3525⟩⟩,⟨⟨(R u26 Z459 26),(R Z4754 u93 93),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1392 u92 92),(R Z5294 u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2671,(R Z6835 u44 44),Z2671,Z2671⟩,⟨Z3737,Z7511,Z3737,Z3737⟩⟩,⟨⟨Z654,Z4880,Z654,Z654⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z5524 u93 93) u100 100),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2890,Z6940,Z2890,Z2890⟩,⟨Z3978,(R Z7833 u44 44),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4324 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z977,(R Z5051 u78 78),Z977,Z977⟩,⟨Z2055,Z5784,Z2055,Z2055⟩,⟨Z3355,Z7107,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z326 71),Z4636,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R Z5184 u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u111 Z2429 111),Z6748,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3583,Z7293,Z3583,Z3583⟩⟩,⟨⟨Z531,(R Z4776 u86 86),Z531,Z531⟩,⟨Z1565,(R Z5427 u93 93),Z1565,Z1565⟩,⟨Z2740,(R Z6874 u44 44),Z2740,Z2740⟩,⟨Z3799,Z7599,Z3799,Z3799⟩⟩,⟨⟨(R u71 Z739 71),Z4902,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1843 u44 44),(R Z5564 u93 93),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u57 Z2941 57),Z6975,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4023⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4384 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1002,(R Z5072 u86 86),Z1002,Z1002⟩,⟨(R u57 Z2093 57),(R Z5846 u115 115),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3415,Z7158,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z343 7),(R Z4700 u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1227,(R Z5218 u86 86),Z1227,Z1227⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6774,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3642,(R Z7349 u44 44),Z3642,Z3642⟩⟩,⟨⟨(R u28 Z563 28),Z4812,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5461,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u62 Z2781 62),(R Z6897 u44 44),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3833,Z7659,Z3833,Z3833⟩⟩,⟨⟨(R u96 Z794 96),(R (R (R Z4925 u78 78) u86 86) u100 100),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1921,(R Z5665 u100 100),Z1921,Z1921⟩,⟨(R u57 Z3019 57),(R Z7025 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4064 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4164,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z869 26),(R (R Z4976 u78 78) u93 93),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5713,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z7060,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4504 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R Z5131 u100 100),Z1082,Z1082⟩,⟨(R Z2186 u122 122),(R Z6155 u44 44),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3475,Z7204,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4739 u78 78) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1359,(R Z5266 u86 86),Z1359,Z1359⟩,⟨Z2614,(R Z6814 u44 44),Z2614,Z2614⟩,⟨Z3708,(R Z7481 u116 116),Z3708,Z3708⟩⟩,⟨⟨Z609,(R Z4854 u115 115),Z609,Z609⟩,⟨(R Z1735 u50 50),Z5493,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2866,Z6925,Z2866,Z2866⟩,⟨Z3879,(R Z7799 u44 44),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4236 u86 86) u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z964,(R Z5020 u78 78),Z964,Z964⟩,⟨(R u71 Z2022 71),Z5765,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7078 u44 44),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z4564,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),Z5153,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2293 u100 100) u107 107),Z6725,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3531,(R Z7263 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4760,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u28 (R u26 Z1398 26) 28),(R (R Z5304 u86 86) u115 115),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨Z2675,Z6851,Z2675,Z2675⟩,⟨Z3756,Z7541,Z3756,Z3756⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4885,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1819,(R (R Z5529 u93 93) u100 100),Z1819,Z1819⟩,⟨(R Z2902 u64 64),Z6947,(R Z2902 u64 64),(R Z2902 u64 64)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4340,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z981 28),(R Z5056 u78 78),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2070,Z5788,Z2070,Z2070⟩,⟨Z3373,(R Z7114 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z330 71),Z4648,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1194,Z5188,Z1194,Z1194⟩,⟨(R u111 Z2437 111),Z6753,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3591,Z7298,Z3591,Z3591⟩⟩,⟨⟨(R Z544 u107 107),(R Z4781 u86 86),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1577 u32 32),(R Z5444 u100 100),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2745,Z6884,Z2745,Z2745⟩,⟨Z3806,Z7613,Z3806,Z3806⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z4907 u78 78) u93 93),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1894,(R Z5570 u93 93),Z1894,Z1894⟩,⟨(R u57 Z2945 57),(R Z6980 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4038⟩⟩,⟨⟨⟨Z162,(R Z4407 u93 93),Z162,Z162⟩,⟨(R Z1019 u116 116),Z5092,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u121 Z2119 121),Z5850,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3428,Z7166,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z363 71),(R Z4707 u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5231 u86 86) u93 93),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u111 Z2489 111),Z6788,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3653,Z7378,Z3653,Z3653⟩⟩,⟨⟨Z577,(R Z4819 u93 93),Z577,Z577⟩,⟨Z1659,Z5466,Z1659,Z1659⟩,⟨Z2825,Z6903,Z2825,Z2825⟩,⟨Z3840,Z7672,Z3840,Z3840⟩⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4932 u78 78) u86 86) u115 115),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1925,(R Z5670 u100 100),Z1925,Z1925⟩,⟨(R u57 Z3029 57),(R Z7036 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4082 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4177,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u114 Z906 114),(R (R Z4992 u78 78) u100 100),(R u114 Z906 114),(R u114 Z906 114)⟩,⟨(R u7 Z1987 7),Z5729,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7064 u44 44),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4508 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1092,(R Z5136 u100 100),Z1092,Z1092⟩,⟨(R u43 Z2209 43),(R Z6647 u116 116),(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨Z3503,(R Z7213 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z428 65),(R Z4744 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R Z5273 u86 86),Z1384,Z1384⟩,⟨Z2620,Z6820,Z2620,Z2620⟩,⟨Z3715,Z7492,Z3715,Z3715⟩⟩,⟨⟨Z625,Z4858,Z625,Z625⟩,⟨(R u114 Z1755 114),(R Z5502 u115 115),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2875,Z6931,Z2875,Z2875⟩,⟨Z3883,(R (R Z7813 u44 44) u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4245 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z969 u115 115),(R (R Z5037 u78 78) u115 115),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2041,Z5770,Z2041,Z2041⟩,⟨Z3322,Z7087,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z317 7),Z4576,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z5165,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6733,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3547,Z7267,Z3547,Z3547⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4765,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5309 u86 86),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2685,Z6858,Z2685,Z2685⟩,⟨Z3761,Z7567,Z3761,Z3761⟩⟩,⟨⟨(R u7 Z707 7),(R Z4894 u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1825,(R Z5540 u93 93),Z1825,Z1825⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z6957 u116 116),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,(R Z3996 u93 93)⟩⟩,⟨⟨⟨Z87,Z4356,Z87,Z87⟩,⟨(R u28 Z985 28),(R Z5062 u86 86),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z2077 u100 100),(R Z5829 u115 115),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3382,(R Z7124 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z334,Z4659,Z334,Z334⟩,⟨(R Z1203 u32 32),Z5192,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u111 (R Z2449 u107 107) 111),(R Z6760 u44 44),(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3596,Z7302,Z3596,Z3596⟩⟩,⟨⟨Z548,(R Z4801 u100 100),Z548,Z548⟩,⟨(R u96 Z1585 96),(R Z5450 u100 100),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2764,Z6888,Z2764,Z2764⟩,⟨Z3823,(R Z7625 u116 116),Z3823,Z3823⟩⟩,⟨⟨Z758,(R Z4913 u78 78),Z758,Z758⟩,⟨Z1900,(R Z5582 u93 93),Z1900,Z1900⟩,⟨(R u121 Z2955 121),Z7009,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4043⟩⟩,⟨⟨⟨Z166,(R Z4416 u93 93),Z166,Z166⟩,⟨Z1023,Z5098,Z1023,Z1023⟩,⟨Z2136,(R Z5864 u115 115),Z2136,Z2136⟩,⟨Z3446,Z7173,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z367 71),Z4716,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5251 u86 86) u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u57 Z2518 57),Z6794,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3665,Z7387,Z3665,Z3665⟩⟩,⟨⟨Z585,(R Z4824 u93 93),Z585,Z585⟩,⟨(R u65 Z1689 65),Z5471,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2833,Z6908,Z2833,Z2833⟩,⟨Z3860,Z7707,Z3860,Z3860⟩⟩,⟨⟨(R u1 Z817 1),(R Z4955 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1945 u46 46),(R Z5691 u100 100),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z3033 57),Z7041,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4103 u78 78) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4120 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z4963 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1951,(R (R Z5701 u100 100) u115 115),Z1951,Z1951⟩,⟨(R (R Z3069 u107 107) u115 115),(R Z7049 u44 44),(R (R Z3069 u107 107) u115 115),(R (R Z3069 u107 107) u115 115)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4488 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1049,(R (R Z5110 u93 93) u115 115),Z1049,Z1049⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5870,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3456,Z7179,Z3456,Z3456⟩⟩,⟨⟨Z387,Z4727,Z387,Z387⟩,⟨(R u28 Z1342 28),(R (R Z5257 u86 86) u100 100),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u121 Z2551 121),(R Z6804 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3675,Z7463,Z3675,Z3675⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4844 u100 100) u115 115),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1700 65),Z5485,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2848,Z6916,Z2848,Z2848⟩,⟨Z3868,(R Z7774 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4188,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,(R (R Z5001 u78 78) u100 100),Z940,Z940⟩,⟨(R u71 Z2010 71),(R Z5745 u115 115),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3233 u64 64),Z7070,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z270,Z4544,Z270,Z270⟩,⟨Z1129,Z5144,Z1129,Z1129⟩,⟨Z2281,Z6715,Z2281,Z2281⟩,⟨Z3521,(R Z7225 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u26 Z452 26),(R Z4750 u78 78),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R Z1389 u92 92),(R Z5288 u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2635,Z6828,Z2635,Z2635⟩,⟨Z3722,Z7507,Z3722,Z3722⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4867,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u43 Z1773 43),Z5507,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2884,Z6937,Z2884,Z2884⟩,⟨(R Z3974 u78 78),(R (R Z7828 u44 44) u116 116),(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4315 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,(R (R Z5048 u78 78) u115 115),Z974,Z974⟩,⟨Z2052,(R Z5781 u115 115),Z2052,Z2052⟩,⟨Z3337,Z7100,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z322 71),Z4588,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z5175,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u111 Z2334 111),Z6743,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3564,Z7278,Z3564,Z3564⟩⟩,⟨⟨Z514,(R (R Z4772 u86 86) u100 100),Z514,Z514⟩,⟨(R Z1472 u30 30),(R Z5423 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2729,(R Z6865 u44 44),Z2729,Z2729⟩,⟨Z3786,(R Z7586 u116 116),Z3786,Z3786⟩⟩,⟨⟨(R u7 Z722 7),Z4899,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1837,(R Z5550 u93 93),Z1837,Z1837⟩,⟨(R u57 Z2938 57),(R Z6969 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4011⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4375 u93 93) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z990 28),(R Z5069 u86 86),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2083,Z5837,Z2083,Z2083⟩,⟨Z3390,(R Z7154 u44 44),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z340 7),Z4671,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1217 96),(R Z5214 u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2454,Z6767,Z2454,Z2454⟩,⟨Z3613,Z7326,Z3613,Z3613⟩⟩,⟨⟨Z557,Z4809,Z557,Z557⟩,⟨Z1598,Z5457,Z1598,Z1598⟩,⟨(R Z2771 u125 125),Z6894,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3829,(R Z7641 u116 116),Z3829,Z3829⟩⟩,⟨⟨(R Z784 u32 32),(R Z4919 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1914,(R Z5660 u100 100),Z1914,Z1914⟩,⟨(R u121 Z2963 121),(R Z7018 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4055 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4136 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R (R Z4971 u78 78) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5705 u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7056,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4500 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5127 u100 100),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2177,Z6031,Z2177,Z2177⟩,⟨Z3471,(R Z7200 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4734 u78 78) u86 86),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u28 Z1349 28),(R (R Z5263 u86 86) u115 115),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R (R u114 Z2610 114) u116 116) u122 122),Z6811,(R (R (R u114 Z2610 114) u116 116) u122 122),(R (R (R u114 Z2610 114) u116 116) u122 122)⟩,⟨Z3694,(R Z7472 u116 116),Z3694,Z3694⟩⟩,⟨⟨Z599,(R Z4848 u100 100),Z599,Z599⟩,⟨Z1706,Z5490,Z1706,Z1706⟩,⟨Z2859,Z6921,Z2859,Z2859⟩,⟨Z3876,(R (R Z7792 u44 44) u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4216 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z944,(R (R Z5016 u78 78) u115 115),Z944,Z944⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5750,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z3255,Z7075,Z3255,Z3255⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4551,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u7 Z1139 7),Z5149,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2290 u100 100) u107 107),Z6720,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3527,(R Z7244 u44 44),Z3527,Z3527⟩⟩,⟨⟨Z462,(R Z4756 u100 100),Z462,Z462⟩,⟨Z1393,(R Z5295 u86 86),Z1393,Z1393⟩,⟨Z2672,(R Z6837 u116 116),Z2672,Z2672⟩,⟨Z3738,Z7516,Z3738,Z3738⟩⟩,⟨⟨Z657,Z4881,Z657,Z657⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R Z5525 u93 93) u100 100),(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨Z2897,Z6941,Z2897,Z2897⟩,⟨Z3980,(R (R Z7844 u44 44) u116 116),Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4331,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z978 28),(R Z5052 u78 78),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2058,Z5785,Z2058,Z2058⟩,⟨Z3357,Z7110,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z327 71),Z4637,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R Z5185 u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u111 Z2430 111),Z6749,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3585,Z7294,Z3585,Z3585⟩⟩,⟨⟨Z540,(R Z4777 u86 86),Z540,Z540⟩,⟨Z1566,(R Z5428 u93 93),Z1566,Z1566⟩,⟨Z2741,(R Z6876 u116 116),Z2741,Z2741⟩,⟨Z3801,(R Z7603 u116 116),Z3801,Z3801⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z4903,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1871,(R Z5565 u93 93),Z1871,Z1871⟩,⟨(R u57 Z2942 57),Z6976,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4030 u115 115)⟩⟩,⟨⟨⟨Z141,(R Z4391 u93 93),Z141,Z141⟩,⟨Z1008,(R Z5088 u93 93),Z1008,Z1008⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5847,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3422,(R Z7159 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z344 7),(R Z4702 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1228 96),(R Z5219 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6775 u44 44),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3645,(R Z7366 u44 44),Z3645,Z3645⟩⟩,⟨⟨Z573,(R Z4815 u93 93),Z573,Z573⟩,⟨(R u96 Z1640 96),Z5462,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u62 Z2786 62),(R Z6899 u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3835,Z7662,Z3835,Z3835⟩⟩,⟨⟨(R u96 Z801 96),(R (R Z4926 u78 78) u86 86),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1922,(R (R Z5667 u100 100) u115 115),Z1922,Z1922⟩,⟨(R u57 Z3020 57),(R Z7027 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4067 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4171 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z875 26),(R (R Z4977 u78 78) u93 93),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1977,Z5714,Z1977,Z1977⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7061,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4505 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1083,(R (R Z5133 u100 100) u115 115),Z1083,Z1083⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6615 u44 44),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3498,Z7206,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z422 65),(R Z4740 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,(R Z5267 u86 86),Z1378,Z1378⟩,⟨Z2616,(R Z6816 u116 116),Z2616,Z2616⟩,⟨Z3710,Z7482,Z3710,Z3710⟩⟩,⟨⟨Z615,Z4855,Z615,Z615⟩,⟨Z1743,(R Z5499 u115 115),Z1743,Z1743⟩,⟨(R Z2872 u115 115),Z6926,(R Z2872 u115 115),(R Z2872 u115 115)⟩,⟨Z3880,(R Z7801 u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4240 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u115 115),(R Z5029 u78 78),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5766,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z3317,Z7081,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z314 7),(R Z4571 u115 115),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z5154,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2294 u100 100),Z6726,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3534,Z7264,Z3534,Z3534⟩⟩,⟨⟨(R Z488 u78 78),Z4761,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u28 (R u26 Z1408 26) 28),(R (R Z5305 u86 86) u115 115),(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,⟨Z2676,(R Z6854 u116 116),Z2676,Z2676⟩,⟨Z3758,(R Z7550 u116 116),Z3758,Z3758⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4886,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1821,(R (R Z5530 u93 93) u100 100),Z1821,Z1821⟩,⟨(R Z2903 u64 64),Z6952,(R Z2903 u64 64),(R Z2903 u64 64)⟩,Z3991⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4342,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z982,(R Z5058 u86 86),Z982,Z982⟩,⟨Z2071,(R Z5818 u115 115),Z2071,Z2071⟩,⟨Z3375,Z7120,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z331 71),(R Z4654 u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1195,Z5189,Z1195,Z1195⟩,⟨(R u111 Z2441 111),Z6757,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3593,Z7299,Z3593,Z3593⟩⟩,⟨⟨(R Z545 u107 107),(R Z4782 u86 86),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1578 u32 32),(R Z5446 u100 100),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2757,Z6885,Z2757,Z2757⟩,⟨Z3808,(R Z7614 u44 44),Z3808,Z3808⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4909 u78 78) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1897,(R Z5571 u93 93),Z1897,Z1897⟩,⟨(R u57 Z2946 57),Z6981,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4040⟩⟩,⟨⟨⟨Z163,(R Z4408 u93 93),Z163,Z163⟩,⟨(R (R Z1020 u92 92) u116 116),Z5094,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u121 Z2126 121),Z5851,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3441,(R (R Z7168 u44 44) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z364 71),Z4711,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R (R Z5233 u86 86) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2498,(R Z6789 u44 44),Z2498,Z2498⟩,⟨Z3656,(R Z7379 u44 44),Z3656,Z3656⟩⟩,⟨⟨Z579,(R (R Z4821 u93 93) u115 115),Z579,Z579⟩,⟨(R u1 Z1663 1),(R Z5468 u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2826,Z6904,Z2826,Z2826⟩,⟨Z3854,(R Z7676 u116 116),Z3854,Z3854⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4934 u78 78) u86 86),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1928,(R Z5671 u100 100),Z1928,Z1928⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7037,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩,(R Z4091 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4179,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R Z4995 u78 78) u100 100),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u7 Z1990 7),Z5730,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z3181 62),(R Z7066 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z247,Z4515,Z247,Z247⟩,⟨(R Z1098 u30 30),(R Z5137 u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R (R u43 Z2210 43) u44 44) u47 47),(R Z6675 u44 44),(R (R (R u43 Z2210 43) u44 44) u47 47),(R (R (R u43 Z2210 43) u44 44) u47 47)⟩,⟨Z3505,Z7214,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4746 u78 78) u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,(R Z5274 u86 86),Z1385,Z1385⟩,⟨Z2623,Z6822,Z2623,Z2623⟩,⟨Z3716,Z7496,Z3716,Z3716⟩⟩,⟨⟨Z638,Z4860,Z638,Z638⟩,⟨Z1756,Z5503,Z1756,Z1756⟩,⟨(R Z2876 u115 115),Z6932,(R Z2876 u115 115),(R Z2876 u115 115)⟩,⟨Z3884,Z7818,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4247 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z970,(R Z5038 u78 78),Z970,Z970⟩,⟨Z2042,Z5771,Z2042,Z2042⟩,⟨Z3326,Z7088,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z318 71),Z4580,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R Z5167 u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6737,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3548,(R Z7270 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4766,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1461,(R Z5310 u86 86),Z1461,Z1461⟩,⟨Z2686,(R Z6859 u44 44),Z2686,Z2686⟩,⟨Z3762,Z7569,Z3762,Z3762⟩⟩,⟨⟨(R u7 Z710 7),(R Z4895 u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1828,(R Z5544 u93 93),Z1828,Z1828⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6959,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4357,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,(R Z5063 u86 86),Z986,Z986⟩,⟨(R Z2078 u100 100),(R Z5830 u115 115),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3384,Z7146,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z335 7),Z4662,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1205,(R (R Z5208 u86 86) u93 93),Z1205,Z1205⟩,⟨(R u111 (R Z2450 u107 107) 111),(R Z6762 u116 116),(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,⟨Z3606,(R Z7303 u44 44),Z3606,Z3606⟩⟩,⟨⟨(R u28 Z549 28),Z4802,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u96 Z1586 96),(R Z5451 u100 100),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6889,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3824,Z7626,Z3824,Z3824⟩⟩,⟨⟨Z771,(R Z4914 u78 78),Z771,Z771⟩,⟨Z1902,(R Z5583 u93 93),Z1902,Z1902⟩,⟨(R u121 Z2956 121),Z7011,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4044⟩⟩,⟨⟨⟨Z178,(R Z4419 u93 93),Z178,Z178⟩,⟨Z1032,Z5099,Z1032,Z1032⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5866 u115 115),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3447,Z7174,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z368 71),Z4719,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 (R u26 Z1291 26) 28),(R (R (R Z5253 u86 86) u100 100) u115 115),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6795,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3670,(R Z7390 u116 116),Z3670,Z3670⟩⟩,⟨⟨Z587,(R Z4825 u93 93),Z587,Z587⟩,⟨(R u65 Z1692 65),Z5472,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2834,Z6909,Z2834,Z2834⟩,⟨Z3861,(R Z7716 u116 116),Z3861,Z3861⟩⟩,⟨⟨(R u1 Z823 1),(R Z4956 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1946 u46 46),(R Z5692 u100 100),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7042,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩,(R Z4108 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4124 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z4964 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1954,(R Z5702 u100 100),Z1954,Z1954⟩,⟨Z3071,Z7052,Z3071,Z3071⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z4494 u100 100) u115 115),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5111 u93 93),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2164,Z5871,Z2164,Z2164⟩,⟨Z3458,(R Z7184 u44 44),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z389 1),Z4731,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1346 28),(R Z5258 u86 86),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u114 Z2596 114),Z6806,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3677,(R Z7466 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R Z596 u92 92),(R Z4845 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1701 65),Z5486,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2853,Z6918,Z2853,Z2853⟩,⟨Z3873,Z7777,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4195 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z941,(R Z5010 u78 78),Z941,Z941⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z5746 u115 115),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7071,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4545,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u7 Z1132 7),Z5145,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2284,Z6716,Z2284,Z2284⟩,⟨Z3522,Z7226,Z3522,Z3522⟩⟩,⟨⟨Z453,(R Z4751 u86 86),Z453,Z453⟩,⟨(R Z1390 u92 92),(R Z5290 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2637,Z6832,Z2637,Z2637⟩,⟨Z3733,(R Z7508 u44 44),Z3733,Z3733⟩⟩,⟨⟨(R Z651 u93 93),Z4876,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1788,Z5508,Z1788,Z1788⟩,⟨Z2885,Z6938,Z2885,Z2885⟩,⟨(R Z3975 u78 78),(R Z7829 u44 44),(R Z3975 u78 78),(R Z3975 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4316 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z975 28),(R (R Z5049 u78 78) u115 115),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2053,(R Z5782 u115 115),Z2053,Z2053⟩,⟨Z3351,(R Z7103 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z324 71),(R Z4631 u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),Z5176,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u111 Z2336 111),(R Z6744 u44 44),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3566,(R Z7283 u44 44),Z3566,Z3566⟩⟩,⟨⟨Z522,(R Z4773 u86 86),Z522,Z522⟩,⟨Z1473,(R Z5424 u93 93),Z1473,Z1473⟩,⟨Z2735,(R Z6867 u116 116),Z2735,Z2735⟩,⟨Z3787,Z7587,Z3787,Z3787⟩⟩,⟨⟨(R u71 Z733 71),Z4900,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1839 u44 44),(R Z5559 u93 93),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u57 Z2939 57),Z6970,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4019⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4376 u93 93) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z997,(R Z5070 u86 86),Z997,Z997⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z5844 u115 115),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3412,(R Z7156 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z341 7),(R Z4695 u115 115),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 Z1225 96),(R Z5215 u86 86),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),Z6768,(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3620,(R Z7328 u44 44),Z3620,Z3620⟩⟩,⟨⟨(R u28 Z558 28),Z4810,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1605 u93 93),(R Z5459 u115 115),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u62 Z2774 62),Z6895,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3830,Z7642,Z3830,Z3830⟩⟩,⟨⟨(R u96 Z790 96),(R Z4920 u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1919,(R Z5661 u100 100),Z1919,Z1919⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7020 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4056 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4144 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R (R Z4972 u78 78) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5706 u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z7057,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4501 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R Z5128 u100 100),Z1077,Z1077⟩,⟨(R (R Z2183 u110 110) u122 122),Z6083,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3472,Z7202,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z415 65),(R Z4736 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1352,(R Z5264 u86 86),Z1352,Z1352⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z6812,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,⟨Z3696,(R Z7477 u116 116),Z3696,Z3696⟩⟩,⟨⟨Z602,Z4849,Z602,Z602⟩,⟨Z1712,Z5491,Z1712,Z1712⟩,⟨Z2860,Z6923,Z2860,Z2860⟩,⟨Z3877,(R Z7793 u44 44),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4228 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z945,(R Z5018 u78 78),Z945,Z945⟩,⟨(R u71 Z2019 71),Z5752,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u111 Z3256 111),Z7076,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u7 Z304 7),Z4559,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),Z5150,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2291 u107 107),Z6723,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3528,Z7258,Z3528,Z3528⟩⟩,⟨⟨Z470,Z4757,Z470,Z470⟩,⟨(R u28 (R u26 Z1396 26) 28),(R Z5296 u86 86),(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨Z2673,Z6838,Z2673,Z2673⟩,⟨Z3739,(R Z7518 u44 44),Z3739,Z3739⟩⟩,⟨⟨Z663,Z4882,Z663,Z663⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z5527 u93 93) u100 100) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨(R Z2899 u64 64),(R Z6942 u44 44),(R Z2899 u64 64),(R Z2899 u64 64)⟩,⟨(R Z3982 u86 86),(R Z7848 u116 116),(R Z3982 u86 86),(R Z3982 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4332,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z979 28),(R Z5054 u78 78),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2059,Z5786,Z2059,Z2059⟩,⟨Z3359,Z7111,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z328 71),Z4643,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1177,(R Z5186 u115 115),Z1177,Z1177⟩,⟨(R u111 Z2431 111),Z6751,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3586,Z7295,Z3586,Z3586⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4779 u86 86) u115 115),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1574 u32 32),(R Z5429 u93 93),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2743,(R (R Z6879 u44 44) u116 116),Z2743,Z2743⟩,⟨Z3803,Z7604,Z3803,Z3803⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4904 u78 78) u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1879,(R (R Z5567 u93 93) u115 115),Z1879,Z1879⟩,⟨(R u57 Z2943 57),Z6977,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4031 u115 115)⟩⟩,⟨⟨⟨Z156,(R Z4392 u93 93),Z156,Z156⟩,⟨(R Z1017 u92 92),(R Z5090 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u121 Z2115 121),Z5848,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3425,(R Z7163 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z361 71),(R Z4703 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1231 u86 86),(R Z5220 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u111 Z2485 111),(R Z6777 u116 116),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3649,Z7372,Z3649,Z3649⟩⟩,⟨⟨Z574,(R Z4816 u93 93),Z574,Z574⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5463,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u62 Z2787 62),Z6900,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3837,Z7668,Z3837,Z3837⟩⟩,⟨⟨Z802,(R (R Z4927 u78 78) u86 86),Z802,Z802⟩,⟨Z1923,(R Z5668 u100 100),Z1923,Z1923⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7029 u116 116),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩,(R (R Z4068 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4172 u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u26 Z881 26),(R (R Z4978 u78 78) u93 93),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u7 Z1981 7),Z5715,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7062,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4506 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1086,(R Z5134 u100 100),Z1086,Z1086⟩,⟨(R (R Z2188 u110 110) u122 122),Z6635,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3500,Z7208,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z424 65),(R Z4741 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,(R Z5270 u86 86),Z1379,Z1379⟩,⟨Z2617,Z6817,Z2617,Z2617⟩,⟨Z3712,Z7489,Z3712,Z3712⟩⟩,⟨⟨Z620,Z4856,Z620,Z620⟩,⟨(R u114 Z1744 114),(R Z5500 u115 115),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2873 u115 115),Z6927,(R Z2873 u115 115),(R Z2873 u115 115)⟩,⟨Z3881,(R Z7808 u44 44),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4243 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u115 115),(R Z5034 u78 78),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z2030,Z5767,Z2030,Z2030⟩,⟨Z3318,Z7083,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z315 7),(R Z4572 u115 115),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z5155,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2295,Z6731,Z2295,Z2295⟩,⟨Z3545,Z7265,Z3545,Z3545⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4763 u115 115),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u28 (R u26 Z1409 26) 28),(R Z5307 u86 86),(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨Z2683,Z6856,Z2683,Z2683⟩,⟨Z3759,(R (R Z7562 u44 44) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4887,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1822,(R (R Z5531 u93 93) u100 100),Z1822,Z1822⟩,⟨(R Z2904 u64 64),Z6953,(R Z2904 u64 64),(R Z2904 u64 64)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4351 u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z983,(R (R Z5059 u86 86) u93 93),Z983,Z983⟩,⟨Z2072,Z5820,Z2072,Z2072⟩,⟨Z3376,Z7121,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z332 71),(R Z4655 u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1198,Z5190,Z1198,Z1198⟩,⟨(R u111 Z2443 111),Z6758,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3594,Z7300,Z3594,Z3594⟩⟩,⟨⟨Z546,(R Z4783 u86 86),Z546,Z546⟩,⟨Z1579,(R Z5447 u100 100),Z1579,Z1579⟩,⟨Z2758,Z6886,Z2758,Z2758⟩,⟨Z3809,(R Z7616 u116 116),Z3809,Z3809⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4910 u78 78),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1898,(R (R Z5579 u93 93) u115 115),Z1898,Z1898⟩,⟨(R u57 Z2947 57),(R Z6988 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4041⟩⟩,⟨⟨⟨Z164,(R Z4411 u93 93),Z164,Z164⟩,⟨(R (R Z1021 u92 92) u116 116),Z5095,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u121 Z2128 121),Z5852,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3443,(R Z7169 u44 44),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z365 71),Z4712,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),(R (R Z5247 u86 86) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6791 u116 116),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3661,(R Z7381 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z581,(R Z4822 u93 93),Z581,Z581⟩,⟨(R u1 Z1666 1),Z5469,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2827,Z6905,Z2827,Z2827⟩,⟨Z3858,Z7681,Z3858,Z3858⟩⟩,⟨⟨Z811,(R (R Z4935 u78 78) u86 86),Z811,Z811⟩,⟨Z1931,(R Z5685 u100 100),Z1931,Z1931⟩,⟨(R u57 Z3031 57),Z7038,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4092 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4180,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R (R (R Z4997 u78 78) u100 100) u115 115),Z917,Z917⟩,⟨(R u7 Z1993 7),Z5736,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7067,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z267,Z4528,Z267,Z267⟩,⟨(R Z1100 u30 30),Z5138,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R (R u43 Z2212 43) u44 44) u47 47),(R Z6683 u116 116),(R (R (R u43 Z2212 43) u44 44) u47 47),(R (R (R u43 Z2212 43) u44 44) u47 47)⟩,⟨Z3506,Z7220,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z431 65),(R Z4747 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,(R Z5275 u86 86),Z1386,Z1386⟩,⟨Z2629,Z6823,Z2629,Z2629⟩,⟨Z3718,(R Z7497 u44 44),Z3718,Z3718⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4863 u115 115),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u114 Z1757 114),Z5504,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R Z2877 u115 115),Z6933,(R Z2877 u115 115),(R Z2877 u115 115)⟩,⟨Z3885,(R Z7823 u44 44),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4248 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,(R Z5039 u78 78),Z971,Z971⟩,⟨Z2044,Z5772,Z2044,Z2044⟩,⟨Z3327,Z7090,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z319 71),Z4583,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),Z5168,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6740,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3550,Z7273,Z3550,Z3550⟩⟩,⟨⟨Z493,Z4767,Z493,Z493⟩,⟨(R Z1469 u30 30),(R Z5311 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2689 u50 50),(R Z6861 u116 116),(R Z2689 u50 50),(R Z2689 u50 50)⟩,⟨Z3763,Z7577,Z3763,Z3763⟩⟩,⟨⟨(R u7 Z713 7),(R Z4896 u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1830,(R Z5547 u93 93),Z1830,Z1830⟩,⟨(R (R Z2927 u116 116) u118 118),Z6964,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩,Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4358,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z987 28),(R Z5065 u86 86),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z2079 u100 100),Z5833,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3385,Z7147,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z336 7),Z4666,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1207 u32 32),(R (R Z5210 u86 86) u100 100),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u111 Z2451 111),Z6763,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3609,Z7308,Z3609,Z3609⟩⟩,⟨⟨Z551,Z4803,Z551,Z551⟩,⟨(R u96 Z1588 96),(R Z5452 u100 100),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6890,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3825,(R (R Z7628 u44 44) u116 116),Z3825,Z3825⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4916 u78 78) u115 115),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1903,(R Z5584 u93 93),Z1903,Z1903⟩,⟨(R u121 Z2957 121),(R Z7014 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4046⟩⟩,⟨⟨⟨Z184,(R Z4420 u93 93),Z184,Z184⟩,⟨Z1038,Z5100,Z1038,Z1038⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5867 u115 115),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3451,Z7175,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z369 71),Z4722,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R (R Z5254 u86 86) u100 100),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6799,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3671,(R (R Z7393 u44 44) u116 116),Z3671,Z3671⟩⟩,⟨⟨Z590,(R Z4838 u100 100),Z590,Z590⟩,⟨(R u65 Z1694 65),Z5481,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2836,Z6910,Z2836,Z2836⟩,⟨Z3862,(R (R Z7728 u44 44) u116 116),Z3862,Z3862⟩⟩,⟨⟨(R u65 Z840 65),(R Z4958 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1948 u46 46),(R (R Z5698 u100 100) u115 115),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z3045 121),Z7046,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4112 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32384 ok32384)
