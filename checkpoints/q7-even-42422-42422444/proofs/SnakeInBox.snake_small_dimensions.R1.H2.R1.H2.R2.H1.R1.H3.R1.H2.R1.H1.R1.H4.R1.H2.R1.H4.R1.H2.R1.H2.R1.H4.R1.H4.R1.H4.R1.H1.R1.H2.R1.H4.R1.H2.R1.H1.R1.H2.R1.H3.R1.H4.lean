import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s35765 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 83572212580376) (lf 155653) (lf 155653)) (node (lf 1302685) (lf 83570400722968) (lf 1302685) (lf 1302685)) (node (lf 1777863) (lf 1053965465221333082) (lf 1777863) (lf 1777863)) (node (lf 110620845065368920025317422) (lf 5682272789415183171592) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1138699) (lf 918833285130780679) (lf 1138699) (lf 1138699)) (node (lf 90068884532267570048622602) (lf 85769423994908) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448519) (lf 1130517864806744072) (lf 14027448519) (lf 14027448519)) (node (lf 3252619) (lf 7231817308207136849932) (lf 3252619) (lf 3252619))) (node (node (lf 1450129) (lf 116556286296075) (lf 1450129) (lf 1450129)) (node (lf 11216124826914795126800) (lf 7822338320538517733428) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12617996333166656897046) (lf 1130511268944838682) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3375413) (lf 7453340372176197894166) (lf 3375413) (lf 3375413))) (node (node (lf 1677893641) (lf 702645111598841880) (lf 1677893641) (lf 1677893641)) (node (lf 1564735) (lf 102262635282490) (lf 1564735) (lf 1564735)) (node (lf 123160269275294) (lf 1103496269726875696) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457381) (lf 8781505956480817807402) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1204359) (lf 774704907143184412) (lf 1204359) (lf 1204359)) (node (lf 6644097059) (lf 8633850931400998748188) (lf 6644097059) (lf 6644097059)) (node (lf 58829979607107) (lf 123153356193888) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023669) (lf 7231871349203642138632) (lf 2023669) (lf 2023669))) (node (node (lf 95118293082253) (lf 98962892029963) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538393350187) (lf 7822257251347178405932) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192721) (lf 1130496974353940492) (lf 62128917192721) (lf 62128917192721)) (node (lf 3178765) (lf 7453367388276404027404) (lf 3178765) (lf 3178765))) (node (node (lf 7748434236364146507923) (lf 9060532314) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 8265105214304626065460) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348821) (lf 1103489671851704356) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162439) (lf 8781397861293667696666) (lf 3162439) (lf 3162439))) (node (node (lf 50031738740763) (lf 7822230218754297856024) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033746499) (lf 1008918474234003532) (lf 5033746499) (lf 5033746499)) (node (lf 9445746397716005191888) (lf 1130522266477199422) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3441009) (lf 7674755358550294872112) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2483134469) (lf 85768618082315) (lf 2483134469) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 837755299309240348) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535388921869) (lf 137997837049864) (lf 44535388921869) (lf 44535388921869)) (node (lf 991349) (lf 7969903241739952013320) (lf 991349) (lf 991349))) (node (node (lf 647185) (lf 102263641915450) (lf 647185) (lf 647185)) (node (lf 792728653582860428) (lf 954857687056285740) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933443) (lf 1130500273425743892) (lf 5704933443) (lf 5704933443)) (node (lf 3195163) (lf 7969759133148945661972) (lf 3195163) (lf 3195163))) (node (node (lf 117108525703317) (lf 1053965465221333003) (lf 117108525703317) (lf 117108525703317)) (node (lf 417831) (lf 1008905280631341108) (lf 417831) (lf 417831)) (node (lf 15101272277) (lf 1103489671985922086) (lf 15101272277) (lf 15101272277)) (node (lf 3178833) (lf 7453277329477995986980) (lf 3178833) (lf 3178833))) (node (node (lf 33537051025429) (lf 7822338305145354944536) (lf 33537051025429) (lf 33537051025429)) (node (lf 55531042021443) (lf 1008922871475208276) (lf 55531042021443) (lf 55531042021443)) (node (lf 56631493189671) (lf 1130525565549002822) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375485) (lf 8191327257303536304202) (lf 3375485) (lf 3375485)))) (node (node (node (lf 319495) (lf 963864887586111532) (lf 319495) (lf 319495)) (node (lf 1368229) (lf 954848890963263516) (lf 1368229) (lf 1368229)) (node (lf 8707800064226900869260) (lf 1103472077786349576) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2105565) (lf 7969660049559096819724) (lf 2105565) (lf 2105565))) (node (node (lf 1433759) (lf 112158239719435) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 1053936877919060012) (lf 11879702699) (lf 11879702699)) (node (lf 12544308434414017740820) (lf 1130507970141470742) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3309863) (lf 7453223278585886048278) (lf 3309863) (lf 3309863))) (node (node (lf 5838725143) (lf 8053899275) (lf 5838725143) (lf 5838725143)) (node (lf 11584834534455804051498) (lf 954865383100809274) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14832803997) (lf 1130512369530224682) (lf 14832803997) (lf 14832803997)) (node (lf 3440987) (lf 8191210143922015158310) (lf 3440987) (lf 3440987))) (node (node (lf 4228112411) (lf 963853889986805784) (lf 4228112411) (lf 4228112411)) (node (lf 56630687948871) (lf 1053959967663145046) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407411765419) (lf 1130534362850115672) (lf 131407411765419) (lf 131407411765419)) (lf 702645114081869848)))) (node (node (node (node (lf 548871) (lf 83571944226840) (lf 548871) (lf 548871)) (node (lf 15100780697) (lf 83570937610264) (lf 15100780697) (lf 15100780697)) (node (lf 1777861) (lf 128649974808666) (lf 1777861) (lf 1777861)) (node (lf 131407344681134) (lf 7231799291609604079624) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 614411) (lf 954862086377865268) (lf 614411) (lf 614411)) (node (lf 102815948431523) (lf 85769960947740) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 1130525561388253192) (lf 14966972619) (lf 14966972619)) (node (lf 3318163) (lf 7231871351402665394188) (lf 3318163) (lf 3318163))) (node (node (lf 1812111379) (lf 1008923973335646294) (lf 1812111379) (lf 1812111379)) (node (lf 1450159) (lf 8633995059783214399540) (lf 1450159) (lf 1450159)) (node (lf 119311441649815) (lf 1130514567479771162) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277113) (lf 8781505945485701529622) (lf 3277113) (lf 3277113))) (node (node (lf 10268893333) (lf 6862963498122637312024) (lf 10268893333) (lf 10268893333)) (node (lf 12819325103) (lf 7896161338824648720460) (lf 12819325103) (lf 12819325103)) (node (lf 53332690018385) (lf 1103503966308384816) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424615) (lf 7674755355251759988778) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1335435) (lf 837755301926486044) (lf 1335435) (lf 1335435)) (node (lf 11476967587) (lf 7527082315773431414812) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385788735498) (lf 1053965465624068192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007219) (lf 7969741112153366380552) (lf 2007219) (lf 2007219))) (node (node (lf 112710479093893) (lf 98963563118599) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538393350181) (lf 837764095536480300) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396716473473078771728) (lf 1130511268005314572) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3293453) (lf 8191264172823892541452) (lf 3293453) (lf 3293453))) (node (node (lf 46732801155093) (lf 128649974726667) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661834789) (lf 963869283820683316) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332287348761) (lf 1130514568150859812) (lf 53332287348761) (lf 53332287348761)) (node (lf 3342663) (lf 7453340374375221149722) (lf 3342663) (lf 3342663))) (node (node (lf 85232590957988797898440714) (lf 810731502521712664) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 97322144410151951708749891) (lf 1053954471044661324) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6778806339) (lf 1130512371275055172) (lf 6778806339) (lf 6778806339)) (node (lf 3391859) (lf 8191327243009885143088) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630814725) (lf 1053928081825431563) (lf 4630814725) (lf 4630814725)) (node (lf 12148121765) (lf 837755300651417628) (lf 12148121765) (lf 12148121765)) (node (lf 1495239061920104460) (lf 138001460928574) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007253) (lf 8781650052977196253192) (lf 2007253) (lf 2007253))) (node (node (lf 81605370723245044590002182) (lf 102263910432826) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693858444) (lf 963864886311043116) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 1130517865612050452) (lf 14430150867) (lf 14430150867)) (node (lf 3326235) (lf 7969849205141493235732) (lf 3326235) (lf 3326235))) (node (node (lf 99516339626117) (lf 123153356161035) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228177943) (lf 98964100382772) (lf 4228177943) (lf 4228177943)) (node (lf 1008925627905638552) (lf 1103492970520854566) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3375445) (lf 7674728330355460833316) (lf 3375445) (lf 3375445))) (node (node (lf 10478020865789331144716) (lf 918817894920978456) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11953940561512599404548) (lf 1008922872817385556) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1612345298024710182) (lf 1130517869235929162) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 3473789))) (node (node (node (lf 1368199) (lf 94567328858156) (lf 1368199) (lf 1368199)) (node (lf 11879620745) (lf 963856090218020892) (lf 11879620745) (lf 11879620745)) (node (lf 1695823) (lf 1103475376321282056) (lf 1695823) (lf 1695823)) (node (lf 1153058959936815324) (lf 6124994649384040972300) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 1187857) (lf 116557561413716) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 1053936878858616876) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406084) (lf 1130517865746268182) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3244331) (lf 7453232285785140805654) (lf 3244331) (lf 3244331))) (node (node (lf 118208171532435) (lf 128650914381831) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015911211163) (lf 1008908577555562554) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338139) (lf 1130517867088445482) (lf 6510338139) (lf 6510338139)) (node (lf 3211615) (lf 7674755353052736733222) (lf 3211615) (lf 3211615))) (node (node (lf 6375858207) (lf 1008889885857890328) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 1008923971121053782) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224435015574619766954) (lf 5460866824533992112136) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 810731504870522904)))) (node (node (node (node (lf 548883) (lf 83569729011723) (lf 548883) (lf 548883)) (node (lf 1843353) (lf 6641602571436743295004) (lf 1843353) (lf 1843353)) (node (lf 14564335753) (lf 7517028442) (lf 14564335753) (lf 14564335753)) (node (lf 202317723713616) (lf 8191029983444245594120) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1663115) (lf 98965375369268) (lf 1663115) (lf 1663115)) (node (lf 129205167022243) (lf 7896017206044386557996) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040845519) (lf 1103463281961631756) (lf 16040845519) (lf 16040845519)) (node (lf 3482023) (lf 7231889365801174908940) (lf 3482023) (lf 3482023))) (node (node (lf 10134659219) (lf 117654455762955) (lf 10134659219) (lf 10134659219)) (node (lf 1450129) (lf 954862083089530932) (lf 1450129) (lf 1450129)) (node (lf 122609976533143) (lf 1130525562596212762) (lf 122609976533143) (lf 122609976533143)) (node (lf 3473723) (lf 8191246163922941165590) (lf 3473723) (lf 3473723))) (node (node (lf 14563877013) (lf 8264916047727113371672) (lf 14563877013) (lf 14563877013)) (node (lf 17248542897) (lf 8634031101774372962380) (lf 17248542897) (lf 17248542897)) (node (lf 193520556769360) (lf 1130511271360757822) (lf 193520556769360) (lf 193520556769360)) (node (lf 3441003) (lf 8191327239711350259754) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597603) (lf 954848891969896476) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 8264952078723155656732) (lf 12013854883) (lf 12013854883)) (node (lf 129206509461699) (lf 8053899364) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023603) (lf 7969759126551875895304) (lf 2023603) (lf 2023603))) (node (node (lf 7526974222789667537028) (lf 98964099989515) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11068316686594672459788) (lf 8633995055385167888428) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 15101206733) (lf 1130517865075179532) (lf 15101206733) (lf 15101206733)) (node (lf 3260687) (lf 7305586274501646270484) (lf 3260687) (lf 3260687))) (node (node (lf 83418980732527781374738436) (lf 9060679770) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538661720085) (lf 98962892341300) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426865689) (lf 1130525563267301412) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260747) (lf 7969903251635556663322) (lf 3260747) (lf 3260747))) (node (node (lf 102815008776339) (lf 810731503863889944) (lf 102815008776339) (lf 102815008776339)) (node (lf 15235326147) (lf 963886875201421396) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 1130525565414785092) (lf 15772442819) (lf 15772442819)) (node (lf 3375481) (lf 7453376422963449479230) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074117765) (lf 85771236081692) (lf 11074117765) (lf 11074117765)) (node (lf 810742502000967812) (lf 918820093407363100) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912724082829) (lf 138004682154094) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056427) (lf 6124985642184786214924) (lf 2056427) (lf 2056427))) (node (node (lf 1433745) (lf 112159514902604) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 94566053789740) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 1130488178931875862) (lf 14430134419) (lf 14430134419)) (node (lf 3490077) (lf 6272586621870053474326) (lf 3490077) (lf 3490077))) (node (node (lf 6641530511650192507012) (lf 9060614244) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120606745) (lf 1053941276368257076) (lf 8120606745) (lf 8120606745)) (node (lf 1558297154224275482) (lf 1130522264866586662) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3359063) (lf 8781650068370359042084) (lf 3359063) (lf 3359063))) (node (node (lf 86322065875085) (lf 954846690597830680) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295867589) (lf 116556286427220) (lf 14295867589) (lf 14295867589)) (node (lf 58830516477995) (lf 1130534361910591562) (lf 58830516477995) (lf 58830516477995)) (lf 3383707))) (node (node (node (lf 9739988966106397196292) (lf 94567060504620) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768164659336) (lf 1008892085283848220) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449747535) (lf 1103486371437723656) (lf 7449747535) (lf 7449747535)) (node (lf 25636356158) (lf 7453160222693544607756) (lf 25636356158) (lf 25636356158))) (node (node (lf 3288473609) (lf 116557293060180) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 7896044232040197341236) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834291348) (lf 1130534358420930582) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3457325) (lf 8781397859094644441110) (lf 3457325) (lf 3457325))) (node (node (lf 963857191877664902) (lf 9060679792) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1126004372998013082) (lf 1008908577824047162) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6376087639) (lf 1103486374122078256) (lf 6376087639) (lf 6376087639)) (node (lf 3408225) (lf 8781587019075087368230) (lf 3408225) (lf 3408225))) (node (node (lf 1564831) (lf 83570937511960) (lf 1564831) (lf 1564831)) (node (lf 963883583311200390) (lf 117654590095446) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906480301) (lf 6272523563778688778248) (lf 15906480301) (lf 15906480301)) (lf 837753102903230488)))) (node (node (node (node (lf 1138821) (lf 83570936971271) (lf 1138821) (lf 1138821)) (node (lf 2617548835) (lf 774704903854850076) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 8053981274) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 6493992579054663139336) (lf 811091) (lf 811091))) (node (node (lf 80999653353768227677749252) (lf 98962757812231) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633913990596238000266) (lf 810742497772208172) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192783) (lf 1103472078054785036) (lf 62128917192783) (lf 62128917192783)) (node (lf 3227913) (lf 7674638245168773726220) (lf 3227913) (lf 3227913))) (node (node (lf 10403111059) (lf 123154362794074) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 8634031088580233429044) (lf 483379) (lf 483379)) (node (lf 9076770979996205891734) (lf 1103475378200330276) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 8781623039076013375510) (lf 3547567) (lf 3547567))) (node (node (lf 32437673631771) (lf 774702706307989528) (lf 32437673631771) (lf 32437673631771)) (node (lf 1597507) (lf 963882478497087564) (lf 1597507) (lf 1597507)) (node (lf 15101305049) (lf 1103492972131467326) (lf 15101305049) (lf 15101305049)) (node (lf 3244399) (lf 7969849220534656024624) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1409359877) (lf 85771235835932) (lf 1409359877) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 810733702887145500) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1053954476615417994) (lf 128650377511014) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1859763) (lf 7674728314962298044424) (lf 1859763) (lf 1859763))) (node (node (lf 139275) (lf 102263910252602) (lf 139275) (lf 139275)) (node (lf 130303739125925) (lf 8265096202707324796972) (lf 130303739125925) (lf 130303739125925)) (node (lf 1008921229322190992) (lf 1130488178797658132) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162391) (lf 7453178241490100633620) (lf 3162391) (lf 3162391))) (node (node (lf 99516339626131) (lf 123152013983755) (lf 99516339626131) (lf 99516339626131)) (node (lf 134152566751380) (lf 1008905279289163828) (lf 134152566751380) (lf 134152566751380)) (node (lf 14564384981) (lf 1103478676869480486) (lf 14564384981) (lf 14564384981)) (node (lf 3440973) (lf 7010510435711887654948) (lf 3440973) (lf 3440973))) (node (node (lf 837755303000948874) (lf 837753100285984792) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 8338874188302428700867) (lf 963886876543598676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603345245797105732) (lf 1130514570432561222) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3473785) (lf 8781623061066245931070) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221798021) (lf 954857688062918700) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 954848889621086236) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121510062301325) (lf 1103464381204840456) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056429) (lf 7231790286609372577804) (lf 2056429) (lf 2056429))) (node (node (lf 1695883) (lf 112157031759883) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 1008900882047959084) (lf 7449468971) (lf 7449468971)) (node (lf 46734814781461) (lf 1130496975025029142) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227941) (lf 7969687076654419230742) (lf 3227941) (lf 3227941))) (node (node (lf 7822230220957683957892) (lf 9329115236) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33539064422427) (lf 8633995063081749282874) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101305045) (lf 1103478677137915946) (lf 15101305045) (lf 15101305045)) (node (lf 3227993) (lf 8191147093527231856678) (lf 3227993) (lf 3227993))) (node (node (lf 121506572181645) (lf 954846691940007960) (lf 121506572181645) (lf 121506572181645)) (node (lf 954875284410613892) (lf 1053958869091172436) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1630361895557480490) (lf 1130534362313244752) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506559))) (node (node (node (lf 1122437) (lf 94565516541963) (lf 1122437) (lf 1122437)) (node (lf 58827831877675) (lf 1053928081826021404) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 1130512367248523272) (lf 6375989319) (lf 6375989319)) (node (lf 3187075) (lf 8781325796003048243212) (lf 3187075) (lf 3187075))) (node (node (lf 1187981) (lf 1053958868151468043) (lf 1187981) (lf 1187981)) (node (lf 62125695688749) (lf 837768493582991412) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106488855) (lf 1130496975293464602) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211569) (lf 7453277321781414592534) (lf 3211569) (lf 3211569))) (node (node (lf 1677910037) (lf 6641530511643681980440) (lf 1677910037) (lf 1677910037)) (node (lf 4094124061) (lf 102262098395194) (lf 4094124061) (lf 4094124061)) (node (lf 123710025162911) (lf 1103490772168654896) (lf 123710025162911) (lf 123710025162911)) (node (lf 3514795) (lf 7453277332776530870314) (lf 3514795) (lf 3514795))) (node (node (lf 14966579355) (lf 1008889886931681304) (lf 14966579355) (lf 14966579355)) (node (lf 13356277897) (lf 1053959968602800214) (lf 13356277897) (lf 13356277897)) (node (lf 7584211051) (lf 7674476113383164837896) (lf 7584211051) (lf 7584211051)) (lf 954846689523597323))))) (node (node (node (node (node (lf 286725) (lf 1008889888475185176) (lf 286725) (lf 286725)) (node (lf 1302681) (lf 83570937593880) (lf 1302681) (lf 1302681)) (node (lf 1630345) (lf 123152819290202) (lf 1630345) (lf 1630345)) (node (lf 16040935630) (lf 6124994647185017716744) (lf 16040935630) (lf 16040935630))) (node (node (lf 106507) (lf 918833285130780683) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 85769960865820) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966989007) (lf 1103500665089097736) (lf 14966989007) (lf 14966989007)) (node (lf 3260675) (lf 7453178237092054122508) (lf 3260675) (lf 3260675))) (node (node (lf 1712273) (lf 116557561659476) (lf 1712273) (lf 1712273)) (node (lf 11216124826914795126800) (lf 8265060178308352278580) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610110881991) (lf 1103490770692259866) (lf 122610110881991) (lf 122610110881991)) (node (lf 3424565) (lf 7674701301061115166742) (lf 3424565) (lf 3424565))) (node (node (lf 48929945329673) (lf 8633778871607937433624) (lf 48929945329673) (lf 48929945329673)) (node (lf 516155) (lf 1053944574903140410) (lf 516155) (lf 516155)) (node (lf 1008928926440472734) (lf 1130517867491098672) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3506533) (lf 7453367404769078444074) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335431) (lf 810733703893778460) (lf 1335431) (lf 1335431)) (node (lf 3422904355) (lf 774704905331245084) (lf 3422904355) (lf 3422904355)) (node (lf 99739700883462732043010058) (lf 1053965465221382240) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056437) (lf 7305658325498614562824) (lf 2056437) (lf 2056437))) (node (node (lf 112710479126669) (lf 98965375467572) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131661) (lf 7896044227642150830124) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502292496) (lf 1103478675124649996) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3195149) (lf 7674728317161321299980) (lf 3195149) (lf 3195149))) (node (node (lf 1220629) (lf 6845841419) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 963869283015376948) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882133) (lf 1103490771363348516) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211591) (lf 7453250302382673575962) (lf 3211591) (lf 3211591))) (node (node (lf 85231410240267290920763402) (lf 7896017195049270280216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570617411) (lf 1008918474770874444) (lf 5570617411) (lf 5570617411)) (node (lf 1859683) (lf 1130525565012131902) (lf 1859683) (lf 1859683)) (node (lf 3457393) (lf 7969903263730184568880) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630618117) (lf 85771235917852) (lf 4630618117) (lf 4630618117)) (node (lf 11611185315) (lf 837755299443458076) (lf 11611185315) (lf 11611185315)) (node (lf 42336231399437) (lf 137998105485324) (lf 42336231399437) (lf 42336231399437)) (node (lf 958565) (lf 8191264170624869285896) (lf 958565) (lf 958565))) (node (node (lf 253963) (lf 102261426962443) (lf 253963) (lf 253963)) (node (lf 1062946280693907620) (lf 963864884297777196) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107619411) (lf 1130507970007253012) (lf 6107619411) (lf 6107619411)) (node (lf 3244315) (lf 7453277320681902964756) (lf 3244315) (lf 3244315))) (node (node (lf 99516071190661) (lf 1053965467436007520) (lf 99516071190661) (lf 99516071190661)) (node (lf 516135) (lf 98962892423220) (lf 516135) (lf 516135)) (node (lf 123709622493337) (lf 1130511269750145062) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211601) (lf 7969786163542802956324) (lf 3211601) (lf 3211601))) (node (node (lf 1279038238836817932) (lf 918817893578801176) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042086981) (lf 1008922871609426004) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 1103512763877933126) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391869) (lf 8781650089261079969866) (lf 3391869) (lf 3391869)))) (node (node (node (lf 581639) (lf 94564040146951) (lf 581639) (lf 581639)) (node (lf 11879637129) (lf 8265105201110486532124) (lf 11879637129) (lf 11879637129)) (node (lf 8707854109071898132620) (lf 1130493675550572552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007277) (lf 8191020978444014092300) (lf 2007277) (lf 2007277))) (node (node (lf 1695903) (lf 112159515148364) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 94565517017132) (lf 11879702695) (lf 11879702695)) (node (lf 12544308436063486509076) (lf 1130512368188047382) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3326247) (lf 6272640665065582018582) (lf 3326247) (lf 3326247))) (node (node (lf 84023517438318590189256710) (lf 9329115238) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11584834534455804051482) (lf 954865383637680186) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832738461) (lf 1103492970789290026) (lf 14832738461) (lf 14832738461)) (node (lf 3473755) (lf 8781505954281794551846) (lf 3473755) (lf 3473755))) (node (node (lf 6375596059) (lf 8634040080386325397528) (lf 6375596059) (lf 6375596059)) (node (lf 12027664488512300269574) (lf 117655261102166) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9224444023324234498250) (lf 1071978764957499486) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 774702707851493400)))) (node (node (node (node (lf 286731) (lf 83569594793995) (lf 286731) (lf 286731)) (node (lf 1286289) (lf 1053925883205468184) (lf 1286289) (lf 1286289)) (node (lf 14564237449) (lf 7517012058) (lf 14564237449) (lf 14564237449)) (node (lf 16040706222) (lf 7305586267904576503816) (lf 16040706222) (lf 16040706222))) (node (node (lf 1155211) (lf 963869285364187188) (lf 1155211) (lf 1155211)) (node (lf 129204227498147) (lf 6862999537914772619308) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714443) (lf 1103512759717183496) (lf 16040714443) (lf 16040714443)) (node (lf 3326211) (lf 7453232280287582666764) (lf 3326211) (lf 3326211))) (node (node (lf 1812127763) (lf 1008923973604081750) (lf 1812127763) (lf 1812127763)) (node (lf 1450157) (lf 918833287546896436) (lf 1450157) (lf 1450157)) (node (lf 135804250415255) (lf 1130517866014703642) (lf 135804250415255) (lf 135804250415255)) (node (lf 3309881) (lf 7453367393773962166294) (lf 3309881) (lf 3309881))) (node (node (lf 10268893321) (lf 7822194189957278826520) (lf 10268893321) (lf 10268893321)) (node (lf 12819325087) (lf 8265096220299510841420) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401457315920) (lf 1130525564072607792) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457383) (lf 7969903260431649685546) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597579) (lf 918820090991050759) (lf 1597579) (lf 1597579)) (node (lf 12013838499) (lf 7822230220953321111580) (lf 12013838499) (lf 12013838499)) (node (lf 113813212455107) (lf 1053965466160939104) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056439) (lf 8191102041038283653128) (lf 2056439) (lf 2056439))) (node (node (lf 112711552835717) (lf 98963563118603) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 8633913990591875072044) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448525) (lf 1130512367516958732) (lf 14027448525) (lf 14027448525)) (node (lf 3162383) (lf 8191327223218675843084) (lf 3162383) (lf 3162383))) (node (node (lf 29139004465157) (lf 128652189450330) (lf 29139004465157) (lf 29139004465157)) (node (lf 4094074917) (lf 963869284357554228) (lf 4094074917) (lf 4094074917)) (node (lf 66526426882073) (lf 1103496268921569316) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162443) (lf 7969849208440028119066) (lf 3162443) (lf 3162443))) (node (node (lf 85232590957989897410068490) (lf 810731502655930392) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 112158240014412) (lf 13356277955) (lf 13356277955)) (node (lf 6778806307) (lf 1130517868833275972) (lf 6778806307) (lf 6778806307)) (node (lf 3424627) (lf 8781623053369664536624) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9463472261) (lf 1053928084040663068) (lf 9463472261) (lf 9463472261)) (node (lf 11611185285) (lf 8265060165114212745244) (lf 11611185285) (lf 11611185285)) (node (lf 1495237412451287052) (lf 138001997799494) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007221) (lf 5534689831825006821388) (lf 2007221) (lf 2007221))) (node (node (lf 1187979) (lf 102262634921995) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 94564711612460) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 1103503964429336596) (lf 14295916739) (lf 14295916739)) (node (lf 3375389) (lf 7674755343157132083220) (lf 3375389) (lf 3375389))) (node (node (lf 117108525670533) (lf 123154631426144) (lf 117108525670533) (lf 117108525670533)) (node (lf 434201) (lf 1053941275965571124) (lf 434201) (lf 434201)) (node (lf 52232909840411) (lf 1130514568285077542) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391829) (lf 7674755351953225105444) (lf 3391829) (lf 3391829))) (node (node (lf 1279055281468375052) (lf 7896161310237346398232) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 13758931139) (lf 116555078467668) (lf 13758931139) (lf 13758931139)) (node (lf 1925227) (lf 1130522267282505802) (lf 1925227) (lf 1925227)) (lf 3506557))) (node (node (node (lf 1630343) (lf 1008900883591462956) (lf 1630343) (lf 1630343)) (node (lf 1450149) (lf 85769423896604) (lf 1450149) (lf 1450149)) (node (lf 5436465227) (lf 1130496974085505032) (lf 5436465227) (lf 5436465227)) (node (lf 7449862207) (lf 7010438364923710062604) (lf 7449862207) (lf 7449862207))) (node (node (lf 1140957193) (lf 1008922873824018516) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 94566053969964) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834406036) (lf 1103500666028621846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260715) (lf 7674593214670058078230) (lf 3260715) (lf 3260715))) (node (node (lf 711652314142883974) (lf 128651921129578) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 102816351084699) (lf 102261427224634) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338135) (lf 1130522265135022122) (lf 6510338135) (lf 6510338135)) (node (lf 3277151) (lf 7969903258232626429990) (lf 3277151) (lf 3277151))) (node (node (lf 10551960982613777399830) (lf 83569595334680) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893165251) (lf 8634085150467459645526) (lf 13893165251) (lf 13893165251)) (node (lf 9224444022773874507946) (lf 5534653800828964536328) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 810731499300257803)))) (node (node (node (node (lf 548899) (lf 1053925884748972056) (lf 548899) (lf 548899)) (node (lf 1843345) (lf 6862963500321660567580) (lf 1843345) (lf 1843345)) (node (lf 1712265) (lf 8053899354) (lf 1712265) (lf 1712265)) (node (lf 202317723713584) (lf 7010456377123196321800) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1155085) (lf 1008905279020367879) (lf 1155085) (lf 1155085)) (node (lf 6862972516324592599178) (lf 810742496966901804) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092566125297862) (lf 1130484879725854732) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3383707) (lf 7453250294686092181516) (lf 3383707) (lf 3383707))) (node (node (lf 10403094675) (lf 117654589980683) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 8265096207105371308084) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 1130534358689366042) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3506491) (lf 7674755344256643710998) (lf 3506491) (lf 3506491))) (node (node (lf 972861642219094152) (lf 774702705502683160) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2105535) (lf 954875278705459276) (lf 2105535) (lf 2105535)) (node (lf 15101321437) (lf 1103490773108179006) (lf 15101321437) (lf 15101321437)) (node (lf 3457387) (lf 8781623050071129653290) (lf 3457387) (lf 3457387)))) (node (node (node (lf 7158066364012550996100) (lf 954848888546885643) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 810733701544968220) (lf 15235080355) (lf 15235080355)) (node (lf 1053955576194228418) (lf 128650377511012) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 2056403) (lf 7453277314084833198088) (lf 2056403) (lf 2056403))) (node (node (lf 7527046280383705464964) (lf 98965375615028) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 918828889500385324) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027432081) (lf 1130525561656688652) (lf 14027432081) (lf 14027432081)) (node (lf 3293455) (lf 7453160227091591118868) (lf 3293455) (lf 3293455))) (node (node (lf 83418980840614172431630340) (lf 8053800971) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025196665124454420) (lf 1053941275965472820) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769369) (lf 1103512761596231716) (lf 66526963769369) (lf 66526963769369)) (node (lf 3342667) (lf 8781559990880253329434) (lf 3342667) (lf 3342667))) (node (node (lf 6862900449933387776138) (lf 7527109335172172431384) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624729795) (lf 963886875335639124) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 1103512763743715396) (lf 15772442787) (lf 15772442787)) (node (lf 3408249) (lf 7674755366246876266558) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221601413) (lf 810742494416699403) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 918820093944234012) (lf 1368103) (lf 1368103)) (node (lf 130305886871749) (lf 1103458883646619656) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056379) (lf 6272559594774731063308) (lf 2056379) (lf 2056379))) (node (node (lf 1695889) (lf 1008918476045942860) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 1008900881242652716) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 1130493676490096662) (lf 1744981) (lf 1744981)) (node (lf 3522845) (lf 6493947550754970746902) (lf 3522845) (lf 3522845))) (node (node (lf 7822122132367603810436) (lf 7517011979) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 171531867422744) (lf 1053941276905127988) (lf 171531867422744) (lf 171531867422744)) (node (lf 1558297154224209946) (lf 1130525563401519142) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3408215) (lf 7010528451209908797478) (lf 3408215) (lf 3408215))) (node (node (lf 10537312397) (lf 954846690732048408) (lf 10537312397) (lf 10537312397)) (node (lf 13758931077) (lf 1053958868151615572) (lf 13758931077) (lf 13758931077)) (node (lf 1630363545429098570) (lf 1103500669920936016) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3408255))) (node (node (node (lf 1188959098322862084) (lf 94564711235595) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1400875) (lf 8634085118581622439964) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 1130507969201946632) (lf 5302214727) (lf 5302214727)) (node (lf 210014103650366) (lf 7674521151578461880332) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 5435957257) (lf 116554944118795) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 837768492777685044) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 1130493676758532122) (lf 1761367) (lf 1761367)) (node (lf 3506477) (lf 7453250300183650320406) (lf 3506477) (lf 3506477))) (node (node (lf 963857191810515078) (lf 8053981195) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1126002723126591642) (lf 8634085135074296856634) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6376087583) (lf 1130507971886301232) (lf 6376087583) (lf 6376087583)) (node (lf 3440993) (lf 8191327237512327004198) (lf 3440993) (lf 3440993))) (node (node (lf 1826975) (lf 1008889886126374936) (lf 1826975) (lf 1826975)) (node (lf 14027382981) (lf 117655798054998) (lf 14027382981) (lf 14027382981)) (node (lf 130307833036972) (lf 6493884492663606050824) (lf 130307833036972) (lf 130307833036972)) (lf 918817895927611416)))) (node (node (node (node (lf 1204357) (lf 83571944390680) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 8264916049926136627228) (lf 2885984291) (lf 2885984291)) (node (lf 50032947060803) (lf 123152148234336) (lf 50032947060803) (lf 50032947060803)) (node (lf 811059) (lf 7453223270889304653832) (lf 811059) (lf 811059))) (node (node (lf 81000833945388945089052676) (lf 98965107015732) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913991695749628042) (lf 8633886968994110799916) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192781) (lf 1130493675819008012) (lf 62128917192781) (lf 62128917192781)) (node (lf 3260681) (lf 7969786150348663422988) (lf 3260681) (lf 3260681))) (node (node (lf 12013723795) (lf 123151745499147) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 954862084565925940) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061472918) (lf 1103478676735262756) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3457347) (lf 7453223280784909303834) (lf 3457347) (lf 3457347))) (node (node (lf 50029725442067) (lf 774702706844860440) (lf 50029725442067) (lf 50029725442067)) (node (lf 4765294659) (lf 112156897656908) (lf 4765294659) (lf 4765294659)) (node (lf 15101305041) (lf 1130514569895690302) (lf 15101305041) (lf 15101305041)) (node (lf 3285391) (lf 7453367408067613327408) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 1008892087498440732) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 7527109337371195686940) (lf 1351717) (lf 1351717)) (node (lf 1053955576127045770) (lf 128650914381926) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1728691) (lf 7453376393276635529224) (lf 1728691) (lf 1728691))) (node (node (lf 139271) (lf 1008908580441292858) (lf 139271) (lf 139271)) (node (lf 97318390243469) (lf 954857685714108460) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1130494775867523092) (lf 1728595) (lf 1728595)) (node (lf 3227927) (lf 7453223277486374420500) (lf 3227927) (lf 3227927))) (node (node (lf 117108525670547) (lf 123154631262304) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098977826827436180) (lf 1008905279423381556) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441764505) (lf 1130500274633703462) (lf 119311441764505) (lf 119311441764505)) (node (lf 3457357) (lf 7453232293481722200100) (lf 3457357) (lf 3457357))) (node (node (lf 837756402512576650) (lf 837753100420202520) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1613893) (lf 1008922871206723668) (lf 1613893) (lf 1613893)) (node (lf 1603345245797105700) (lf 1103496271203270726) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3506553) (lf 8781650082664010203198) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1105927) (lf 954857684640038923) (lf 1105927) (lf 1105927)) (node (lf 11745419427) (lf 954848889755303964) (lf 11745419427) (lf 11745419427)) (node (lf 130306155323533) (lf 1130485978969063432) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056413) (lf 7305577262904345001996) (lf 2056413) (lf 2056413))) (node (node (lf 1302663) (lf 1053954470104891403) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 1008900882584829996) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 1103478675795738646) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162407) (lf 8191048005539336503318) (lf 3162407) (lf 3162407))) (node (node (lf 7822230220957885309060) (lf 128649974824971) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 34638576115739) (lf 918836586618650682) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305037) (lf 1130500274902138922) (lf 15101305037) (lf 15101305037)) (node (lf 3277145) (lf 7305766428382346068006) (lf 3277145) (lf 3277145))) (node (node (lf 990878240020267148) (lf 963853889181499416) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 116556286525524) (lf 1630279) (lf 1630279)) (node (lf 130307900334283) (lf 1103503968992739416) (lf 130307900334283) (lf 130307900334283)) (lf 9060679691))) (node (node (node (lf 10268844169) (lf 94566053412875) (lf 10268844169) (lf 10268844169)) (node (lf 58827831894059) (lf 85769423978524) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731143) (lf 1103492968507588616) (lf 7449731143) (lf 7449731143)) (node (lf 3195139) (lf 6125012663782550487052) (lf 3195139) (lf 3195139))) (node (node (lf 11879456909) (lf 1053958870366240852) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672337) (lf 8633913994989921583156) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641470535) (lf 1103478676064174106) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244337) (lf 7969786155846221561878) (lf 3244337) (lf 3244337))) (node (node (lf 1677910025) (lf 7895909108658213191704) (lf 1677910025) (lf 1677910025)) (node (lf 4094074925) (lf 102262635266106) (lf 4094074925) (lf 4094074925)) (node (lf 123160269340878) (lf 1130512369932877872) (lf 123160269340878) (lf 123160269340878)) (node (lf 3375461) (lf 7969786166841337839658) (lf 3375461) (lf 3375461))) (node (node (lf 12819095703) (lf 1008889887468552216) (lf 12819095703) (lf 12819095703)) (node (lf 14564335815) (lf 117655798153302) (lf 14564335815) (lf 14564335815)) (node (lf 7584211047) (lf 5534689829625983565832) (lf 7584211047) (lf 7584211047)) (lf 954846693215076376))))) (node (node (node (node (node (lf 548869) (lf 1008889885857349643) (lf 548869) (lf 548869)) (node (lf 1843359) (lf 1053925882802782232) (lf 1843359) (lf 1843359)) (node (lf 1712325) (lf 123153356161114) (lf 1712325) (lf 1712325)) (node (lf 16040935598) (lf 6493929528659879837704) (lf 16040935598) (lf 16040935598))) (node (node (lf 221195) (lf 954862086109429812) (lf 221195) (lf 221195)) (node (lf 102816082665643) (lf 1053928082228723740) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040730831) (lf 1130522262853320712) (lf 16040730831) (lf 16040730831)) (node (lf 3285391) (lf 7453223273088327909388) (lf 3285391) (lf 3285391))) (node (node (lf 14027202705) (lf 117656804606038) (lf 14027202705) (lf 14027202705)) (node (lf 1369155862660497424) (lf 918833286741590068) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 135804653084887) (lf 1130512368456482842) (lf 135804653084887) (lf 135804653084887)) (node (lf 3473717) (lf 7969849206241004863510) (lf 3473717) (lf 3473717))) (node (node (lf 5972893717) (lf 702645112806801432) (lf 5972893717) (lf 5972893717)) (node (lf 516143) (lf 1053944575440011322) (lf 516143) (lf 516143)) (node (lf 122609909481630) (lf 1103500667773452336) (lf 122609909481630) (lf 122609909481630)) (node (lf 3359079) (lf 7674728333653995716650) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597575) (lf 810733698323546123) (lf 1597575) (lf 1597575)) (node (lf 6644129827) (lf 774704905868115996) (lf 6644129827) (lf 6644129827)) (node (lf 99740291179273090748661770) (lf 123152819339360) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007267) (lf 7453232278088559411208) (lf 2007267) (lf 2007267))) (node (node (lf 112711552868493) (lf 1053941275965161479) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538124898341) (lf 837764094731173932) (lf 33538124898341) (lf 33538124898341)) (node (lf 12396716465226540220432) (lf 1130500272888872972) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3244301) (lf 7453376395475658784780) (lf 3244301) (lf 3244301))) (node (node (lf 29139004497941) (lf 128649974726663) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 963869283149594676) (lf 1482805) (lf 1482805)) (node (lf 48934106603545) (lf 1130512369127571492) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227975) (lf 8191120065332397817882) (lf 3227975) (lf 3227975))) (node (node (lf 85232590831888008332066826) (lf 810731501850624024) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5570650179) (lf 112158239916108) (lf 5570650179) (lf 5570650179)) (node (lf 6913040483) (lf 1130534361105285182) (lf 6913040483) (lf 6913040483)) (node (lf 3482023) (lf 8191264192615101841456) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 85770967498780) (lf 2483200005) (lf 2483200005)) (node (lf 12148056227) (lf 8633913981795782049820) (lf 12148056227) (lf 12148056227)) (node (lf 44535388872717) (lf 137999716098084) (lf 44535388872717) (lf 44535388872717)) (node (lf 958549) (lf 8191327221019652587528) (lf 958549) (lf 958549))) (node (node (lf 385055) (lf 1053944576446644282) (lf 385055) (lf 385055)) (node (lf 1062946280693907596) (lf 8265105209906579554348) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107586627) (lf 1130512368053829652) (lf 6107586627) (lf 6107586627)) (node (lf 3277083) (lf 7969786154746709934100) (lf 3277083) (lf 3277083))) (node (node (lf 117108257235077) (lf 123152819290123) (lf 117108257235077) (lf 117108257235077)) (node (lf 516119) (lf 1053941275965554740) (lf 516119) (lf 516119)) (node (lf 14564368537) (lf 1130512369261789222) (lf 14564368537) (lf 14564368537)) (node (lf 3244369) (lf 7453340379872779288612) (lf 3244369) (lf 3244369))) (node (node (lf 1279055281468424212) (lf 918817893713018904) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 55531042021381) (lf 8634085149367948017748) (lf 55531042021381) (lf 55531042021381)) (node (lf 1612349146651181126) (lf 1130534361642156102) (lf 1612349146651181126) (lf 1612349146651181126)) (node (lf 3416479) (lf 8781650096957661364312) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122439) (lf 94567060422700) (lf 1122439) (lf 1122439)) (node (lf 1450151) (lf 963856088875843612) (lf 1450151) (lf 1450151)) (node (lf 8707854107422429315212) (lf 1103473177297993736) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007261) (lf 8781316788803793485836) (lf 2007261) (lf 2007261))) (node (node (lf 1695919) (lf 963886877550231636) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 94566053888044) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 909809595953266710) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162411) (lf 7231871356900223533078) (lf 3162411) (lf 3162411))) (node (node (lf 118207768879251) (lf 128650377510919) (lf 118207768879251) (lf 118207768879251)) (node (lf 11584825526706189451290) (lf 963872580879171642) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1826911) (lf 1130514568553513002) (lf 1826911) (lf 1826911)) (node (lf 3490139) (lf 7674728331454972461094) (lf 3490139) (lf 3490139))) (node (node (lf 4228112407) (lf 963853890657894424) (lf 4228112407) (lf 4228112407)) (node (lf 12027736546106338197510) (lf 117655797973078) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9224444023324234498218) (lf 1103512765488545886) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 774702708119928856)))) (node (node (node (node (lf 548875) (lf 83572212662296) (lf 548875) (lf 548875)) (node (lf 1843357) (lf 1053925883742339096) (lf 1843357) (lf 1843357)) (node (lf 1613961) (lf 8053882970) (lf 1613961) (lf 1613961)) (node (lf 131407344681134) (lf 7453160220494521352200) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1269899) (lf 98965106933812) (lf 1269899) (lf 1269899)) (node (lf 129205167038635) (lf 7527082324569524437036) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972615) (lf 1130534357481406472) (lf 14966972615) (lf 14966972615)) (node (lf 3350935) (lf 8191102043237306908684) (lf 3350935) (lf 3350935))) (node (node (lf 3422773267) (lf 117654455762951) (lf 3422773267) (lf 3422773267)) (node (lf 11879686289) (lf 918833288083767348) (lf 11879686289) (lf 11879686289)) (node (lf 122609976631495) (lf 1103500666297057306) (lf 122609976631495) (lf 122609976631495)) (node (lf 3359035) (lf 7674728322658879438870) (lf 3359035) (lf 3359035))) (node (node (lf 14563877015) (lf 7895981166252251250712) (lf 14563877015) (lf 14563877015)) (node (lf 105015844126878) (lf 954875277900152908) (lf 105015844126878) (lf 105015844126878)) (node (lf 193520556818520) (lf 1103512762401538096) (lf 193520556818520) (lf 193520556818520)) (node (lf 3359083) (lf 8191264189316566958122) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1335443) (lf 918820090991050763) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 7896017197248293535772) (lf 15235063971) (lf 15235063971)) (node (lf 129206509478091) (lf 123153356292192) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023651) (lf 6494019600652427411464) (lf 2023651) (lf 2023651))) (node (node (lf 112711552966797) (lf 98964099989511) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068316686594672508940) (lf 837764096207568940) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 123709085573325) (lf 909804098395127820) (lf 123709085573325) (lf 123709085573325)) (node (lf 3211535) (lf 8781650055176219508748) (lf 3211535) (lf 3211535))) (node (node (lf 46732801187861) (lf 7516930059) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074901) (lf 1008905279020679220) (lf 4094074901) (lf 4094074901)) (node (lf 66526963769429) (lf 1103500666968145956) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195211) (lf 7453376403172240179226) (lf 3195211) (lf 3195211))) (node (node (lf 102815008792731) (lf 8633886957998994522136) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624713411) (lf 963886874530332756) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 1103500669115629636) (lf 7181492323) (lf 7181492323)) (node (lf 3473779) (lf 8781650074967428808752) (lf 3473779) (lf 3473779)))) (node (node (node (lf 10000343173) (lf 85770967646236) (lf 10000343173) (lf 10000343173)) (node (lf 12148056197) (lf 918820092602056732) (lf 12148056197) (lf 12148056197)) (node (lf 1495239061920055308) (lf 138002266234954) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023638) (lf 5682263784414951669772) (lf 2023638) (lf 2023638))) (node (node (lf 1187975) (lf 102263910498362) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 1053936877918961708) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 1130525562193559572) (lf 14295916691) (lf 14295916691)) (node (lf 3391773) (lf 6051225692985136201750) (lf 3391773) (lf 3391773))) (node (node (lf 117110136348821) (lf 6845923339) (lf 117110136348821) (lf 117110136348821)) (node (lf 991285) (lf 98963563528244) (lf 991285) (lf 991285)) (node (lf 50033349713947) (lf 1130517866820010022) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424597) (lf 7969903257133114802212) (lf 3424597) (lf 3424597))) (node (node (lf 10537361557) (lf 954846689926742040) (lf 10537361557) (lf 10537361557)) (node (lf 14295802051) (lf 1053958868151599188) (lf 14295802051) (lf 14295802051)) (node (lf 61030076801099) (lf 1130525565817438282) (lf 61030076801099) (lf 61030076801099)) (lf 3539325))) (node (node (node (lf 1122313) (lf 1008900880973791243) (lf 1122313) (lf 1122313)) (node (lf 1351817) (lf 85769960767516) (lf 1351817) (lf 1351817)) (node (lf 5436465223) (lf 1103478674856214536) (lf 5436465223) (lf 5436465223)) (node (lf 25636487262) (lf 7231799293808627335180) (lf 25636487262) (lf 25636487262))) (node (node (lf 3288473613) (lf 1008922871206674443) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 7527109350565335220276) (lf 16040452267) (lf 16040452267)) (node (lf 9002984002601856041108) (lf 1130522263792844822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3309867) (lf 7969741119849947774998) (lf 3309867) (lf 3309867))) (node (node (lf 7895918115861830975622) (lf 128650914381835) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126004372998078634) (lf 1053944574500356154) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510338079) (lf 1130525563669954602) (lf 6510338079) (lf 6510338079)) (node (lf 3318163) (lf 8191264187117543702566) (lf 3318163) (lf 3318163))) (node (node (lf 1302683) (lf 83569729552408) (lf 1302683) (lf 1302683)) (node (lf 14430036163) (lf 1008923971792142422) (lf 14430036163) (lf 14430036163)) (node (lf 15906726093) (lf 6051162634893771505672) (lf 15906726093) (lf 15906726093)) (lf 810731505138958360)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053925885017407512) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008893188419813520) (lf 7527046286976412385308) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 1777801) (lf 128650377511002) (lf 1777801) (lf 1777801)) (node (lf 1657386792661942320) (lf 7453178234893030866952) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 24740957921293) (lf 1008905281637974068) (lf 24740957921293) (lf 24740957921293)) (node (lf 8633859947400709554314) (lf 8264952087519248678956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 1130485979237498892) (lf 1712209) (lf 1712209)) (node (lf 3178761) (lf 7969759128750899150860) (lf 3178761) (lf 3178761))) (node (node (lf 12013707411) (lf 117656804851798) (lf 12013707411) (lf 12013707411)) (node (lf 434227) (lf 954862083760619572) (lf 434227) (lf 434227)) (node (lf 8191327264458147414166) (lf 1103473179177041956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3522875) (lf 8781587010278994346006) (lf 3522875) (lf 3522875))) (node (node (lf 1269787) (lf 774702705636900888) (lf 1269787) (lf 1269787)) (node (lf 2105521) (lf 954875279242330188) (lf 2105521) (lf 2105521)) (node (lf 15101321433) (lf 1130512370872401982) (lf 15101321433) (lf 15101321433)) (node (lf 3506539) (lf 8781650071668893925418) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1089541) (lf 954848892238331932) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 810733701679185948) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 128650914381924) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056371) (lf 7453340364479616499720) (lf 2056371) (lf 2056371))) (node (node (lf 7527046286980976582794) (lf 954865384644313146) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 918828890037256236) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556881) (lf 1130534357749841932) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326223) (lf 7969669061156398088212) (lf 3326223) (lf 3326223))) (node (node (lf 99516071190675) (lf 9329115226) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 98963563429940) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691900403601495457816) (lf 1130534359360454692) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3375437) (lf 8191327230915257237530) (lf 3375437) (lf 3375437))) (node (node (lf 711654513434574986) (lf 837753099614896152) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161633475) (lf 8634040113371674230868) (lf 14161633475) (lf 14161633475)) (node (lf 128658095751330) (lf 1130534361507938372) (lf 128658095751330) (lf 128658095751330)) (node (lf 3424633) (lf 7969903271426765963326) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074183301) (lf 837764098019508268) (lf 11074183301) (lf 11074183301)) (node (lf 6912532515) (lf 7896161312436369653788) (lf 6912532515) (lf 6912532515)) (node (lf 112713566560397) (lf 1130480481410842632) (lf 112713566560397) (lf 112713566560397)) (node (lf 25502318652) (lf 6493920523659648335884) (lf 25502318652) (lf 25502318652))) (node (node (lf 1302667) (lf 112159246549068) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 1008900881376870444) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369477) (lf 1103473178237517846) (lf 48933972369477) (lf 48933972369477)) (node (lf 3490079) (lf 7305604289999667413014) (lf 3490079) (lf 3490079))) (node (node (lf 7822230220957885309074) (lf 9060679780) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1531963) (lf 98964100481076) (lf 1531963) (lf 1531963)) (node (lf 1558295504352788506) (lf 1103512761730449446) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3424599) (lf 7453250308979743342630) (lf 3424599) (lf 3424599))) (node (node (lf 14832345237) (lf 8634031073187070640152) (lf 14832345237) (lf 14832345237)) (node (lf 14295801989) (lf 116556286443604) (lf 14295801989) (lf 14295801989)) (node (lf 1630363545429098538) (lf 1130522267685158992) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3441023))) (node (node (node (lf 1188963496369373188) (lf 94564845453323) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 32438747504683) (lf 1008892085954936860) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989323) (lf 1103489669972656136) (lf 6375989323) (lf 6375989323)) (node (lf 2105569) (lf 7969669056758351577100) (lf 2105569) (lf 2105569))) (node (node (lf 5436219409) (lf 116557293076564) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 8264979113515059462196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775721031) (lf 1130494776270176282) (lf 52232775721031) (lf 52232775721031)) (node (lf 3522861) (lf 7674611229068567592982) (lf 3522861) (lf 3522861))) (node (node (lf 1253401) (lf 9329115248) (lf 1253401) (lf 1253401)) (node (lf 4094124085) (lf 1008908578629353530) (lf 4094124085) (lf 4094124085)) (node (lf 105784551419033653416149022) (lf 1103489672657010736) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473761) (lf 8781623047872106397734) (lf 3473761) (lf 3473761))) (node (node (lf 10671579287) (lf 1008889886260592664) (lf 10671579287) (lf 10671579287)) (node (lf 14564253893) (lf 117655798071382) (lf 14564253893) (lf 14564253893)) (node (lf 1957999) (lf 7231754255613330292744) (lf 1957999) (lf 1957999)) (lf 918817896196046872)))) (node (node (node (node (lf 1335429) (lf 83572212826136) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 774704904525938716) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 1053965465221365856) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 6272640657369000624136) (lf 679987) (lf 679987))) (node (node (lf 81000834017446539126980612) (lf 98962757812235) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 810742498443296812) (lf 1417261) (lf 1417261)) (node (lf 53331750395921) (lf 1130494775330652172) (lf 53331750395921) (lf 53331750395921)) (node (lf 3293449) (lf 7453340366678639755276) (lf 3293449) (lf 3293449))) (node (node (lf 14161207443) (lf 123154631229530) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 954862085102796852) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 1130500274499485732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178821) (lf 7453232287984164061210) (lf 3178821) (lf 3178821))) (node (node (lf 50031738724379) (lf 6862999526919656341528) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 112158239834188) (lf 5033730115) (lf 5033730115)) (node (lf 15101272273) (lf 1130517868430622782) (lf 15101272273) (lf 15101272273)) (node (lf 3375473) (lf 7674728336952530599984) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630585349) (lf 1008892087766876188) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 7822257242551085383708) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 8053981286) (lf 1679437) (lf 1679437)) (node (lf 9224480056518695862450) (lf 8191246156226359771144) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 253969) (lf 102263641899066) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 954857685848326188) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 1130496974890811412) (lf 5839167571) (lf 5839167571)) (node (lf 3277079) (lf 7453232284685629177876) (lf 3277079) (lf 3277079))) (node (node (lf 117110136283283) (lf 123154362843232) (lf 117110136283283) (lf 117110136283283)) (node (lf 134152566636692) (lf 8634085131775761973300) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101272279) (lf 1103486373450989606) (lf 15101272279) (lf 15101272279)) (node (lf 3490125) (lf 7453250307880231714852) (lf 3490125) (lf 3490125))) (node (node (lf 1286173) (lf 8633913979596758794264) (lf 1286173) (lf 1286173)) (node (lf 46734412128323) (lf 116555078385748) (lf 46734412128323) (lf 46734412128323)) (node (lf 13134604253569890156580) (lf 1130517868967493702) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3187075) (lf 8191327254005001420868) (lf 3187075) (lf 3187075)))) (node (node (node (lf 73735) (lf 954857688331354156) (lf 73735) (lf 73735)) (node (lf 95668720124038) (lf 8634031075386093895708) (lf 95668720124038) (lf 95668720124038)) (node (lf 8707854109071898132676) (lf 1103466580228128776) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2105589) (lf 7453151215494289850380) (lf 2105589) (lf 2105589))) (node (node (lf 1433735) (lf 1053954472319729740) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 94565517000748) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486623812) (lf 1130500273559961622) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3211559) (lf 6125057705276382412822) (lf 3211559) (lf 3211559))) (node (node (lf 1237015) (lf 7517028363) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 954865382295502906) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304989) (lf 1130507971483648042) (lf 15101304989) (lf 15101304989)) (node (lf 3359067) (lf 7453340380972290916390) (lf 3359067) (lf 3359067))) (node (node (lf 1302559) (lf 8265105198911463276568) (lf 1302559) (lf 1302559)) (node (lf 56630151012419) (lf 117654455795798) (lf 56630151012419) (lf 56630151012419)) (node (lf 130307900334251) (lf 1130525566756962392) (lf 130307900334251) (lf 130307900334251)) (lf 702645113813434392))) (node (node (node (lf 1187977) (lf 94567329103916) (lf 1187977) (lf 1187977)) (node (lf 90067113590792198824411146) (lf 85769960849436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 1130514566271811592) (lf 7449862223) (lf 7449862223)) (node (lf 3219847) (lf 6272586616372495335436) (lf 3219847) (lf 3219847))) (node (node (lf 14026940557) (lf 116555749425163) (lf 14026940557) (lf 14026940557)) (node (lf 1369121227842879504) (lf 837768494254080052) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 47834326425623) (lf 1130500273828397082) (lf 47834326425623) (lf 47834326425623)) (node (lf 3309873) (lf 7231979443291280621590) (lf 3309873) (lf 3309873))) (node (node (lf 48929945346057) (lf 8264843990133075312664) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094074909) (lf 1053944574500454458) (lf 4094074909) (lf 4094074909)) (node (lf 1008928926440472734) (lf 1103492971191943216) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391845) (lf 7453340383171314171946) (lf 3391845) (lf 3391845))) (node (node (lf 14966579351) (lf 83569729634328) (lf 14966579351) (lf 14966579351)) (node (lf 1712327) (lf 123152013983834) (lf 1712327) (lf 1712327)) (node (lf 7584210991) (lf 7453151213295266594824) (lf 7584210991) (lf 7584210991)) (lf 963853892201398296))))) (node (node (node (node (node (lf 286727) (lf 1008889888743620632) (lf 286727) (lf 286727)) (node (lf 1286297) (lf 83570400739352) (lf 1286297) (lf 1286297)) (node (lf 14027366537) (lf 6845923418) (lf 14027366537) (lf 14027366537)) (node (lf 131407344681134) (lf 7010438362724686807048) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 352267) (lf 954862082686615563) (lf 352267) (lf 352267)) (node (lf 129204361732267) (lf 1053928082765594652) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893198023) (lf 1103503963624030216) (lf 13893198023) (lf 13893198023)) (node (lf 3293443) (lf 7969732107153134878732) (lf 3293443) (lf 3293443))) (node (node (lf 1204243) (lf 117657073041494) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 918833286875807796) (lf 11879702701) (lf 11879702701)) (node (lf 122610110881943) (lf 1103492969715548186) (lf 122610110881943) (lf 122610110881943)) (node (lf 3522869) (lf 8191210135125922136086) (lf 3522869) (lf 3522869))) (node (node (lf 5972893705) (lf 6641602569237720039448) (lf 5972893705) (lf 5972893705)) (node (lf 516127) (lf 102262635364410) (lf 516127) (lf 516127)) (node (lf 1843297) (lf 1130522265537675312) (lf 1843297) (lf 1843297)) (node (lf 3408231) (lf 7453376411968333201450) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1204363) (lf 810733704162213916) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 6862999529118679597084) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385855918090) (lf 123153356210272) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007251) (lf 7674593206973476683784) (lf 2007251) (lf 2007251))) (node (node (lf 95118293049477) (lf 1053941275965161483) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 837764095402262572) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461298487312) (lf 1130507969470382092) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3260685) (lf 7674755338759085572108) (lf 3260685) (lf 3260685))) (node (node (lf 46731190542357) (lf 128651921014874) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187605) (lf 8634040095779488186420) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769431) (lf 909817292534661156) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293511) (lf 7453277323980437848090) (lf 3293511) (lf 3293511))) (node (node (lf 85232590957989897477251082) (lf 8264952076524132401176) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 6644392003) (lf 112158239932492) (lf 6644392003) (lf 6644392003)) (node (lf 7181475939) (lf 1103490773510832196) (lf 7181475939) (lf 7181475939)) (node (lf 3359091) (lf 8781560002974881234992) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630683653) (lf 85768752300043) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499043) (lf 837755300114546716) (lf 99517413499043) (lf 99517413499043)) (node (lf 1495239061920104516) (lf 137999850315814) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 958517) (lf 8781623031379431981064) (lf 958517) (lf 958517))) (node (node (lf 647199) (lf 1053944576715079738) (lf 647199) (lf 647199)) (node (lf 1062944631225090188) (lf 8634040091381441675308) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107586579) (lf 1130514567077117972) (lf 6107586579) (lf 6107586579)) (node (lf 3293467) (lf 7453340371076686266388) (lf 3293467) (lf 3293467))) (node (node (lf 117110136316053) (lf 123154362990688) (lf 117110136316053) (lf 117110136316053)) (node (lf 319511) (lf 98963563511860) (lf 319511) (lf 319511)) (node (lf 15101272217) (lf 909818392046288934) (lf 15101272217) (lf 15101272217)) (node (lf 3342673) (lf 7453367401470543560740) (lf 3342673) (lf 3342673))) (node (node (lf 1279055281468424204) (lf 918817894384107544) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 11953868503918561476612) (lf 1008922872280514644) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1612349146651181094) (lf 1103496271471706186) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3441021))) (node (node (node (lf 1237127) (lf 94564040146955) (lf 1237127) (lf 1237127)) (node (lf 1368201) (lf 963856089010061340) (lf 1368201) (lf 1368201)) (node (lf 8707854109071898083468) (lf 1130494775062216712) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941725) (lf 5682272791614206427148) (lf 1941725) (lf 1941725))) (node (node (lf 7600842271574581133446) (lf 963886877818667092) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 1053936878321745964) (lf 16040468655) (lf 16040468655)) (node (lf 121510330671253) (lf 1130514567211335702) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195179) (lf 7305658333195195957270) (lf 3195179) (lf 3195179))) (node (node (lf 118208171548823) (lf 128650377510923) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015911276715) (lf 963872582892437562) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034775) (lf 1103496269324222506) (lf 53332690034775) (lf 53332690034775)) (node (lf 3539291) (lf 7453376409769309945894) (lf 3539291) (lf 3539291))) (node (node (lf 6375596055) (lf 963853891194765336) (lf 6375596055) (lf 6375596055)) (node (lf 12027736550504854511622) (lf 1008923970986836054) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9224444023324234301610) (lf 1130534363252768862) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 810731499300257799)))) (node (node (node (node (lf 286739) (lf 83571944243224) (lf 286739) (lf 286739)) (node (lf 1253521) (lf 83570937692184) (lf 1253521) (lf 1253521)) (node (lf 1777873) (lf 128649974825050) (lf 1777873) (lf 1777873)) (node (lf 62129856716849) (lf 7969669054559328321544) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1400971) (lf 98962086723595) (lf 1400971) (lf 1400971)) (node (lf 129205167055019) (lf 7822230229749414133804) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714439) (lf 666609718516678668) (lf 16040714439) (lf 16040714439)) (node (lf 3449251) (lf 8781397853597086302220) (lf 3449251) (lf 3449251))) (node (node (lf 5570256915) (lf 117656804687958) (lf 5570256915) (lf 5570256915)) (node (lf 11879686289) (lf 7896161325630509187124) (lf 11879686289) (lf 11879686289)) (node (lf 135804653068487) (lf 1130522264061280282) (lf 135804653068487) (lf 135804653068487)) (node (lf 3391803) (lf 7969885235038023893014) (lf 3391803) (lf 3391803))) (node (node (lf 10268876937) (lf 774702704831594520) (lf 10268876937) (lf 10268876937)) (node (lf 1564849) (lf 954875278034370636) (lf 1564849) (lf 1564849)) (node (lf 193520556818512) (lf 1130534360165761072) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391851) (lf 8781559999676346351658) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597587) (lf 918820095219302428) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 810733700873879580) (lf 11476983971) (lf 11476983971)) (node (lf 129206375243971) (lf 128649974825060) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023635) (lf 7453250292487068925960) (lf 2023635) (lf 2023635))) (node (node (lf 6346382602072256233604) (lf 98965107179572) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068316684945203691532) (lf 837764096744439852) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15101206735) (lf 1130514566540247052) (lf 15101206735) (lf 15101206735)) (node (lf 3244303) (lf 6124994653782087483412) (lf 3244303) (lf 3244303))) (node (node (lf 83417800140907063963435012) (lf 9329049690) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557072917) (lf 98962758123572) (lf 3557072917) (lf 3557072917)) (node (lf 53332287332377) (lf 1103503965503078436) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244363) (lf 7674755346455666966554) (lf 3244363) (lf 3244363))) (node (node (lf 102814874558611) (lf 810731503327019032) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161584323) (lf 8265105231896812109908) (lf 14161584323) (lf 14161584323)) (node (lf 6913024067) (lf 1130522266879852612) (lf 6913024067) (lf 6913024067)) (node (lf 3252619) (lf 7453367415764194721854) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 85769960259595) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 8633995046589074866204) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724082885) (lf 138003608412254) (lf 114912724082885) (lf 114912724082885)) (node (lf 206716307144792) (lf 6051198665889813790732) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1302673) (lf 954875280517398604) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 94565516918828) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 1130534358286712852) (lf 14430134467) (lf 14430134467)) (node (lf 3473693) (lf 6125012669280108625942) (lf 3473693) (lf 3473693))) (node (node (lf 117110136283269) (lf 128649974808587) (lf 117110136283269) (lf 117110136283269)) (node (lf 991257) (lf 98964100399156) (lf 991257) (lf 991257)) (node (lf 1558297154224275530) (lf 1103500667102363686) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490133) (lf 8781623046772594769956) (lf 3490133) (lf 3490133))) (node (node (lf 10537361549) (lf 8265096191712208519192) (lf 10537361549) (lf 10537361549)) (node (lf 117111747289283) (lf 116555749556308) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076604459) (lf 1103512764146368586) (lf 61030076604459) (lf 61030076604459)) (lf 3359103))) (node (node (node (lf 9739988966106397196292) (lf 1008900883859898412) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450121) (lf 1008892085149630492) (lf 1450121) (lf 1450121)) (node (lf 6376005711) (lf 1130500272620437512) (lf 6376005711) (lf 6376005711)) (node (lf 25636487230) (lf 7305586270103599759372) (lf 25636487230) (lf 25636487230))) (node (node (lf 5435957261) (lf 1008922874092453972) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 7822257255745224917044) (lf 12819226791) (lf 12819226791)) (node (lf 9003002017000365523092) (lf 1130525562327777302) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3375405) (lf 8191102048734865047574) (lf 3375405) (lf 3375405))) (node (node (lf 963853893275631750) (lf 128652189565034) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126004372998078618) (lf 102262098313274) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 52232909938767) (lf 1130534359763107882) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375457) (lf 8781559997477323096102) (lf 3375457) (lf 3375457))) (node (node (lf 1302679) (lf 1053925882802683928) (lf 1302679) (lf 1302679)) (node (lf 14430101703) (lf 1008923972329013334) (lf 14430101703) (lf 14430101703)) (node (lf 15906726061) (lf 6124949611188743929864) (lf 15906726061) (lf 15906726061)) (lf 837753102634795032)))) (node (node (node (node (lf 1106053) (lf 83571944325144) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 7822194192156302082076) (lf 1335331) (lf 1335331)) (node (lf 972891882010476680) (lf 128650914381914) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 202317723467824) (lf 6272631650169745866760) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 42334217805837) (lf 1008905279020367883) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633913991695816810634) (lf 810742497637990444) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 53331750412365) (lf 1130488178260787212) (lf 53331750412365) (lf 53331750412365)) (node (lf 3211529) (lf 7453277316283856453644) (lf 3211529) (lf 3211529))) (node (node (lf 14161191059) (lf 117657073287254) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 954862083894837300) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571222) (lf 1130494776941264932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3350935) (lf 8191327228716233981974) (lf 3350935) (lf 3350935))) (node (node (lf 17044376608787) (lf 8633850929201975492632) (lf 17044376608787) (lf 17044376608787)) (node (lf 17181425840) (lf 8265105227498765598796) (lf 17181425840) (lf 17181425840)) (node (lf 15101321425) (lf 909831586185822270) (lf 15101321425) (lf 15101321425)) (node (lf 3539307) (lf 7453340386469849055280) (lf 3539307) (lf 3539307)))) (node (node (node (lf 872488965) (lf 963856091224653852) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 810733702350274588) (lf 15235113123) (lf 15235113123)) (node (lf 1053955576194228362) (lf 8053981284) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1859795) (lf 7453367386077380771848) (lf 1859795) (lf 1859795))) (node (node (lf 7527046286980775231620) (lf 954865384912748602) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 7896161321232462676012) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206673) (lf 1130485979774369812) (lf 15101206673) (lf 15101206673)) (node (lf 3195157) (lf 7010456383720266088468) (lf 3195157) (lf 3195157))) (node (node (lf 117108257235091) (lf 123154362826848) (lf 117108257235091) (lf 117108257235091)) (node (lf 134152566751396) (lf 98964100300852) (lf 134152566751396) (lf 134152566751396)) (node (lf 123709622509781) (lf 1130496976098770982) (lf 123709622509781) (lf 123709622509781)) (node (lf 3391821) (lf 8781650062872800903194) (lf 3391821) (lf 3391821))) (node (node (lf 837756402579759242) (lf 8264979098121896673304) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 15235375299) (lf 963886876006727764) (lf 15235375299) (lf 15235375299)) (node (lf 55531981545509) (lf 1103492972668338246) (lf 55531981545509) (lf 55531981545509)) (node (lf 3449251) (lf 8191264200311683235902) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 918828887084204043) (lf 13221666949) (lf 13221666949)) (node (lf 6912598055) (lf 8265096193911231774748) (lf 6912598055) (lf 6912598055)) (node (lf 114912724033677) (lf 1103463281693196296) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105595) (lf 7010429357724455305228) (lf 2105595) (lf 2105595))) (node (node (lf 1433739) (lf 112156897542155) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 8634085127377715462188) (lf 4228243499) (lf 4228243499)) (node (lf 48933972369429) (lf 1130494776001740822) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195173) (lf 7453178242589612261398) (lf 3195173) (lf 3195173))) (node (node (lf 7822230218758660702340) (lf 8053882891) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638710399003) (lf 918836585410691130) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765570287405265141786) (lf 1130534359494672422) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3490135) (lf 7453277330577507614758) (lf 3490135) (lf 3490135))) (node (node (lf 14832345229) (lf 954846691403137048) (lf 14832345229) (lf 14832345229)) (node (lf 117111747289221) (lf 1053958868554301524) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545428901930) (lf 1130525566220091472) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3473791))) (node (node (node (lf 1188963496839159814) (lf 1053936877918584843) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 32438613270563) (lf 1008892086491807772) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449731147) (lf 1103490769484300296) (lf 7449731147) (lf 7449731147)) (node (lf 3162371) (lf 8191029985643268849676) (lf 3162371) (lf 3162371))) (node (node (lf 9731940489) (lf 116555078336523) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 837768493448773684) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 765696606900404250) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178801) (lf 7969759134248457289750) (lf 3178801) (lf 3178801))) (node (node (lf 13745439023113) (lf 6346382606463792283672) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094124077) (lf 1008908579166224442) (lf 4094124077) (lf 4094124077)) (node (lf 123710025162959) (lf 1130511270421233712) (lf 123710025162959) (lf 123710025162959)) (node (lf 3490145) (lf 8781650069469870669862) (lf 3490145) (lf 3490145))) (node (node (lf 12819095707) (lf 8634085116382599184408) (lf 12819095707) (lf 12819095707)) (node (lf 1630405) (lf 1053959968065929302) (lf 1630405) (lf 1630405)) (node (lf 62129856929895) (lf 7453115184498247565320) (lf 62129856929895) (lf 62129856929895)) (lf 954846692946640920)))) (node (node (node (node (lf 1597573) (lf 774704900767711243) (lf 1597573) (lf 1597573)) (node (lf 3422871587) (lf 774704904660156444) (lf 3422871587) (lf 3422871587)) (node (lf 58829979639883) (lf 123152819322976) (lf 58829979639883) (lf 58829979639883)) (node (lf 1666395640378834994) (lf 7010510420318724866056) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 81000834017453136398098442) (lf 98965107032116) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 810742498980167724) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418129) (lf 1103475376589717516) (lf 62127843418129) (lf 62127843418129)) (node (lf 3326217) (lf 7969849200743446724620) (lf 3326217) (lf 3326217))) (node (node (lf 14161240211) (lf 9328951386) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 963869282344288308) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 1130507971080994852) (lf 1777753) (lf 1777753)) (node (lf 3195205) (lf 8191102050933888303130) (lf 3195205) (lf 3195205))) (node (node (lf 32437673615379) (lf 7527082313574408159256) (lf 32437673615379) (lf 32437673615379)) (node (lf 5570601027) (lf 1008918473562914892) (lf 5570601027) (lf 5570601027)) (node (lf 17248821457) (lf 1103500668712976446) (lf 17248821457) (lf 17248821457)) (node (lf 3408241) (lf 7453376415266868084784) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1409392645) (lf 85770967482396) (lf 1409392645) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 8264979100320919928860) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535388921925) (lf 128650914431082) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007157) (lf 7674755336560062316552) (lf 2007157) (lf 2007157))) (node (node (lf 385041) (lf 102263910334522) (lf 385041) (lf 385041)) (node (lf 130303739076749) (lf 954857686519414828) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 1103478675661520916) (lf 6107603027) (lf 6107603027)) (node (lf 3162395) (lf 7453250299084138692628) (lf 3162395) (lf 3162395))) (node (node (lf 99516339658901) (lf 123152148201483) (lf 99516339658901) (lf 99516339658901)) (node (lf 516147) (lf 1008905280094470196) (lf 516147) (lf 516147)) (node (lf 14564384921) (lf 1130507971215212582) (lf 14564384921) (lf 14564384921)) (node (lf 3539277) (lf 7969759141945038684196) (lf 3539277) (lf 3539277))) (node (node (lf 15944730714125) (lf 837753101628162072) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505150531) (lf 116556286345300) (lf 55530505150531) (lf 55530505150531)) (node (lf 1603345245796859940) (lf 1103500669249847366) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3219847) (lf 8191327255104513048646) (lf 3219847) (lf 3219847)))) (node (node (node (lf 188423) (lf 963864887317676076) (lf 188423) (lf 188423)) (node (lf 11879637157) (lf 954848890426392604) (lf 11879637157) (lf 11879637157)) (node (lf 8117504253868195217548) (lf 1130488177992351752) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2105581) (lf 7674512144379207122956) (lf 2105581) (lf 2105581))) (node (node (lf 1695879) (lf 112159246712908) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 94566053871660) (lf 7449600047) (lf 7449600047)) (node (lf 12544308436063486623764) (lf 1103486372377247766) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3227943) (lf 7010501420816051503126) (lf 3227943) (lf 3227943))) (node (node (lf 5838675991) (lf 9060679782) (lf 5838675991) (lf 5838675991)) (node (lf 32439015923739) (lf 8634031091878768312378) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832804045) (lf 1130511270018580522) (lf 14832804045) (lf 14832804045)) (node (lf 3391835) (lf 7969849215037097885734) (lf 3391835) (lf 3391835))) (node (node (lf 2080595991) (lf 963853889852588056) (lf 2080595991) (lf 2080595991)) (node (lf 56630687883331) (lf 117654590013526) (lf 56630687883331) (lf 56630687883331)) (node (lf 130307900137643) (lf 1103512765085892696) (lf 130307900137643) (lf 130307900137643)) (lf 702645106632753163))) (node (node (node (lf 1253513) (lf 837768496066019380) (lf 1253513) (lf 1253513)) (node (lf 90068884478223274941366282) (lf 1053928081826037788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 1103496267042521096) (lf 14027448523) (lf 14027448523)) (node (lf 3227907) (lf 7010456379322219577356) (lf 3227907) (lf 3227907))) (node (node (lf 1187977) (lf 116557293224020) (lf 1187977) (lf 1187977)) (node (lf 1369155862660497452) (lf 837768494790950964) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 52232641372183) (lf 1130507970409906202) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326257) (lf 7305766419586253045782) (lf 3326257) (lf 3326257))) (node (node (lf 5972893719) (lf 702645111464624152) (lf 5972893719) (lf 5972893719)) (node (lf 4094009373) (lf 102262098411578) (lf 4094009373) (lf 4094009373)) (node (lf 123160269340830) (lf 1130514568956166192) (lf 123160269340830) (lf 123160269340830)) (node (lf 3424613) (lf 7969849217236121141290) (lf 3424613) (lf 3424613))) (node (node (lf 14966841503) (lf 1053925882802765848) (lf 14966841503) (lf 14966841503)) (node (lf 14027382921) (lf 123152148201562) (lf 14027382921) (lf 14027382921)) (node (lf 7449960551) (lf 7969660047360073564168) (lf 7449960551) (lf 7449960551)) (lf 83571944144920))))))
set_option maxRecDepth 524288 in
private def p35765 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5ac0888ccf00720604037507780ba05d40c4806f0072333a83ac7bd0db541ce004830b018719643298651058a0b2404782eb04520a6a004c0c51ade030c1c78d8f054632d407c80c51ade0e3c6c780c3054632d4045829f1a6a014405781d3199e073c6899073037a0022839c1850302378420a8c8c801300248398cf0a0df379c832c46b20cd002683a86350c46030c0628d6f071e363c1518cb501160a7c69a8051015e074c19c80b3059a07c4043865b0cb200247f98dd10a96379c7f58dd908ba4194279906f0a223712837c46b0742018c1f187210cf21a5403b840d19194196106857a9fe710f4328901d08aa11446e28db51bb2018c236839b0352379c24485810b0a161c2798ff2a02f1ef439041a988da018c0f180c90d561abc33c86810e821c94251856707c500266c782a3196a074c6678109059a022c14f8d3500a2021c32880091ba240742288dc51bb2018c23681a91bce078c0d2873181921b04342c7bf0d5906a63288489087600c412840099b1e0a8c65a81d3199e042421e82cd0116021c328906f1bb211ac00490651bce405c39886850d8a06a413c820713dd405e0438653084e108c13c83a1136a371410490168013069436086c50cfa1a14356873101920024211506f887a3fac22b8de71b6a415c0f1906ea0eb0e3c6c780f501e237642098c8ca0e707c43298347071a0bbc6ab506f873a069421186c50f361cc282dc653154b02340db486583ee4112431c11102d51a4e340869900ed09ee3df86b6818707c40628d6f0ca61a4c5528651159a09ec43288630186021c319862b20de2b1c1728d8f20b637647f58de720ae41840788c8d031610440b883ff0a2541be678906f018a35bc3298693154a1944566827b10ca21a443180c3010e18cc315838f1b1e416c6ec8feb0206379c07384811b8a147427f8ac2a0df0bbc1a38d568d2703143498d6ea0d31f443d340c58ca6194404780c48d2707c406180870d26379c56382cb05de0b946ab8d8f00c241a2349c0870d2607c40618653071a415c32880d701ca0b2c17782e520c6355c6c78d1300c241842a5905b01da41bc6e8507188a210da837c4371bb2114465a46938d26379c678805f0186401c16582e505d6363c6b7808720d3416c833cfeb1bb1401e0f88ac78ca60e32551c091200d1a4e678805f03e2194c82b86930112152c689838d011a194c0db80c305960b946c7906101da073c65a47ab8d121b82349c5690ae215940f887ab18a2194c32886330c563744048901d20d214746b78ac515462b1c2d385d30f1a1a4c3e0906f20ce344a837c3590ca941b63e9878f8f8a1e3a835c6e101921a2435950638ca6418a834c6530ca2031617582968187194c0ee838d03ba035c07282ef05ca0bac8328d571b1e35bc6f3821d0b02077406280c3017a41a417e8d130dee19e4372820d04fa06840cc8a18a0d3194c833c20d036d419632981e703c633c46899063823206ea830c2fd0192417e37b905d8f7a1aaa82dc65101ea0bf437b86790d560324235846d20a9416602780aea0af194423c847520ab371480e8dd0a0a7194c06d80dd07194146329904f819e4136068838ca0971f5c3d1c6130d231a443d150498cde411e7e8864ea08b194c565c08d03751eae3d5904515bd1eae5658ad30ad2379c0ff87ab01ca1602822c34f0422264a821c64907a2157c27447ab83fe1eac1c64233846208cc31e50418146119a81fc3bb08cd40f60ce81c4a06b19542c790350f8540ee29f8518a073162c81bc74b206b1f143b850098c92132429d8561028213aa381c65520121c0a3d5c38115a6159433887cf0d261d243d58adea0670d3454b47ab869e264c56587ab0a5a2aec324834d152e0c6c0a383388f5719041a68a970c960c6c19c8123028e2aec25f84de8ebb1eac30f474d8f6e1d32365c75d0fa21b2a818c7650ef21c4a817c7d10eb940b63ae87d10f6140ae3a487518fa21d42814c7b70e0516d6016802f0b69409e294871d82be1402347c2eb05250e7e32a87c10f8e1a4c347875d0f0a1dfc2a785b90b760e7c02485c7043212fc26383c7002a1c743de8676a04b19b430887cf0fa21e72811c22b04520dca810c36f06e6023c11482eb0529407e288850d0241146e1d9851aa03b024424383b30875406e3258336a0330624088815086e7194c1b95017891a07f4288857ca02b034c07182148d7b1e6c35e501386360cda808c1f30b01403e06c80df0065403632185bf201719543bf90098f6e1f1a116c22b045a18f2803c4890875401624880e6a00718b431b8516a003120c7ffc1f30af93ff62b4858e9ff703fc0f7818b04293fe67f58fec9fef04440a94ff58ab6119a7f9c3e309463fc63908fef8f7a1d022cfc2e70c15146e04884870869145628d862f0a29166e2cf859b0cd13fb663e854b1911164e0f982150cea164c3344fe787e614522bfc091075a3f9a2bdc57f01c615ea7f5c1f30b2e3fa624185809fcf113c23f84349fcb158c3344fe3883a3f862a78fdf8caa1d747eec7d10f813f6e3d9877d8f8a1df2378c6550de21e943e44fd98c66189c7ebc5f10ab619a27eac41d0aa93f4e25784b701cd3f463d88fcf8fa21f3a08fc11f03693f367e68bc70a462fb27e6c5270a5a2eda7e5c4cb099a00ca7e4c22f05d209727e3c5670986153a327c6410c9d) (ReplayFast.packedGroup 6 0x78c0d18109211a331a6d7c087193a325c65990c7080d2b8e35587bd0d412ac63298651011e0bac14b90b701852a06045804b015d281e32986510bf22df2181c65318222dfc0ce8a80818342046c3800901720b4c06080c3018a0c0c6508d371ac203b423d868918d6104c6b4860f140d1a2601b8d7700e6096434a80130cf21c841f2430383f6418c06080c32102002405c82d30ca20c0c3448daf15620a8c57085f915c52ac66c38c9d19563154203847b1aed1a2607880ed18aa3fac5584303860603d40768cb0818342040fd90630172002406090b7212a4324344909306051a263448ff988fe41c2344c2d30ca2432c34480f118be31f47fc85cf181d432e23b847b1b711a266c386530ca21a246a28d051b72101c2e786df16fa303c34081a1217d1a2686584070dc235dc3448c7d0e4e109a865c6530ca233d46a585cf07422df460783e503421a3639480c90d1a1ad26bbc6db0dc219e434486950e4e35da864d081216e361c0fd9063001202e41698d371ac231ac23d80f1216a432407290711aca0e841f287210e4e19e434486950dc201cc0018258a19307ec56350c78dbe078c862c681217f1abc06450b78116194c32882eb052e0adc13850b5a1260b4c329909519f235846b48c6b08f6183c6088b7f0342425e06486ab0d5e19e434086950e4a35de84b8072818342040fd9063001202e40608daf082635dc50350b181920f9435790af8f5e1c92839c2b7052d281e03f8a070c6a188c1368337187a0d445a64d778c1e35da6d7c413060536ae20383e518731b843b687268607021c6c382d307e60c0c20386db0dbe19e434086f70d5e30e43078dbd1a16375c23d81e3019130e6329865118722dfc13c83008607021c16986530ca2353467a8d5308e2183c0f18c3916fe032413c83029b0f01840318d4487e7021c16986530ca20fcc238860f187230445bf827906021bdc33c86ab0db6032420381a119e90fce6a68dbd080e11ec6d540c1a10207ec00480b905a602ec06080f507e6361c2098d4d1b7a101c6d5c6e10d121c9c1f283e7074213cc6e484890b09361e7f58d7783f6194c8398d6887e703d405d808b05a6194c3288ab11aee0fcc2098d691a9a0bac12c821705352ac607a8ab11aef104c6eb4ab181ea02ec16983f3080e104c6a64407843a09621f9c0f5018202ec37086890e4e0fcc2098dbc87e70f941f3839b09ea0fcc20384111b5d0fce6d5840b1ba902e684080091a76018416e90b707e642c455881fb217a356c10e80b90826360c0c590af1b1642d412c86e10d121c9c2018d7b07ca0f9c1cd84f51aee102c6c350b58b86100c6bd50af83f6418c03382dd00c218d485787270d121b8412c85c302d605c46bd8111203d42be85b8061215e12342448d7b1afe170c213c3a107c902e669d81fb217a356c10e906319fa03a405c82dd00c231bc0798d831fd609c46c58051084e19f436e82590b860ff46bd4427811642dc373872d216a41c46bf85cf0a9609fc213829d087a02ca838c08b0ca241c2558d081156234ea858d0811a7642c40fd8ab0a1630fcc04590811a76002485890bd1ab62b1c0728ab1043a0b74030865120c633f485f82590b8635ec80e8d7f0b9e34746c590c38a9643062fd8c14a17f418c67e90b705ba018436f86e10d021a2435787270192078c6c58feb215e360a85ec65320e542ee2e183e4a163194c3288085010e33f46ad904505d6423e016829a95630d1c66e43f3801242dc8408d3b05ba018432980c3194a03140418d5b07e62ac40f880c9071a03948588cdd211e079c82d8d8b217308342c050b1843a0b740309063217233f46bd81e30b86362c12c8feb2162360a85cd06319fa078c6c58d1d8a221612558d053043a020c16e80610ca21aac35686af0cf219f434086950dce1b7c12c85c31af640746bf85cf04fe0a9c68e826d18de0d1c0f8803700de33740ba818702e214246c343f3818603146ad8ca5210234ec00480ef01d6360c637826d194a18d431183371a3a0a9c1f98d7b0b862a641a3834b19ba062c4ca43f3994a196c32c8651203a0fcc6bf8d7708ca173c2218ab0a16f194423b847b1afe40746bd50b588fa11fc2408d7f1af642ce2e783a10a9610a2831c08d20c542c6030808308e20b7436f86810d5e03bc06481dd0dc21a2439386dd0cfa1cb48578489091a35fc6bd85cf08820e8421250af88e201842c284f30a2235ec2e183e6a15b017c01b80eb02f6421a003c087054603b400350aba03a3702854c0f508e24272853c09905fa429635186f98f7e1be2851c09108fe039a850c7af0d75427e35d87af0d5d4276064860f06071acc181909b8d121bf284cd0991a22079c668509983be078c6775097800a0f92003c2d30ca20bf483086f7000e017c031867919b2338c372901d04fe173c6735095810a021c67c509381ea03c4640509186720942847ccfd03be3372846c08b03a64162845c72d084942263de86b8a10f01bc842c0c920bb417434a50838f361b12840c2ef200d41ce175838c80130024839830b1b1d41ce83980090cb2194c17b82c305d641fe0f8838ca0fb0b3c0309060a0e707c4839507b853a0bf283cc1cf20b541de37b82fca0e741cc00482bb1b1e09b464680f100ba0adc6b782cd053a194c829838d05de355c17e86fb0d021a641a38cf120ee)) (q (ReplayFast.packedGroup 6 0xe5a868c29d065e434286cc3810cae0e5c12f90d7868633d286ac26b072d434e18c8362a1a3423465c506383ea418a867c08d0ca600dc01c8ca71986044c0e881b8a19b0bcc1728006a18317ec00450b986320e0c1b1508d81f24232856ccf90b9e34227f6cfed18bd4296568857115914266247860ca12719443065077890a039a838c00300e541662488580a0a30bdc00382f3159936ae07b8a80998b044c4324bf7819e035482c4acd8ca21812342c0c90d0a1b9a54dc7bd0dc924963288d65203a3582386c651086e114421e803701351a063d786de8cf31ebc34c40c380c22492060c5cf1a9502e6328847708f6352c80e8d44800f420400480b90182030c38680071a95115e27984ff0b0a354a003c651203a351423d8cd700be115c16981f1200e039417586811a6e001c0438c9d01923fe43558d4d0cf2183c5fb470d8182002405c82d30ca2018480380d701ca0bac386901d08760e641a38ce319b211ec2e18daa8e1b0304061834719cd18063e8870c8ae7038c1c644518ca2024480e8437195611446de427784fe1b9433c9076818709dc0048477018202e482881f1200e035c07282eb0c0233642e780c3000e325483c8cd115360a7414f8cd300a202bc106858119de152c2b94a9b8b9e022416990710db915ce32886350c46081c0e989ef06720d2c59940c38012030480382eb0c0233642e780e503e202e43288a9b20b641e410680c3192a16041518cef0ae62b3254dc0bd0012030480382eb0c0233642e7827708ee022405c82d319a242647f58a9b19d12ac627b8be09537183c8604601868e09de00484770112030405c82d32102335c13b8d370b9e41440f8900701ca18043408a9b04da319a54dc05f01e205ec0649061215a1aac14e8c9d0cf2423434a8cbb124b00e4037468183be079c67a8d532172416a300cd370cb2194431a86230586345c1388337053e2a6c1a5832f132e063c65d427785d6401a060c0b92102002432d86590ca6194431a86330c56188c03381fb018209dc04782eb052e0a6c558860101860074016824301ee406c073818b0826103420a816d09d2144c0ab848908ba0bfc49285c31a2e35346a18681197524966928dbd1b523314340c60f087e0cbc58542ff9a96170c6dc4277818207ec831800921024254340892512ca0bfc6a585ff04ed41a6852809c8cfb1efc3514277a10202e422b80090bf609da22bc0f501da35347fc8c9c84ef00248408651203a351423d8d8701720b4c13b83010dee19e48678c1484ef194480e8d870ca630545c1827720d10bfe004908103f6418c060892512ca1a0484a80b905a6194403082ff203a347422b8dcd053e11f40f18d2904da31f4078867c85ff00242e1821d01720b4c6dc9093219a09fc37286790dee0bfc17e860f01da36f47fc8caaa19b17fc00450938012170c05c82d3053e0a8c6928cab04da3fe46de909308e2183c2ff90c1843a01843288c1520d3433433c8bf78dee0c124b2c65119ea34242e1901d1a09249634081fb20c6030405c90810012196c32b86510b9e249467a85c31a0a3474688896507fa30542b8856917ee30a428485a092cb183c1fe8d0a924b002434081fb018202e4840838112ca418c84a85cf124a354c68e8d87188e173c23b82d32182430c1509069219f1aac372827f0502086c0d08d17019209b40788c6692cb002434081fb20c6425406080b90702170c4b290710542430c6258d1d189d3f7630f86551fba1e9a866c6ab0dca03240d08282a1931904861c6710f9f19547ee87cea183194486050b78ce2422e7e7877aa0fb36f468e8dd6a0e308742e782d304fe1b94834c6790dee17ec17f4daf8c3e41a43bd49658182002434085cf124b1944861468183f6418c84a80c1001202e416990810ca234dc67c80610b86358480e8d1d0d0235946b6847703c619f606486ab0cf21bdc2fd830485f7014405740c183f6418c00480b905a6420432880c1203a347417d86011a6e35b467c8d6508fa0224340806103f634746b681e320c207ec68e8d6d0a96078c04480610cfa0324340c0f501e235a41ff8c6a8cfb0a7404480610ca61ab4357867d0d021b0439686df04b2003c0099051071a069421180d7037a10f404b80b5194118062018ab085f707ec0608d1d20c6002405c82d321020bec22b85cf0dba33d43008d528dbb021c030821d080e09fc36e87998f7e1b9a300c009210202e406081fb05f6115c2e786510a96303a22bc08703f63474328901d20c634246a58dcd03c611f483e80f501e237241ff8c7c85f7021c68e8651203a418c169829d053e0a8c300860f05f6115c6848d4b1b9a078c030840708fa41aa22bc65108ee173c22b879900c242dc492479988ee173c22b80871b5e1e6434086df080e0ff46a647998116194435780c903c615b42b98cf31a16300402880fd041a02ba22bc087196634c46a98dd70116014403080fd0166101c21e84570dba36c433e839d2115180668e906305a641c423b85cf0c021e6434086df12ca354c863c061080d25963288965182a101c85bc54b19e941c6151829f053a021c68e8651203a418c1698caf1a12352c6948dcd00c2101c028847d03c61b7436f867d0d021b0435787990192180407a827920e2372268ec48d1a3941c60458651203a418c68480fd090202bc68e81bd1b9a) (ReplayFast.packedGroup 6 0x86c669512b81c6033c06a865b0cb2194405780b5003e014c21d845c999b33343358cb4995f024c0df8ccd0cd6333a654c1dd224e07b487d90952216455c8848d5f00ba03248bb81ef03e645e48ae844f0d5e1ebc39286ad0f7e1b9c07180d50cb61964328825f22f645b48958caf221e0a745fb8ca922d2118a887c1ed224e43ec84a827d0502086c69a8d310b9e443a8bdc03703da449c87d909522ae077402e91091abe44f28bccdb11add45de88481ed01c603543289167087645641d68d00a2eb10f421b517382ee01c28b8c43d094545be0bb8162a257336464a8cd317ee086c8954caf81c6033c06a8651086e02c4657854b196545b689390fb2212357c8ab81ed212a077402b804f22ba32a28b4c3ad0875457e01d8072a2bb01748ae515580ba00d40394ccd99de3334659810b037e068a227d109089e459c0f6912721f642548ab81dd00ba357c06486ad0f7e1b9c360915f06ba45a48aa81ef03e633bc6278dcd0216173c0d181ab05060a041bf854d22d708941118fdca2d30d741ed862b0ca618cc2b281ef0a3a19ac6788dd109fe152c5b25167a24e43ec0f69165818a42b468951638b9e10a28b0c66b1ba1457e89390fb221244446b7435786ae3f72888c1f31b6319ac6b64d5f85ae4442227d157221207b489390fb212a077407180d500ba194421b844f1b6235bc6af82df22bb45640644db1a2ae44240f6912721f642540ee805d05ae03246d8915ba2b219ac6da51598d561ef434a805d21b936c60f6912721f642548ab81dd00ba0b5c06486ab0f7a1a540f990dd1b61455e884847b08f245560f98de6a26f07cc0f88da2a217449c8859137210235ca8a8c37f1fb9108616b835d0022004c0d58421050544de88591091b1e07cc886c66b1b15442e07180e10ca21834885509780ba425a885c1ed224e43ec84a81dd00ba42048a2910b03e633fc6248da51aba368c0f7915119c2032408586ad221a1efc2e7854b0d821cb489b81aaa2a311dc8a8510b83e607bc8939081221619ac1a28ceea21707bc8858cf0a2a70a7c17e51518ca211f423d81f32155453e80e8dcca197432c6e284731ba145366d181fd19c1452e35580c88d331a643d786fb060945267fc8d9aa28f017403b5145a2320b446ae5143843a41aa82fc0c920be0c128a0d01d1b2944fe89f82dd05be34fa89fcd5705b63692855d0ab1b9944f6064913b8d561ef434a807289f713ec7ee51398b9e2db489bc42906b20d7c89a51318b9e2db2893c1ef224d41ae8358258a24f449c07180e10ca244c489381f319de0384335900719c144d61d283a71fb944ce3b686e104b144c63068cf0a2530804662511f81c6038432891290cd6447a893c347224d44be2e78d5c8f531f143d4861ea25b08741ae912b853a09f2894c1f31a21449e07080e30ca2449c3048d56a24f07cc6a980e1200e19ac69f512180ba4482892c6790df542168428076a24713cc2c3857aa24300ec037511f8c1a344a88ecd6f21f234d288dc05d00e1446616b82cd1ae5445e07180e10ca211dc3068de6a22b173c6e6511380ba00f4038511185be35ba887c0e301aa01743288d29203a10ec692839909fe0f8a886c0e301c2036c06a86511b3610ec018825ca2170d146d2510981c60384849505788fa415a883cd7306923372376c76d0dd9440e8818d12a1f308a487c510580ce07f4283816ca2070d746b7510184520b12394c7170e510ad604586510ca60ad414b50ff95c6032287ec6ad019143ee0478a5ca1f31944329808f05660a6287bc05d01d6026403890f58cf21a92879c35d04f943c626185670aa143be043827ca1db060c0be8cb6a1d30b8414d4a5d8ca2194c52e470f8f8a1c3a86cc79b0dd5434639283e4a18309fc82ec0991a3f1bb43b686a8998b022c07d82bb05f5297611782e90535260e4c18125025229724c1c9d5025a260a660c6ed002a1db43434cb999de19ac6784afb8caa1ecc3e287c295cf14740c68512918b4174038486587420f8a3dac7d30ebf1f143af47578f6e1ed2359c6b301911d2e67f906319c1188e3ab87790fb106de3e2874a818b0cdc86d8337018a06dc8288cfc836f433432c86510ca602348318cc503ee21940db802d053641e41039051058a265c66e817919810cde0628651066e43341858ae70c0a430457043378c4633fc1c183368c47418c04683370ca2194c18581ed070606ec0db8ce10226081c6618179132d0cde328865306162aaa062c6510ca6347c06290cd17062df430290c0818b031468f88c519fe194432988c7053a188c31a8309052e33e486c8cf3066e0a9c57d90d1192d231632886530c6a231c31181ed037606dc0898207067226f41a58afa818b347c86d829d018a43a467c8cfd053e0a8c6798c9700a2001c86686510ca6231c07c80af118a081c65c89bca1d3194432988c720c633140fb9051036e33746608179040e26f2687c5fb186532e6059865b0cb207c484680e71972122c2428181030a117462f840b1a1d43962b586709a3f0e0c872906321d2347c67050eb9b3611dc6d250e1811a194432990e09a3f43a4046829d0cae19443298347072e34fc0f6830904be41e414b8d1f194e0a9c6ae50e98ca64334873c1f7071943961c18cff21c7433480350e185320a5c01680e12089437e18c8364a1bb00f403950db8cae))) (q (q (ReplayFast.packedGroup 6 0x462c7f9800920ae078c0428ac706060b2c17582e11b6234fc6b985c301e2425a181cac723163fcc0049193012219443298cc1052e0c0c16982dd061634ea181c6510122194c14d8031087210f421d847f052e0a7480e905703c6021402e80c90d561ef435087412332465c056856914fe0c0c2538d4d0b8636f253fc6510bf217ec503819d14fd00260048da4958f3fcc6ae8ac7231635bc69b82dd1b22464c048865101ca10dc21d843d073233348c44ac782ba2b1a7f9d1931fe60394165919b05c2456c8d0c0f101e6467e6528ff91b05456e8c586512326024421d83ad20ae078c042805d22b603228cec05d21ba36d28cdd18b22b13fce8c9918b19823fcc87d9158998302440ae86510ca603a407880eb01e6330414d802301ce11fc6c182b519613fce8c58381227e464c82b81e3010a017406486ab0f7a1a843358ff2a33300dc04e5197993a32ac8cac5c3212d3fce048808502ba19443298d6f052e0a6c14e8031045210e469a843d1fe600ec04e8cb4a327152c8ca91930a96462c8b05195a316152c0ae865322c20e346cd5193a19a366a8c8c3431a95463e039918d8cf21ba28c5c651159a0394301442788d601742134d3180ba0f9227bc05d0ca2194c52e829b1aa608a416d84f71a61431602e8479218a4342652c0f101d63292868c05d21a146262a581e3010a0174660892501d600dc8c3c4792279461606486ab0f7a1d0425251838ca2180a8c0c48b212545fe1f1807122fb13cc0ba816ca0e30174838517b804a039a8b6c2f30c11459e329808f0ca20bb414d8031091610ea558c05d0ca2194c6b28dc9011e297417680f3156144ee1658608a24f1214888c65121670bb43044ccd810a03cc0d44ab18536352c11482db1a5213de064803b2275113e33c807282bb194407080e303da057407580f3089e325c6858ff90c12459a227c15d01e603ac07180e10ca2194c0f881f3089e11448599093224e13dc6d18dcd1bce0d7489844f7a24e42cc0ae80eb01e6038c227845103e219443298ab116da13dc3358ccc89ef42cc3298ab101c2038c0ae80f3212607bc6788dd922222d9427b856b1bc216745b4511183de0384071815d01e6113c8498dd91b8a07cc8884ab1a24e0384071815d01e6113c84990b301d611440f981f103de18ac328863306ba33846d28d9b0b9e45b428b8ab11b4145b60f8815d01e6113c893835d1b3a0fec6ca512781c2038c893909303e607c48b5d0fb22b94446315863307f6145a859c15d01d603cc071844f08a207cc0f880e11b62424c8889137089e07cc07080e3224e057407580f32126444487d8d9103e236c41ae81ef21661944329854b0b9e37048b58ddd02fa080c4de516b82ba03cc0f983fb1bad113e0f981f103de057407980eb224e43ec31586510ca618cc1ed851d2212113c8ae916d06ba2db45b291770b9e45ac89451779bce13fc678516d8c6618ac1ed851d0ca2368c6708da51b3a329c27f8ff9199a2f82227d10903e607c40ae80f301d603c489a916b2252152c2278d8aa2d74524335914d99663fe46eb5149996a3fe46ec5129a26e3742227d12721f6057407580f303e633040f8913506ba07bc859810b221202fc0f690950742152c6f38cb30b9e113c8948d30a26b368c6ce8ca70a964522859d117192a3fe46744cc19ada32846b4854b1ff23592227c05d0076086c660828282bb07b407180e10ca205742278d05203a424c8b3444f82ba07b489390fb212a077407180e100ba45340f781f103e6440c85980c90d5a1efc36086e70e5a424c89a81a522d6113a89ac65122ee40748ae916d22d2042c0d5837906ba0d7c6248d9b226a458a8b6ccf122da36928bbcce31ac236548b6c10b06ba06aa8b5c1a5034e042c1ae8ce0a2d33384673842122c544563359114a2bb45e46ae51598cd635ba8abc6b5019145360ae81ed224e43ec84a81dd01c6038402e865103de07c40f98db122063644859835d01921ab43df86c10dce4424887901d2222445c8a6810b0345453689591378cd63732895c35d0b9e152c2a682810506313c1bf916aa22f33bc2a58ce6a223379c2a59054a21f37143358dc0a21733c423b8ce6a207440c16b82d921263692881d0fb1aba424c6af46938d261ba265ccd5f197142ce07180e10ca2424c82b8dc1222e453a82ac65120a936c63288d951b4640742a58d9a9b2324942a58d6c82bb07b489390fb212a077402e910922ae05746898cf922ee0b640644ccd8b9e366a657c5ff16d5113e0858cd882bb0574227910907b6449c87d862b0ca218cc0f881f3226e35746d28caf19c2147427f8d9b0b9e152c5f04cb99aba0b646d2415d889e455c88481ed224e43ec84a81dd00ba05740fd914d1aba369416c80c90d5a1efc3968caf2166366a657c1ed224e43ec84a915703ba017422791091b4a357416c80c901c60354328843b22b20eb46c8444fa2ae442488581ed224e43ec84a81dd00ba357c06486ad0f7e1b04373917703de07cc654844f195e068c8bc800f0212042c13e8cb7053a097c8468cd3054e3252657d12721f607b4881835d222132a684a8ca90356042c65c4ca9a2060d746d8444f837a07b489390fb212a455c0ee805d2212357c064917703e607bc22786af0f5e1c9435687bf0dce1b04885819d22f232a4657825f199a44ac14e827d221e) (ReplayFast.packedGroup 6 0xa7401182290592330424680f901cd330635587bd0dee0b7c17e8d7a8dbf023c16f808503c2017406486af0f5e1b7c39286ab0f7a1a540ae86510ca60f6c25a8d4b05fe096410b801300060d2414d83e900de339c06e84f3198112d6042805d01921abc3d7872502ba0e8425a8d1701ca362e2c284f307c5345e04786ab0f7a1a5402e86510ca60a6c114915f1a2d12d61d0808f00ba032435787af0e4a057432886530b860fa4279858501ca0a6c10b906a8837023c042805d0192087c0ae86510ca60b8487c82b5052e0a6c14e8023042e12d469a841b1b7134d62468c9b8202039a20dc6ad0f7e19ec35587bd0d42021402e8d25195600ec20d44b5810a017406486ad0f7e19ec35587bd0d42326c01d8d291a9632741d084b49a5301746c54c9b8d5a1efc33d86ab0f7a1a84042805d1a52326c1d08037096b12d404c4ab185be02140f0805d01921abc3d7872502ba359469b8d351ac234745584d3582ba01741d085c307d2109c2798d6909061612432c21f10ca37448328d6f011e29746ab8381227e0784042815d00ba032435586af0f7a1ebc34a87251a6a371468e9073869233c269ac3a1011e057402e86510ca60f8c03984f3006e00ec2c28cb51a6a039483950bb8d561ef434a8d6f011e29746ab815d0ca2194c88e82e122420a6c0ba8023005a0d240b58cf090cb19442488865212f0bc4304486582ba12441ab90b310ca425c85d8db91ac211ac8938dbca17711cc2368d65224e3722859c2d105b634ea432c15d09220784042805d0ca2032435787af0e4a219485d90b31ac142ee24890979a3a44446a1cd3715630d2466c486582ba12442c284f300ba21946b2912715610d5e24883038ca20b9c304421fa3160c0c10f83571a8629fc6d14d8b8b8641aa6a1cd8b010a07841ae8d429b1703ac079914c9a87379c16c8651203a370423d809100ba032435587bd0d4242ec6c59097217a375c7fc847f1a8632ca85ec6510ca6183c2ff8b82a177194480e8de71b8211ec16c805d01921aac3de86950d5e1ebc39282651bce370423d815d00ba194c6a985c311820f941f38349000a13cc6778071198305d40b84357a3160c0c6f38651043e40746e0847b012202146b68a5d1aa60b742e18cc106ae368c0f090ba99830c0c6b6821f01e233041708d8aa177194480e90971b81087e8c583031bce373410f80f101d6362c659838f1b460ad46b685cf06ba19443298de71b6336c482fc5fb170536c6328865316f933366a98de70ca2194c6e08c4f8b862df215ac2e10569087e1818dcd043e438c6d14a7f871e001a1abc15d2179087e8c583031bce11dc042805d03c20b7c06486ad0f7e1b04373821f21f635b42e7835d22560a0c00781a2843f462c1818de708ee02140f0805d05be032435687bf0dce354c10f8d6d0b9e0d7410e8282843f0c0c6a9918b1bce11dc04281e100ba0b7c064854d189e29fc6c58ccd0c1e375c10f83fd1b8108862e68fdc843f11dc04281e105be170c8358a07043e08841ab4ccd85be417a53fc08f0d5a1efc33d86ab0f7a1a84181808500ba194432982e1056a0a5c14d8cb3053a085c01b841ba332026420d84b583360052181d18b23260c0c25a8ccd14fe03ac0799081226929fe181918b232612d4666800905b2024482b81e3010a017432880c90d561abc3de87af0d421d043929171210235cc6d88a7f1b3a42ec89a4d438546350a8b8d18b20ae02140f18303232612d4666800905b2017406486af0f5e1c9435587bd0e820574171917aa1a30e3c6ce4da58122017432890c50bee3692862c09100ba19448684da5895212942b3843d07c60e6421c4ccd83c6021466682e32342333417190c4999b369416b8ccd218b19ac86250dd8966039a868cd3107ce0e642b391710871431682b82d700ba032435787af0e4a1aac3de87410d42194480e8dc51b1e29fc04886512292376485dc2a308fe350e8ba9198999b19ac0ae8ac720ae017406486af0f5e1c9435587bd0e82194480e8dc514fe376225ad193231612d46668d4301e203ac079913505ca467a6a1d18b232612d4666800901221944072843b075a0e64165901d20ae078c042805d01921aac35787bd0f5e1a5439290bb05ca465c86285c321ba350a85dd18b001201746d890bb1a7d3336048865101ca10ec1cc82cb203a415c0f1808500ba33340648da581d603cc3359148999b19ac35787af0e4a415c02e8dc50ae20f8a25ad193199a12d407880eb01e644d41c7919e896b0c0c8c58ccd00120b643289193203a415c0f1808500ba032435586af0f7a1ebc3a09189232e1c94048815d0ca215a453f8da508fe10dc21d80250732039c86884b50bfe17ec6145197800e36528c4d18b20ae02140f18303199a002416c805d01921abc3d787250d561ef43a0919302ba45ee5638da50ca2407453f915b871e36527f9c38f1a7d2b1e0488651158d36960ae8653071a3672666d18b23260c0c0f1808506ba19ac6664d91875a03ec2334ccd999a03ac0799148999b355c10e82d70ca2024482b805d01921aac35686af0f7a1efc3d786950e821b9c392827d199a363c8ce82a3075a32d422a8438999b194480e8dc50122415c0ae8a7f1bb22b1e23f810522f610ea53fc05d012219442b8856907c6128c1cc843d08710c0e7f98303094f43ec8408d5c8607)) (q (ReplayFast.packedGroup 6 0x34dc2e190b48837066c20d90fb0e85106e0cd821f09220024244848d0906106c5ac86a51ad6066c1c78ca68d4b196c32c80930882118c3524b598ca60bfc5abca0716fd1a96328865316b217fc5ab441b8336087c2348085034206743528223083635ae15a8743871e357220dc19b043e1244004848908d2328420d8c9c8d4b066c10f8491001212242348d651a96106e16e841a844700dc1d0844101361a9435187af0f7e1c943a188648337087c0ae819b01d203c407580f31aa235ac0458223073e35ec7f58565189a0d246a6439f890612346de4223843e066c07580f31ad6022c0788d5118960d74074815d00da19441ed839f0b0235ec1118ff9086e11542ca84169af701a417180e6873f087c244839e9ad73fac658422386063fac6e48dd90b9e088a6a8cfeb1b05312e7f586df99620ad46b4441f9ade0ad465a439f833603cc07580f1043e120c4928dc91b0632c415a8d6906ba173c13282238ca2194c6278d4c8337087c32886df05ae0d741118419203a12240cd841f073e362c386c65108e2425c82a439f8122194410f848908760eb480e8da918960e6421b843d083215940428d450e1a17d41818d7b043a00f402e80730d2a1a5c3de87bf0db61b9438f8259050609f41e485ad05420e7a386c651203a106482a84711b15107e0cd821f04461224328847b08da107c84b80910ca212240ae8581086e12c4228c3431a99107e0488651043e12240ae8581086e12c46ec419b843e057411184890b02161c2c284f30122194421d83ad073210dc21e901d0dbe0b5c0f0808500ba032435586af0f7a1ebc35087410e4a1aec6b58da9007a066c66983a31af6128c22882a301390e8e048865108760eb401284370cb20b8c56380e701f63fd20cdc2230122194410f848908760eb480e815d0b0210dc21e83990b0a13cc36f82d7010a078402e80c90d561ef43a086af0f5e1c946b58da9007a1ab43df867b0d42161c10e80150336128c3864223843e057411184690746107c6dc8d1d1baa3f8c6e884711aa137566738dcb8692352a20fc21f0dbe088c1d1835d08d6107c0ae84690b0216142b2815d0ca2194c6c5850304223fac4de8c4d02fa37526c5cfeb1b790e8e239846d1aa1088e36f82d703c2087c042815d00ba032435686af0f7e1ebc36086e70e5a1aec1d18d8b044636e468e848d19ce161408584f30a06058c0be8dca9b170e8c36f82d7010a078402e80c90d5e1ebc35d821f14ba311c6c58fe38ca2425a623c15d14ba1614279805d1b8a311c281810b02c605f46f04d8b843e057452e86df05ae02140f0805d01921abc3d786bb0ca2334c1a48603188d313683e8ce8988f371468e8cf094bb12342488dc487471b7c16b808503c2017406486af0f5e1c9435687bf0e5a1b9c360835d043e15940ae8a5d04463134623858509e60f8c37386c1010a004400983a3034609f41bf8fe0988f1b7c16b808503c2017406486ad0f7e1b04373872d14ba088c6268c470d5e1ebc39286ab0f7a1d0434a835d043e15942418dc920e20a0c13e82651afe42f4150860f07ca12941d18fe2988b0174112c00500e5088e1ae82d703c2021432886530a9a10842e784250506231c140843d001e086c1128223053a068c0de837f012e3f746218c4500a202da623ca5d07b61b7c16b808503c2017406486ad0f7e1b9c3608c471a96345e17f9142988f0d7416b81e1010a15342e782830502003c10e82250446068c623915094bb087c3288d1714ba374424890969a2f345c8c84d258b0e12a252ec6df05ae02140f0805d01921abc3d787250d5a1efc37386c10d561ef43a0869506ba087c0ae86510ca6108452e886507c610f420e844109e6455446382810b0a0a740698491016632d268bc6df05ae02140f0805d01921abc3d787250d5a1efc37386c10d561ef43a0835d043e108452e815d00ba21941f1841d09e60a0c2c2821d0922355a52ec15d00ba362c492c48309223762432c05d07c6448c25146df83c2087c04286510ca61b7c20c8091203a122421b843b087a00c41d68865124a459c14d829905c20a7452e90551af636a4238803d08a241a468b4a5d88f611b46da9149233a00f487a809c924b0244328848902ba160421b8419124a11b42588d6890cb0574244858509e60244328843b075a0e640128031203a0e0402e865310ca29748b3829b227e0b8406486ab0d5e1ef43d786950e4a46746b58d251a8935ae02e83e290cb1224048865108760e6420c805d124a330439287af0d5e032416591811abd1b7e10f88650dbe11c423b8d519fd6372236fc86505be078410f808502ba017406486ab0d5e1ef43d787410e4a1aec36f90fb1aca35446b08d1d091a33642c2810b09e6140c0b1817d1ad5354687d805d0742330424182651ad2356c30784a922460f8a660c15d00ba362a36fc86505be078410f8ab108361b7c10f81e105be021402e80c90d5e1ebc35d8cc119a7057402e8d451a3a123466b8585021613cc281816302fa3542660c08f05be017406486ab0f7a1bdc1c0815d0ca2194c66080dd1a4a34748838cd321c741ec14c4cd38d561ef434a805d04520d248af8cd29a4b023c35587bd0dee1a540ae86510ca635ec68b829d053200b41148d2506924484671906582ea05aa68bc2df05f93306047815d0cb2194432982970536) (q (ReplayFast.packedGroup 6 0x1efc34a872d188a1a92654c65108de11ac85544f7874a0e8c181913f221e02140f0805d01921ab43df86c10d561ef434a81e10336021402e8ca909ee0d740d5800100e513de328901d0d5a1efc396819b010a42ec3358cb2874f017406486ab0f7a1a54039800320d50e961d1819b010a017432880d901ca11a427b8da3189236540f1901d091e366c89f800901921aac35687bd0f7e1a84360872d0d4a001400883a5074e06ac0d283791a6235741af8fdc9a63194432982b5052e329c14e844101391a968b184231aba110415a8ca689ef11a41d1819b010a01740f086a5227e032427b910e996737346b68423056a110465944f78ca2407435687bf0e5a32a4698866b03c211a407280d90336021427b4d318d5a1efc39686c103c211a406980d90336021482a90bb08460d7421e843f0882069c6da8cb5037a014c05844f789ee37348b18d6c99531aac3de869518891a960f0846901ca036404286510ca6122c2478db91a8a0b6c06486ab0d5a1ef43df86a10d821b9c39684b5084600142108d61056a0a5c655829d013912d616d80d301b2021421e843f088236a465582b500a6358489680b28747066c042805d0ca211b41d18303227e12d46d18d3f0012078c2e180c9181e1aac35785f90f7a1ebc3a08725095215ac20d44b587460c0c89f846d033602140ca815d00ba19440f080c90d5a1abc3df87af0d821c9420d84f3020212d4048843b004a00bc07382e102e632a225ac6af0f5e1c9435687bf0e5a0f6c236819b010a12d469886a505fe170c2118c9da2c61104503cd37056a3272352c46d033612d435687bf0e5a02146f38dd109ea108c6f0843f081236d225ac3a12251106e1ed83e307ce0e641d08d2505fe37421d1c46d0336021402e86510746368c69f81e3043e002489f85c30192303c35586af0bf21ef43d787410e4a12a42b583e687e7329c15a8d5c874711b41ed8495010a057402e81e1043e44fc24980c90d561abc3de87af0d2a1c941f984f308360e8c0ba818900e2001401c8d31199e170c65d441b810a078402e80c90d5a1efc36080e501b2066c0ca86510ca632a48bb84f7053613fc10b8d2919ad0fce35787af0e4a1ab43df86c10d561ef43a0869503c2034c06c846d033602140ae805d0ca20f8c1cc8005002210e403881a5087a05d40de84a30b0e08521d1c0df02e1087e0728acc8337087c0cd83a301e203cc219838f1aa10e8e1d190810d490e8e1f983a3083617d4003441b8836087c0cd8d6a87470fcc2fa83a3033619446ca8a07203a43aa1f9c3f30336002425a86a5843e066c219841b87e6066c3528fe3001211c46c590811ae60b4c20d4d8b8d4a0b8c1c7819b07e61a947f1800908e2440c20d4a7f8a7a1462352c19b0d4a00242388a7f140d2d663a084a8940f44fc20d47439b2a34742818ce11b42042c0ef817d0d6b032484f81628d4b0fcc328913b03360fcc1d18651096a365420d901d08d6366a25ac65122d9106e1d1821f02ba0fcc2c2819b010a01746ca8d1d0a0633846d081df02fa42121d1c41b0746066c10f84b5000e10ca2fec4b1086d12d620d83f30969089606486ab0d5e1ef43d786950e4a08941f144b58336087c84982f308673fac6ce441b8746087c0ae83f30b02161c2c284f30336021402e846d083643ec7f18009210235746b982d90c1e12a43a287470f5e1c5c39286b507ce03240d090bc883711b41d1821f02ba0fcc2c085870b0a13cc0cd808500ba460c00487430836068406484b50865106e5ac8a068747087c0cd8d6b0836057410f83f30b020e8c0cd86a5033601741f9821f02ba161427985810b0e106c1719093001211b404286510ca60e841f187210e4a1ef43d787410d5e12a4251841d0bfa03240d088c7020235ea20dc19b043e106c6b5cfeb21a1129e23d83db02ba1614279805d094e0e641d08d2505fe0f9a692c6511983024421d4b57a0a6039a253c47b1981106e0cd83f30606002420d85c31fe5106e02e83f3043e05742c284f30b02161c0cd83030012106c219847b010a129c503c47b140e0f9c7f884a8886711ec1ed86510d561abc3de87af0e821c9425183e307ce10f41cc843305fd106e0cd83f30606002423d821f02ba16042c3858509e6021402e83a107c61c8439287bd0f5e1d0435784a90836129e0d080c905ba3fca20dc5fb16ad0fce0cd821f091a12441f98d95000e066c10f848d22b60fce0cd821f0922120c1f98d9d000e066c10f848321a20fce0cd821f0922002424485650ca2194c20d84a707e642046cd8c491ae6173c3078b8306b2430a1f9c21f0922120c253819b0012106c16c8489091a11a4042819500ba194432983f30b9e12d406481a11b610fce0ae805d1afe0bfc1f944b58d5e1ebc39286ab0f7a1d0402e83a1084e0f8c2e184f31a7615ec3078d24894f066c10f84890d4a12d40cd821f09220024253841a896b087c244819b096a1a961c78d9a896b11a4042819b043e1244004841b05b201740d080c90d5e1ebc39286ab0f7a1d041d0842707c613cc2bd85870bf612a2253c6510ca6173c82f8b7c8837066c253821f0922120c20d819b00121224246846901ca03640ca86510ca61a9414b829d096a06845ab8b598b8642f469d4b578ca62d5a25ac743010a017425a909d1afd1d0e16982dd1a751a9602e806d1ab6) (ReplayFast.packedGroup 6 0x1a2404f80df0ca603640ae81bb005a039412e409f8ca6039432880d902ba06ec016829b20c60044062809f09120304624c1e519e2339c0cdc5cf19b103066af8011018a066c64d80c10b8641ca0cdc0f308d2066c6ea46a18692339a04fd0630c560f6c32980e50ca203640ae81bb005a0a6c6af802f20b606f4079849508d20044062805d0c660e7c249851d087210f46548c4922ba021c06486ab0f7a1a843a084a50946161c20d8279013e32ac2fb8cafa0f232d2655c56b17bd32a66a9834919dd31266af80f30022031402e8c491936021c06486ab0d5e1ef43d787410e4a369464eccf10692355a64dcd6f0b8634da624cd5f01e601748ac808718911a2600880c51a261a2487d8c9a8d13004468982df01e611a40628cf50b861a2464dd0ad1897122462546898022017415a8689192d31460088c4d9a26312e3358d109893032435586af0f7a1ebc3a087252189311e0dd802d04b9303e27f916e96d70b6c69b4b57811a06ec0108c9a959b00440ae80eb01e632c483c8d0a956313fc8b78cc8940f00e48b9492787c6248680b869489ef121418143a580220574328865319fe357404683a4884f0b9c56643f38022057432886531a0a35841d2d08f03750e7e0f281e919de418c688419b80ba022434684268023057400880e901e203cc0cd839f194a360c045800705e612145ab439f871e066e00880f301e2311c1f98265073e05740cd801101e203ac0798c47074a03a432884f7194e00240458ff91b36173c49386df0902248236fcd3f001219446ca85c3181d13de0cd839f06ba311c329865116da2dac2ff841f8686355a1cfc01101e203cc623839f07e73544558439f802203ac0798c4718960fcc8b5801101d6281c0798c4b188e107c0ae819b073e1b7c887806b09ed248618480e68dbf170c49084f6873f066c00880f101d603cc62383a509020e7c88743a58ca2194c6c18d9d1bb20e9436f4c47988e121418190da988f004407980f11b060994228c4511b39311632890aa802300446228007188a057432982f3071903060608d56988b004486d4be18c1e0c125acc05d20c118160728604956335cc432d10d1b1d1a962c28a7f0b0117f632886531b8235b46f3901d06ba44c46e644a7980215ac5f0441b8ca62da42b58b64874b0d746578b6c80230994008421f83c2078c6d14011871e004205cc30b052d00460cd865101720044234830321d60e948a04011802202e410f84331b45087e00880b91b3a0414624819b010a057402e86510ca6078c10f8303227e002406486ad0f7e1cb41d28d9500d640746cd841b01ce0b8489c8d5c88371944047912f12550e960048d3f073f1944432421f802202e46ce8d3f010a017423f8481090a366c6ca913f00120e842e190b0817300440ae8651043e11a41cf830308360e9480e8d1d2216419c1a480b8874b11a40ae85810ca2432c1d28dbc883711a40ae85810ca20f6c23d90cb1bb20e9604885fc873f19441cf90571bce11ec23b914f221d0e7e2348302843f0784008808500ba087c1cf8303227e032435787af0e4a1aec1d284a719a6087c008839f03c2021402e815d060644fc06486af0f5e1c9435d83a5094e15941a48feb18990e960ae858509e6017420d8c46873f066c3288483124a0e7c4328d4c843f087c18186a503c2021402e8011043e0c0c89f80c90336194432983a507b640745588b5906ba44545b64b5980d6057427bc66b1bae35b408284f695630784042805d01921ab43df872d0dce1b040cd86531bb242ec82a810506ba087421084231172069c13e843d012e06f414e80b519690e9689f819b0ca2443c1d288658b86303c2fc8c10874b1ab43df86e70d8207840cd80850ca6314485d835d043a069c0d5827d16d6043c086837f0b823f7210fc011043e44fc1d2910f09021d0e6eb866b1bb10e961d286a59aa619ac6ab43a58336194c1d285c307062daa1d2c1e1010a017406486ad0f7e1b9c360819b0ca2194c6f38c511bb242ec23f916106ba08745b681a7035609f41d1c5d1021e04348a84071831a05c2008c3a5002234fc1d1819b010a057402e86a50b0a160418184f30b0e44fc00487430ca201c42e18721181e1ef42fc8b588d4b066c042848d092212246ca80091b36170c1d084270d4a1c8c3df872c802300441d2c46908da11c4235830320a900460f083a3033602140ae805d0ca200442c284f3060644fc06486ad0d5e1efc3d786c10dce1cb439286bb00e20e946238cd300d6407468e834922d22ac408084f7811e0b8407343a582ba16142798303010a078402e80c90d5e1ebc39280710d5a1efc39686ab0f7a1d0434a85810b0e19446e284a3087a0e946dc84b5812210da1d2c19b010a3114220916319560ad46b0407180ba106a008c1e10746066c042805d091a1244244913f01921aac35686af0f7a1efc3d787410e5a1c940088d451a96355c1d08c9d10c9004604281e100ba032435687bf0e5a1b9c35587bd0d2a1244246848901be066c0088db9096a31142114011810a078402e80c90d5e1ebc39286ad0f7e1b0435587bd0d2a066c0ae8653074a0d740d58b6b020e0044000810b0b860f8c038917d19e10e9604281e100ba03248ca90ba8747066c042805d0ca20e8c1d28ca909ee368c6ca81e3203a366c181913f0012032435586ad0f7a))))) (q (q (q (ReplayFast.packedGroup 6 0x440ae805d19fa334484a8d1301e211ec06486af0f5e1c941118d2507320f8c27984ff0b0a344217fc01102ba01748318cfd212a344c078847b01921aac35787bd0f5e1a5439282231a4a00bc1cc83ad1a0200f48bf42238022312c689409f89163f8a005c651042e4074008815d00ba002c05e80c7073e12242c28d2514ba13cc1cc83ad20c63404682803d124e01ca005c651042e4074008800b1a0a35148318cb28017030410b82230ca202440ae8653001606ec017843b013e11fc2448742801742cc1118419002201746898cfd19ea259423d80f1074e35dc0058258844719442458602842f0044062918b05fe43ec10b90631892462c17f90fb042e194c046815d0376044c06086ad20c6357c111805d084e339c6638d65007205dc0438457019211a438690571b923fac6e6445780ba2312213d18b05fe43ec10b8653011a05740dd811301821ab48318d5f00ba022421386a50191109e00880c521f6066c02e86ab0f7a1a5421385cf140e32f2213c6ab0f7a1a5402e8a07199d0bfe111918b018200440ae865b0cb2194c89f82ff011a418c82d81bb0226109c0f2839f19ba33c46718ce7091a16142c08feb20f2140c1048ce908c63254676860f088243b44e344278182462c111913f05fe418c6ea918b227e030411182ff084e115c352c47508ee41ba22bd0e10d5a418c22b80891599115e66e83491a75109e8318c4719390bfe008815d1a26085c67e8d091a0a33d4044847705fe07941cf8d1d19a10bfe078801100ba032435587bd0d2a1bdc17f83f38692334217fc0f1011e194432982ff005a438a17fc06b011e004402e82ff224201bc6798035007a08a401983ab1a010bfe0ae806b20c9088e8c580c10022031417f90fb042e418c3568c49042e194c046815d0376044c8318d5f07b6432c02e83f30446326c6b2422382ba418c1ed862b0c661a946af805d0112032435587bd0d2a004406290630ca602340ae81bb0226416c0de8483124a1b8411185cf195d0fce10b8653011a05740dd8113020e418c1ed90cb0022031402e83f30112032435787af0d76066c21385cf22ee45bc667442780ba32f46078d6c8337066c67843f380ba35946738cc71b9a021c0bb84ff0d690bfe1ed918b00222b1c83182ff073e297404f892485ff462c5638653011a05740dd802d0c56418c1ed863307e61a948c5913f01822b1c04690630d5a194c0ae81bb005a041c08983f307b6432c02e82ff01921abc3d786bb08ae462c060913f158e418c17f86ad07b6432c213910721c22b3614e8b5885ff18cc31583db0a3a02246e88ce71b9a0bfc27f8912884f2b1c04690630d5a194c0ae81bb005a0fcc1ed90cb00ba109c8bc8ae3010e345a1f9c6510ca603941f94ac78022435a52ec01102ba18ac31986a5073d1ab60ae90791949109e1d08473011242cc329808d02ba06ec089810720c6017406486ab0d5a1abc3de87bf0f5e1a5433d86bb084e297422bccd71976115c8b74a5d8ca602340ae81bb0226041c831805d043a005401c8349196d109e329808d02ba06ec0899063197a33642138d368e4f44648a28d5a8dc32b3402e8cbd140e3362213c1770185030600880c502ba01743288653084e030467f874b001202340dd90cf005e044c66181770dc2021c16c85cf1b3610ec234847f09122b346d181e7210d1b8606083a505c23572060c42702ba196c32c865101821b8487d82e3158e297410b8495012210dc21d8d911af51b86060801102ba194432986e10e4e024480e843b1a0a00bc0dd47278dc2109c0608011018a05743939063158e0b8464e8cab188e3592622c66b1889311e8318011018a173c6a14b57a0f23282393c01102ba19443298d05042e01ac04782e1052e0c3407346e1884e44fc060801102ba0174328865316ae16142798c470832024421d8031005e0e648228d1319ea259423d83e90e4e1db437090e9002201742038cf8988f03040ae8b570b0a13cc2c083db084e44fc3158633188e418c53f4c4787b6432c008805d1a2633d468482170b860e8487c83e919e61c9c10c913296af109c060801102ba19445ab8091087600bc8228c4c96af109c0608011018a05746288ac705c245e488a8ae3a0c63272563c65316ad085e00891648183030410b80e501be109c87d8a5d0ca603640ae8c4694bb0044062815d1a16344c56390ac842f0044060892501ca0364213815d0ca2194c10b8a5d20c606ec016829b196240745638dbc94bb342c2408d04924b039406c8011018a05743288653090624942448d0b1b9206ec2e7802d053635a210bc427018203940ae8217158e1d0a10bc011073e109c89f80e501b205743288653042e418c0dd802d07e70a6c658421788d2039406c8011018a19443298d1319ea34248568089056a0a6c64b821701d634a2060c0e501be0364213801102ba194c06083f3073e297487d8d5f188e2b8a52ec01101820fcc1cf8427227e32d21f9c0e501be036400880c502ba297469a848907e6173c6dc4cb581ca03640ae86510ca62b8c83181bb005a0a6c658901d1a8a32ce1a48ce2996300440628d43193a32ae2e78dd495c703cc23480e501b20044062805d0ca2194c6828d13203a42b468490f9056a0a5c0448cf3192e0a74064803b08822b8c04e4c9b99ce331c344c087007205dc84340c1884e) (ReplayFast.packedGroup 6 0x1b6c00a81a3034a101c2d784c506be0d647ee41dd810a3df47cb81dd01ea104c7d941dd87e2046c01684371b320ce402581dd053a0a7c181c2511e89077610e82cf04ed01be0d3830300de0fcc210843705a2021c0ee8eb91e3a38547418039043a03c415183ff04fd077621b82d103c20d741a181dc850337f40df8df683bb021c7458ebd054604240df828103ba068a21bc1ef00ce0624431406f87e601bc21044338b6200ca210c3431ea9107e078805d0d2501be1a1806e883703c406143ff80c2463a037c0f9010e0b4418181a71c4a3c7402e80f103c20d741ff817503123af401c810900de1a543de86bf0dca068c0de827c87ff07bc033816b02223af401c810700360d740f080f100ba35240438337037a068c22786c2866f03e404580b1015e0cdc10a430386060fce1a18f5687e3019c0f7818b02d50c0e0d3834306050e9e02580f701162a0405883a58be20b0a1d1c2a304ed0e7e1368f1a842f021c0f0835d042e068a181c2d11eaa3c740f0835d06050d5e37c86e68607021c03381ef031605ac01680270036041c08d81111d7a0c0c74580ed054600fc0df905d05010c0e07f8d4906063fec54080b1066f19d47eb4303810e35240de81a30d8a1e6c37582830502086c14e90911e750bfe7b483ff1ecd0bee07a84131f110ad62cb900080ef03c403b427d810e022c141828104360a7417d8f3a84c707cc2ca8214843f01ac1f842178506077686c86c4834f05dc0d341bb8cc20e5a0d3cf5d03370d1c780417786860d1477440c58e2e1cca05cc7bd0d7d002632b83970012065405c833704c602e487d8009001631f463580c50b9e32320aec02f07b103161718069011a1944329860d04ba038c01681ba817300240ca80c501721d2a062d06304de0312004d0db04ca0022086c1ef01cd032601883d8813f1a1414140718d620322004d0db001201c488f8cfe80e301c40058c730806027a038c09f001601c42018c7c80e300240f9817702ba027c1ed800903ba038406a86510ca6043487c82b5052e0a7403883ff001632343358c8880e30214201807082bb4424004409f8012027c0f7815c81730d1c69f409f8012038c181819b001207cc0bb800901c60c0c07080d50ca2194c04f80b922b9066e6a58dd10d4207f489b417783de0022038c00b191a11dc633806100e10416082810f8906039a004c0090ca6194404782e1017101c60058c671902318c62a82db008211040778011a1fe0272004c6510ca60044038916503c2077c10f8d9b1a7e35740048ce11a3a173c6ca86df0b8606845be407180e233fc1ab839e80e30d5c10f4011802201c4087800b080631ca087c3430335043608685fd0cd6107a038c01102ba00446ea8071021e4594008835d02ee066e1a28cd682ef1944329834919c633c40cd8c4e818b002c633834918b5027e1ae862b0c661474062854b013e379a038c01100e1043e008810f19fe0fcc67a410f85ce004432880712132043c0aecd3f068e3382087c6330c560d5c28e835d018a445c0868dca818b194c5b280c5042226d40af834319ad043688b854b0692354a062c41b195101c66a18d5c802300448b28011018a09bc038409f8b9e3332038c00b0ca2194c6338c7318fa32341ae85cf16da3fb468e8c4f18f10046181800b002209bc62f4011892201c40088da30686354a038d1911b3500462478491018a027c84a862b0c6600443df87230ed201c408684150a2504360c580c180ce05c2038c54b091e361c248846909ee019c005865b0cae194c6398c7906ba0e840608b690aea16842798070818315ac1f140118a96123c248846901b2040427b872d02ba00446ce8d950742108c21e8441194e012c060401188d212440ae872d0dce1b042a5810109ee1944329835d084211440088b6d0356069c211829d0ba2043c08681bd06fe11045408c431fb9057637386c10a96002c6338c73188208741ae8283002206ac1d181a6818b002c1378c6a81830c2c059409f813e0b5c16a8d3e813f2dac6ae401184fa003c10e81ab1a96152c6a9400b80164334803800b8022057402e86510ca603040058cff1ae61d2c046906303761ab4016802f020e044c04f8d9b203a10ec21c8d9501ca11a4245847f091210f41d2829b197200246d1808703ce115c064409f8022002c3a58cff0ca602340ae81bb0226330c0bb80c10d5a433c0628089013e34fc87d8d5d0e4e173c00482170446079c6d184911fc5088e02e9086842f11a47f1409f81120044005874b19fe194c046815d0376044c661817720b606f406086ad219e030c34b87bf0d46027c0f38da3086641e465384410135027e060800b1ae600443a58cff0ca602340ae81bb0226330c0bb86ad01861a543de86b90d560b3c044810700ba03240b1846908ea13cc2c28da280170304008815d00ba194410b8091203a002c03490fb0e4e027c11180bd018e0e7c24485850b02349421b8a5d09e60e6421e906319fa3414689859707c6342c3908fef084d088e328901d01221064008815d0ca6088c82a8d05037600bc21d84891889088e328809102ba017432982ff044606ec356802f020e044c21d843908d211fc244843d10ca0e9c22b80c9010e020c5ab445780ba1aac35787bd0f5e1d0435d842719d22ac46eb44278c1e12921d3c05d1ade33c43448cce8447)) (q (ReplayFast.packedGroup 6 0x1bc3bc8dfd0eaa386c1a38e0d0efe0a743c9c05101f202bc0f882070f1b1e2c0b547818bda19a23bcc781053a36ac10387788f13402c2de4779853e012c07c829d016636ac0eb878904da1de23c5c02d02360ce412847798ef2105420684131e9a13c422e84db0bda27523c4c26d1d751e1617980e68f0307743bfc21d01851de6136840d1e8d1dde817854e8edb086c01d827f231a446a38cc2a3059a021c38c800304ed1dae2f782c48ed3010410d80991a3e09fa2b7c29d037a36aa1ffc087053e15ba0eec1dd07fd1d960c0911a87ff3a2c1ff8e25006e03b415182cd0ebb0bf438d86fa8eb7040c10a43ff87fe03b415180870adf086c13b43b18d3a426c2b743af87620ebc31e456f81f2081c3ad42ff83c61b820eec1dd1c4a03c403781f11a96352417f8f3b0ade3af40e9872d0eba1caa2b7cf3b01e200e40c0911b0ade081c3aec69d2136014407c82cd0eb741ec057456f807203c40c0911b0d3a426c34b827b021201440f88d4b1a920b3419b81bd025e0c942b78ee902d600b402882fd053a09422b7c039030203c488d869704f60424097832d02621a5405c908900ba351c166808703be058c37081a5097a15bc7f042ff81e2352c6a482cd00760a7c10d875504fe3af4374872d0cf205d488d41dd80de352c6a481f1080e3af417f81d70eaa3cec3ac8ee903ba03d42098f688eb3012c1f8802d02360ce412882bf0db11d56166829f008a08fa17fcd4b1a9207c402580f91b560cdc058829d031617c477482ff01ea3da43a7c4590db30e4c334423f84360cbc13f823f0db21ba2037c00900dd1d2e0df87268e8f1a1c3a1c6d10b151cf616780ed00820aac38c473b8d7e1a1a39bcf8707fa3e22396c04f0e591cce0788d630836446c75f80350e5b074c19b472b82ea451a393c109042d1c9661c83e48e433afc79e833d065e10542068f8b09e23e0c0c2871f89b6268238dc67900e501de02e8076835302140d44277859a09da38cc083214d004604180108e2f0184835471580c635da10bc2d7042d1c3604390f28e1703cc2514709810643da383c65320411b7616a86dc80e70174039407580ba01d22dec6430b79068e04281a2813b020c04e427f810e09fa0d2c085034906ae04281aa87cb018c1f2409981060262212c08908490f8e03183e287d3018c1f443e780c60f9a12cc06104b1058e02f816288470224211409b8106026a37ec49b088d0cce323833289c7191427144e18c8a138226fc64509bd0a0e04382828853022421444dd8c8a13722dfc6430b7d16e632185b88b77190c2dd46f98f6e1d7237bc7b70f111bd63db87548dd71edc3bf46858f8a1a12373c7c50e6d1b363e286cc8c571ebc31546e58f5e1d6236cc7af0db11b863de914a8bfb1ef42fe46df8f7a1caa36dc7190e291b5e38c87068dab1c6437a46d38e321b4a0f5c77903d51b463bc87768d8b1de43b246c18ef21d3a35fc7790e791aee3bc86d087531e941d446b98f4a1e4a35bc7a50f151ac63d2873a8d5f1e943c046778fa219da356c7d10f191aae3e887848d4b1c5c3a346a38eda1c2a350c79b0ed51a4e3cd875a8d1f1e6c384460d8f7e1832345c7bf0e3d1a263df86d68cab1f3432a46878f961952342c7c30ca91a0e3e086548cff1f2432a467b8f8e195230fc7ad0c3d19de3d3861e87531c6c1d441eb8daa07aa00ac68b0029196634380148c671a0c00a462b8cfe0052306c67b002917f633b80148bd7023c3474435812210d205bc08b016d02ce04580b28677192c19d4439812210e22f2c6510bc90976034825c8537023c14d4293811e0a4a14ac08f05290a5e04782968533023c14c436f8ca60dba275c64909d517a632885e882d7019c0b5417380ce05ca058c08b016102be04580ae816b022c05a416f80ce05ba0b6c06702d913c632484f089db192427644e98c9213a2277c64909dd179e32885e68bc719442f544f78ca2178a19cc64b06710cf6325833c86e3194c1b8436d8ca60db208fc08d023d06d604681b4836702340d941b9811a06e222bc64b202511460348fc8889f002c642443b801631f2210c00b18dd101e02581d3031e0cda0eec06f1e3a077407b8f5505fe0a741038a8085ff07c407b808b03be017c7ab82cd010e0bfc83041dd83e2012c07b808b1eae3d546a48337037a077414f83ff84da3cea1d3c2f320ed0bfe032846901ce0bcc7b7847108f60bfa0eec065059a021c0bc81f10216077c02f82fd20c21bec37e84690f5e1db407386bb0d8e0bcc0b181a51ede13cc2b790a91eda3da42cb8ffe81870b34043827680df069c03780c31eb905c602580f715020e9c124815081873df410e8f29010a3e5c16784371d8e030c74e80ed054600fc0df90c081873ca421b8ec702123df410e80851f2e0b3c0308d97011603e40ee8e3501e200e40b8817501861a5434b87bd0f7e19dc36d86e50d6e0054203827f0b5e0d0414e829f05423d1402880af07e706f4181c131030713047ee4171886e3b1c79481dd1c6a00e47cb80f1021207bc7be821d010a0b3c6cc806702d605c4016801b066e06f41f981e31f6e141c7da818301861a5434b87bd0f7e1b9435b827f025e0a7414f832506050fce01c80f1010a0b3c03083f303063ed428485071f62461c7db43f3807203c4084821d010a0b3c0308d9701861a543de86770d7e) (q (ReplayFast.packedGroup 6 0x65c7cf8f9b0dda0e6c32c413384fe0a9c09941d788da11bc7cf85111f49060e16a84371d8606fc1ff813384da3d02061c06d1eae0d1c77c80c300dd04be022832f025d030e0c5804b1afe35f40f8833703ae101c76183f10eb2046c7a0833b065e10542068fa309e21c7c7cd406d80de077403082cf00da358c6b28f23010a030c0ba81331c5e03c40c3817b03023e2c7798ebf03e21cb40888e9302da441401b85091f1a3e1c0f191868267060c77984371d7e0614099418382fe04ce20a8f8a818f0e8c1b040c380da030c07882fb1c5d030e03781f103ba01b47918085018638bc1a38ef302663a4c01b911b0d2a1a5c80b907504f607ac06381e31f1a060c0c681891f163afc08481bf0262136c7c182cf07ee3e1c1d8825900260f921d8c3b11f1e0e7e248827683070d1c7798183003605aa0c1c2cf068e060c77941eb9c5e00dc88d869704f619f434a80b9059e0d1c779808500c20e0437081eb031a06247c58ebf021206fc0d281a3025e04c404d84bf06ea0c9c26d83610e221c4c35886c5088e11bc2a741eb80c20b3c0428e2f006e446c34a86e108d20d1c77981f103d605b4017821f1f0e11b423c8f89056a3e320f5c1eb1f1a11bc23c873683d711a42888f8708f609dc7c741839c5e00dc88d869d21361a5c13d816b086e041c75f81bf030504ce03681dd059e3c8c0618e2f068e3bcc037813303d60e7a1d8c06104aa170c3068f87073212341f943a98752187a1cfc1f1059e38bc1a38ef3026635946b187330e5a0cdc34b869d1d7e06f413d909b021200e40c1c12f065e060c79e424185e640120c1c32520f6060a099c08500c200d4027805100a6446c75f8f3d1f061a5c0848219065e09ec344860d02660f0412041eb83123afc1d8841a818701b406181dd03d610dc1a38ef283d709b47918e931d7e06fc39e8f3c818701bc0ee806d03e2358c6b2840700960d1c779818b066e075c3ac872080db077410e806d054603b4061406d80de01b474181eb02ea341c68481f10e5a3ae40c081851c2a105479841eb83ba01b47418d071a1201bc0f886a900da3a0c0ee806f073e385421d8f1b00a2107c06380bd01f207c410e82cf07023ae420d86950d3e2a6c352827f05060d1c1a0829d05423b5c1b180af01661c4c21e81eb0e9e3cbc3c6818d1e621624251474f83ae341c68487c8873f07c46838d09080e0e7a20fc1f11a0e342420f86a98e5a06241a38ed6883f107c07a80f11e5e104c70a441f9d7203e40f8808b010e0b3c030839f1c2a106c34a86e108d20d1c76b806701ce0bcc799847108f63cbc1fe8f2c873f3ae43aa839e87ff0a9c3b441dd9e3a07747aa4303860611b40358f9e83b303f40ec845901610e8e3008682860711bc18181ff1f490c0e2348471057f039c1798fa684ef0bcc305417182720914019406d80da05c40ee8277043a0afc21b87bc84ef01b40b880f103ba087403082cd010e09dc0ba83a305420a8c6568e5d0f7a042401c841b0d2a1a5c33c9075153617f413d90c7050616bc1a083ff1d4e0c0c1ee83fd1d490ffe2d78109195a0b3404383ff060742fc0cc830287ff0e6423483dd08de3a9475483f38a22087a1d1c175083d09de0b8806d04ed0afe07882cd010e0e8a13bc06f03ba07c4078821d010e09dc3d7829d05461ef40b5801b0f15060e0b5802d04a101b60b880f103ba0874043806f00da1e940c0817501e20ffc0bd8ebb1d6607c402880f1043a021c13b829d0f1901b6036818300a203c416683b100ed060e21d81f1043a01841668087068e3b840c681891e9a0afc75d829d0542042420d80390d2a1a5c34d85fd20ea09ec34990c7068216bc0c1801b00a605cc7a384f309b604cc1a685348307349c07c83f3015d01b603681830f561a7403b418380a203e40f8841f053a02bc0de908d054208741668341218e0d1c030808700ee1a5434b827b0f1a3acc6728109007217f409885af0305107e10e82cd083e09fa036c06d04e110ee07882cd053e1db215fc0f1043a0b343b6827f1d761ba433c841a82e307740b8843b01ea03b415f443b843a021c3db8df7054609da0b8c17102ea01bc0f880f90d5203d43a7843b18f638fc3968dfd0eaa386c028833703ae0e4c3e386688e9f09b407a87c1211a074c3d646a980de07c40b8817503ba1aa421d8c7b0e5a37f43aa8e1b00a21dfc14e81791c1a07c43c646a983ba09b420a877f053a0a7c8468ebb030a3d320b8c6a901ea03b40b882bf9d4e104c6fb41718d5201bc0ee81710f360d1c70684370f2603d471f80e9040e014463d843b015e02c415f874e8f27014463d843b03e20cdc0eb83930cd20afc3c9479b8f8637f421b879a8f871d5470d417180de07c407a80e903ba012c3e181d3031e02c410a8171096204443e247c988b61b623e1c26d0f851f1e15f845b01651f161a38f128f8703d43e0c4131d961d547a547798bde0b0a354c1dd0ef21aa23dfc1fb0f4f04440b546a9843a018416680870f6e37dc15186dd04fe1ba437690a10d521e9c21b8e0d03be042c0b186b309e60f842348e3b043e0e641d58659008638da3d3cdf705021e9c6fe47b784da1eda3dec3471ce11ede10e87af810e0ffc13b82a31d091e9e01f80988ef307743d387788f5b03dc02783a501611e9e10e80870f4b423414e82768f370d1c706477983ba) (ReplayFast.packedGroup 6 0x7cc081810e813b03c4039404b809602c2036c11907e101162f884648087044c0f681cd036501060778043088a0272005c0410172002c1378e2f1aca05d40c3817b03023e2c7798ebf03de04440b6910509e614247c68f8708f2027c749803701d601cc34a901707c60e6c2048f82801702e4020819b008a085c075800b02ea01b404f8176842f066c020838f087507ae01d807283b316cc2194045808201140cd80b900da0e3c181817b086e3c0204fc101211a074c02782bd057602c40c1855f0c920f72036c38f068606047634045833602e4020804500da104c04f406d80da0e3c1c8406d80da3ae420881851e6101b60ec81bd071e087420884c50212085c0c28fb4808b0104022806d013f0e3c1818e34808b01040cd821d00c202e40ba804500da38546fe81851c82027c0de838f0835027e08082631c860e3c0f1846f013e38d20ecc26907620e3c16a841e808b0b5471f8f2f1d9609a47a5806f1d4e01141c78fb2833701b47128d4b1a9202e402081d901e603ac7b48e8b03023af4846804f057a066a0ecc0b902ea01b471281871ed605ec774804103023af408891051eda07bc0b685091ece11e478e81e309e601740f5808705ae027c8ab8013017f1ca41f1409f810e0b5c1ae809e8173010412080b9071e101a05cc241008202e405f419b83b20f7205fc38f074d02e605c844701d6090402080bf02ef0d0c1c78e9c817f01041c780bf048210dc0bb819a817f01041c780be847f00ec03a40bf8172111c07980bf01d2090402084c1098a04241a180390b5e01447a2823f053a15bc6cc800b016a116422d83dc8b5f00e41358f45047e0a74057856f837a04bc13d869700e913161a18ec689830d0c7d9444780820e3c22344a98df21d842a744478082090421dc26f0721107e1a18ec71d3a01bc7a2441b9c6a1c9c6fe40b980820e3c05c8241080f0d0c7be40b980820e3c05c43ff87460d8a1e0c48d043d0ef638183328733019c0fd80e6817302e41d382408173010408080b885f700dc222911b050343d404d419f8d3e1a94254413183fa05aa05cc28104820b5410e808700c2010417d80b903c20f0474e803722361a5434b8a9b0cfa09ec141827f0332067c1538437013617f47a28ec7087a0e6409884d3077a0afc7d743c183c2365c16a821d010e018417b80930782423476381090072446c34a869720ea2a6c2fe827b218e0a0c13f85af06be0d640cc8131098219dc377812f05610f761ca866881730104120828101720bea1d4c5ed0bd102e616a821d010e01841ff83431b2e3a7401b911b0d2a1a5c05c90750dc219f413d90c7068210dc7638109037e17f40d2809b026216bc1ee84c5077a0ea21ffc1ef00ce0b5410e80610116021c1858309211a039c23486b3217e1bb433c828322360d7401c8ec685f70b5410e83471e020d7417d8283037a1ba433c912122363b8401b8cc51ce10f0614e82bb0eda3d12140c041071e0104080824105020e9e1a18f288503090402083a7043a0a041e08e350e96101a1e0c2d507fe0f0410e8217020e0fc40bb4281812606fc20d8e3506060a0220dc3431d8e063c1a38f0103de1e9a1d3c3a7048208740368e35042e0424203c3031bf90f061348f44874f0e9c0de824105aa08740438061078238d46fb835d03c2022c141879921fa0d242348e0d021b019c08643c184820b5410e808700c2010403283b11d3a0d740f082830f3243f41a484691ce207bc0c580e706e21fc21d8c30b1b550e9e0de824100820c1c1d383431d390e9e6d58391868638d2120c041071e090213ec0eb006e446a120c06d1c4a090474580eb006e3d5478e8f5d072209f434a911a87233c741208e8b037e3af47ae8303886e05da17dc27d0d2a446c0008003042d09f61ae82d701722a6c181800f05050906020806d1eaa3c7417d81eb1c4a09f40e98ebd021200e418182410d850c0e1ae81e103450bee020806d1eaa3c740de81eb04fb38946628f3b007603ec16b835d04fa1ba4120c67900e907ae1c78f5c83bb0e2c07341d783fe09020cbc3910cd1060e0a9815b022a406a099c5390992410a061c39b07c501be01f819680db09bc020404584360b5c0848045042e15bc11f404180de01b479380c3008238cc0bd81811df210dc76140418082060c0f540419ef2060c74b8f5702ea07c407f83471df2075c7ab80850082087416a80610d661bb409941d783ba075c181802702d9060e0c18ef903f605d46be8d7f0e5a3b0c0c284151f45060e0ba8d7d1afe05e476181f10e59030e0368f271eae01bc0618e331ef20d1c77c82d5030603a407980eb1f423a5c04583fd1f3e0cdc7d385c3218e0bec3d581d30d3a3b0c01c8074866f07ec03383a685f70b5436e90c7053a1eac057869d006a01d20c1c3471df207ec033821d010a0b5403091470d2a1a5c83a8a9b0cfa09ec8638283086e3b0c08480390bfa0e640c18e97037e0ffc098809b1e82134c21e83bd1f360afe02c83d883070214030808b01f20afc7cf81830b861b847d381e304823e9215fc109010a10041fe83f71f463e847cd830309b61b840cc8130830711a423d82be818701b40c180c303d73a5c07781dd88263e820cbc2a7047d060e0368f791eae3c9c1a38ef90186060c74b404184da3d5c10e808505aa01847a08041054e0ffc201840d04fe)))) (q (q (ReplayFast.packedGroup 6 0x118a382c6af0e0931262ac85370e4d311e417819d11a1311613c83649887169c2dd4c4181ae0354048838d001124ae495884a8ff70d3c3fd48c98a5e22e625f84de911322e444487ed025a1fea444c127024a222245cc7e1104e04a441a469382be149409385012056137a1ffc41d0bb100fe06b80d5117223241ff8c41071a21446218437011a009c06a816b02ea05cc2798eb7031a0fc47958e130116023473f80eb007e446c34d868f0d260d4c09685349887067449a4c41870622e21d1c67f0d2218421b2c08f011a0d9467b83a298730c2c0dd47a38f4619fa1ffc8b907060ffa607c67f0d5e16e25b5c6b90ba92246333808f01162daa1ffc3ff119222e444886670c82022c0478c0f16d62082607c31901b2035c048808f018e212c5bec60b0bcd2db63e7866e818f0ddc063489187fe22e406a80d7071a2242495c19d12552dae18582c4912319845b583790c820c6432a86db06c606741a6889096d70e5c21b8b6984d60cf21ffc02701aa05ac1ff853f02e50ffe06a88c91172035c21b83ff10720e3406a802702e61c9c0b5838301162da41088acd1d9206fc74f4b69811a3cac1088acc87ff0354013816b042210dc46483ff11711a8e351869c87ff009c06a81730e4e2da418c819d06f219041c183fe96d320f441a852d069a209c19e824910422d961bb843a96b31b6c1b14b578ad21542566c8e90a5a2472464c02701aa081c0b548b9804e03540b588b9040e20a245cc02701aa05ac0b9853f119a190456680d901ae0354048808f011a197c33a88c9071a160430588bb0bce22e446385690bf23e547dd8f371f8619b42e8833f0a9a2bee37c87d4959b035406b838d15991a26344867a95c7116426e443b8c8210ea566c0d5004e05cc0b588cd0c820d3443f83970616084421b885511760cf41bf88bf04762b3445b852d08752b363a783bb2019031e13c80c6846b08d411b863c958f18f411b837295631d7c3b8858c9503033c25c45fd80c208642fe43e78b860f9a52ec08908ea1b82503c2db03d242fa0a1c143067926d60fb8369036525960f880e688a7156c229866892c304044aec1f301cd0ace17082b312b708a414948f780ce23da4a6c5a70b7924fe220843f1cb1249e30989258d221ee2491ce6102fa392a489c7b50aa123de035851491b3040c07c8e5e918b00dc220809a91430a8c45048c38b8639ba450c0991a3e43ba43ac6d10d0d219604782eb01cd218e2f685e48c1b183434b46b580be1ad2052c30f0be202941624357859a0bf41ab90ee84ff0b3410d829f04fd211e0fa811902e520461b485ea8fa317541c0827306d91f3636287d90f9717e433647c984f217e47c047c783aa19a23e2cfd10ce11f0e172838c8f833f3c33647bd868a3bb23dbc5a50b751ebe25e852109bd1eb62e386ab0ef51e9e2c687a58da21f623cdc24920351e6609f83388f270f34019478d828e0ce23c5c5590605056e2ac84e882ab056c00d8154839307244b0476d8bf219ba366c6cd0ee11bf62dc86e78dd61e42262c67f0d22185a22cc6c10d0d072626281c90dfa23dc22c851f12460214044855f0ab2236449f85270e3e244c3b184c90d621b9a262c1c90dfa23dc22c851f0112020c27884eb07760f4426288d90ec61ac4225445988b21da63d9864e8e4315a42c646fd88b21ecc327852d0a6224fc10888108dcf022404184ed0776112a32cc31b06e511663af80850112196422c8721127d19664ae875f0dce0724044876d127e1da447b84c509de0eec37e86588eff06dc3be85b90c3213723b6c94d0ebe1df40e4808501121da447b84c509de13ac1dd85370b72244c30c89230ae2155a3b4c75f010a022415e89228eb30c6c19d475586360ce23a7c4c909d91cde33a85a08e4f132427546c38a8213a232cc3d111b107264918659127e048c36181c90e4e211c1be83791142230c32586750ca619a42ad855908b2236447b8761097e1d3427083c312991c9e32c820d127d072649181230c820214044808303911b0e4918659127e048c32080850112020c4ae873710ea1b0c0e4c6830d0e40bc35d82bd03921c9c47b46c386fe0dec42386c311411cde333865f010a022404385ef12b617e42eb87910f2a1e3c3ab86c50f3e1cdc2a946c39246048c0a6813f11ee204429886c28e9719d432586688e7b0a341b947378aca184432784950a3e1682399c6cf09bd175e2fc85d68dbb1dc42c546598246190404280830dba23dc39985270a66244c4089009028e211c45081c306fa1962399c64f0f661b7447b86cd0246021404181c30e4f211c0a6814111420d44408472192461c7e2b48552898b021404484bb09891c463b987570c9d1b76091852d0d86248a367c6c10f76193a361c08501120af4354c4bf0ec21a263a684de8cb31b4c32a461f8492115a2d7c6ad0d0515be24a858a898b155449144c1825a072222dc5410b41116604280890ab2248c15e88f6888f0a342f2443b95f6193a219c28d06d9107e18d836c862f0c5c1b2441b84520a521d3c08901060e9a208c089010e0e42203c64f0eae1e421d8c30b072d0e9e24d84488723169c2ec43038cea19a215ec4bf0aa90aee175836921cd090604280890106070c22486b10d9d085e04484770dc1066e02980b082ef19f4391410f81e603ac0788e9881730f944908072813f) (ReplayFast.packedGroup 6 0x1dba12cc71504b11c6e532852714dd1c3616e82588ddb055c0a8856109d11b1e25180998e361d12007c3ad086900061ae82a30132068c000800f1141026636390830dda1a9c3868003013106ae2a581aa91430b3445048b381f2073c057487f899e21a61db863c90bb06240b648558a7a168447b8fd2909719fc35c85d290871ae43b1483d907a210c4bf812914b1210e092812d13a120f64d48a33024e2c5241cc7dd0fee04b43f448239072208c09488309073049c0928884906b194c334482f8b4e16e2414c1f110c9209e2b488270c32174c836866c904f15a43e687f489b3186426c85bc90030dfc40048078d7e1e0a400c097089b19fc358844c8ff7169c37e85d28feb15a42a747f18b4e1dec35685d28fdb17dc2d685d28fcb17c405682c482bb006c0ae47e1872e0bdc30946b58dd61e822bec08b011e0c2c12482c08017002c42a88cd069a0d3c43f87f1117e1ad445b857d040e20a41bf843a8d6b051c3c6833d0c7608ec103882906fe10ec806851f077613b2304c37f0d0915f629682111175031e1a28f3881033c241a18ef08017002c106808101b2035c06a808f10fa2144063855b12ea1fec1c686090f9225ba1b2c55b0ff5031e01f80d701aa022c04688e3012e0d9449a400b81020c6400580c7126a21f4045808d0afa21442b081db0282053440e834b116515f6471803f01ae0354045808d012e0d960ce8e67068a0e3473f40c78122022c2af80c712de17b41e88464818f157c49a887d06ee022c046827906ca21a40ce864710a222cc0a681da8017020443e83770632240c322800b018e15f4015896e8afb024404785ed100d1536459812d10a1031e25f893480571914628400b81b2032c25c803f010221f44a5857d12ea238c48186450122022c0158019011e023424d80c7001625641ec83c30a99031e18c80c68afb238c481802b003225d424d83d90af9031e13c80c7068a3bd22bec57d078625622bec08b011e3a8c7c282a3054e3e7412f8f488a9b0ab41a38f648a8707541ee449f8b4a190c7ee42ad855a39cc21f8e6c855b11042218f0c84eb3c1c1a38f60833339dc1a38e8c821721d42c64081807e31042a1857d0fca0204324819904ea042c3c5891c82170c641bb8641011602340ce865506ca1b6c085836305460a9c1a183451d9e3b3412f8ed284eb150c2be803f0fca0664320834f04ea2474108880084eb197c18c8377011602340ce865506ca1b6c0858363054e0e041a18345072e3b3c12f8ecc833320f41a782110fc102062a187ed0a8615f401f87e5055a153406c80d70122023c04089430332234c2f68b7c833323bc49d80d7011600ac00c8029087a025c1e183d91cda0d1c12e8e888103150c2be803f0fca0ab42a683770c82022c046808111f61fec46780970caa1b6c42e810a8103150c1bb80810c821a143d9864f0a62084440a40818a8615f43f282ad0a9a0ddc32087fb0d0a1ecc040864f0a6208443fa40818c820ddc32a86db005600643fd83d9007e022c046809702160674040410b8632399c1a283628103025c1bb86410d0a1ecc34386bf0122023c01f808b01020234497891f0786193c7488e6d089a3a8474085310a4609d4085846b093e066435a480d9f9e19ba3fdc09101161fea2a6c091011620f441a854d105e1fb442587fb8bda312a3e4c3830f911fb618c864110d115361bb86410cf61bac34386c110860f0c1a68827201a16e411d8619067a048c27042ad863200fc2a1857d0fca1904048808f0ff6156c2a68279055a20e4417841d0fda3bca156c3190c8209e41bb80c70caa0d941c086d5055a311a2a6c5430afa00fc3f287fb0ab6199c18c83770c821534048808f106a20e442584bf100d153618c83770c82022c046854d11ba24ac04b8e670caa0d145ac454d8c82035c048808b011e00a404685e90b46097400588d1012e19ec7ee880d0dd61534474891f120f0f0c2dc48d1919e3f7425f88d0901b399c1a38e7a8ff7199c18c83770c820244047883d11de247425f819d0ff6250c403c5e90b463f723fdc31906ee31123f6c345018d1f96103820d069e201a2bec543120e15f43f282070a86241c01f857d0fca0d34413814716ca147c03f81928fcb1f941a787e08fcb022c046856103b605341a7834d0fd915f63f282070ff614b42be86c110192b362b18462901b022c046834f101a076c0918acc901b158c3fa8801097e20341e184dc959b137c25f88008fcb1f9441a49078b0e150c1bb86410caa1a1436d87b3120e193c566819d2171241e01f854318aa19041bb834f0d063f3c32a86db06320e0c1b1819d1002317c872890698bf161c06c80d50122023c29d8581200619bc2fa85e298b7182c2f14c558c820ddc32a86db037a314449590b898a30c64434c383018d21760ce88e8855b06ec04b82f7055920862a284ea8fcb14b45b2457d86ee190434345438a8621742be88210fca21bc1bc88618a5a10ea3f2c34f04221f922bec34f040e1f922a1c03f0a860d3c3f2454398a2022c0468543104205040ed454386f2190432a8869033a0de4628831901b2035404686d30db60d8c62a8c5b0a8614ec43788610afa159c1a28eda98b702341a28ed898ab3154108886e98ab147c29388610e4e048c0e24c5190d219042b08821189f0de4626c19d0caa1b6c85c4c4b8962)) (q (ReplayFast.packedGroup 6 0x2d02503caf306f228ba4c1cdaf0b7924a658889291631259e2fd904892a707d44a7c119036925162d78b3692830e0449dc19506dd24e62d28c0e8d531aa446d492d8bf619b2494cb1b0b5e2c4a48dc5710afd23f60af808091f317e42ff8c2491e715a42b58bac91db15a460848dd8bf217fc5a648db897e1fd246bc4bf0fea14b4816864e915715c45f4488f8bfe31aa443cc2b0ad2305a43cc0f5230921ce29684e2862f0dd418b486d861e0b22433c5f918d521767e7883290b717e482448578d721f5c3374849951204b45ed48418c82191458e48338bf619ba413c1ed01cd20961ba837d147d207e1a68c2a901728dc1bc8afc8dcf1b9c2dd480586160b22117c22f05d20a6a3fcc52713951f7e1a689848ecb0f4c233473f95ee0de4519473b8a5a148459547358da21e52363c52d0a5e26c2168c0f30d8d0006168800082e309340b8468d88f21a3238cc0f517c11bbe0308a068dab03b438c46b186f240f2349c0390ec9175e2f78c5e8b5f17e441341ab83c606aa1f3c47b07cd15fe25e869285f703bc17d45578ab21b0a157cc49127509062b188dc838707bc42e40258ca2037401280df1982401c00440b5838602d44a985570bde21e411e8083010e21e41bd82af0daa191c32a41c38aae02d412081c28657170c05c41c392ce0cac044808312a610443ca86bf089611241e1849511fa15fc4a281c30ad224b22bfc6670cbe116a26cc2ed01cd090605a85650387259c042808912a610443ca86c50aa624b205ac557010a02242d781c30aca02d4120855312510e9e24d858a848316bc195808501061d8c3b386b10da60e9c2eb820d0482071c42440b58386155c05a85ef0aca0214044837b09b21cd4817855310cd151e1c0867089b316bc37785ef06560224041844b09b20f0c42d40b58aae191c39d85570b5e0cac1d385d7041a155c19581c30106022422585af074e175c26c82110bde10f40aa8213016a151c41e83c3106604943fc44d98112020c195844b077616bc1d385d70bde199c04280870a8213c40ad81f3211a318c74185df1cf9070e2ab85af0386175c2d7832b074e1ac439a902f010a022426c85ef0e3e24a226cc64709b20dec33f44d9810a022438f886684830df41bd88490bde207a0e1c5570b5e0cac333865f010a022404184d90b4212540818205041a0844224873f0da6090440281c310920df40e341c38112020c195849508921cfc36a86d3087a199c04280870bde02d42bf81230386210440f873986f608f4157457f810a022404184eb09e2047c2bf8e82848310f42ab84d302aa09042f780b50a8e04a409687de8a8f022404180871ca6177c72e42419092260c12044d98b5e150440284d90a8e255c1a8880a8ddf1bbc43944d98a3e0cac323808901060f0c22587390d621bac3a684e309ba1364198867e900b0214041808711f217bc42d88f306f608f415786f30d7608340e388328ddf17bc4a745d78656199c0448083010e25042f7886d12720dec11e82af0dde1bcc81786bf08960eec1e188ed0bae13a42a2894906a220122ebc085011222aa2d7c32b0cce021404480830b5e0df441287910f2a1d5c35f86c5074e112c22483bb092a215c2eb83c3110e23b444784e9115712ec2aa891a911f147c3278948910f199c32f85a1041a147c327884e90af209435c87d70bf2159433645d79082083449c45af8112021c2eb86470b5d0cae195864711ae17c42f6887312a6253c1bd85af10490cae323888710ae17bc2f8832b11b5221e3238083010e08f41bd88778de20aba42bc64710ae17b443b832b8822169c3c886b90dd619fc19585ba90a71bac2dd48258112021c2eb4557913a22ac44b86430aae1e5420888a70bde214c343820d06fe20922abc557110622ac44b86670112020c35f86c51919155e4558897111e326c44385410cce197c04280890bda410c258889d114e12ec2d084110aca1e5436285569937021404482bd0ec61ae464d808501120af43b186b10106112c1e1889c9157223c042808911561d8c38f48ab91561ac435c83a71937220c2f6889d0822229a64bc53909d132563218682991b112c042808907760f0c443854109d212ec2aa888e991314fc28a45e186360dba12cc48b05da178430340b981720962642c1ff0b01320602a815898fb0f0c4a64c7986fa0dfc54f4c738ab213aa637c1851bf51c2650089c70786275a07bc0370e11012e07b804a98d7411c3364c6786e60e32631c1cd023d18162f685b1085e13da301c6050c05317e14682c28f5b16943db85fb0f59315602980ae98a337fc0bd8eb498971494294852b17911a36042806309ea078c34680c2988f311c475852711c9311e29685231211311606f80cd00d60194012801707b212e420b470d8b861c3245bc0df01ba22da620c55f09dd2d660e780b0928712fc26e487590ea164249dc06700d622fc28a492f8bf61712495c63b0c62147248fc21d0e2d0b5616a90c6923b38fc2218df891f718dc316851891d316942dc48dd8be202b423340b98026000c05c43c9807a446c1e4868b0d2d234e0a6821491a31a5480b83e2919f01ac03380651c7a05ec78848bf81be036c2c048bb80d6019c2648518916f17b430348a180d6019c0328e451c2213e471e48398f821dba3a1c7430fb11c5638a90269047208c41c47158ea2) (q (ReplayFast.packedGroup 6 0x1d262b48c350f32280c6f087491192048c19d8707032a2d5c36287d90df31f2c61b42a58ec20a946158adb16821be41bd83130b4e190c6d58fdc8df30a9456d876116820dec61586430d0a1a0c3e986ad0fa2309a152c761054a190c37c8a9f15d2169c56884bf0f4e1f5473d8aea8ec72bec33846f9854a1d843b183130c861be41bd823d0caa1b5c19981291c4a081c50646f98c862d4c2d38b37097e1be43ea8e7b16a91d8e15287610c861d8c5a98c1706f615a434286830fa640bc4a08b568ec7389459b8e81032a2d5c3b186c50d721f643e88b4e9d0315a4709c5a706e609cc6e6c61516a91d863b08c2d1856375456d476186360a943cc876113362b446f087491b991d86152831b0f321d8460b8a0d0ad214bc6f0876f0b1937862b48fcf205e37823b0c2a506361e64709856908ae1c1c0ca8b570ec21b143a687d91b9a1f2c5074e13983237562fc86e68f6b15a45ab87b50ce10a9656082a5163a38945ec42a597922efc2b48bd90b4e2b046ea82a50702107c1398bdb0c2b17e43e5906d0ba90a960ca85690636190c33890c30fa61d7c38f841d172a158c5ed85f91d020a941508e130c293a461a68b229d170d3459f4e6d99c61eca717ce2f1d111b9e32186e70d0a1a0c656879f0d5a184c14f8e668dcf1b9c3cf877d0f1e310c1528e66991b32347334d6f8c8635bc2d38ae9182e0dec7364d6f9d220dec7458d6e9d231e9c33d4e8b8f4e1d82744c64f1fb6310a742c5310a4627723bbc7770ef51a86406879c8aeb01c4350857499ff130c2b889130ce133f618a86430f831e9c25d8cfc8f4f0c5437c46738f4e19c230ac5690b5e17e420c86730f8218543e984950efa33fc22f4e819cce41b43394ab18a522ac47e34e7f8ad219146ae4e7b8ad21f2a73bc23b20351b9e2d3861305420aa43738e669ce717e441cc8390b192f8e2b4856b17c539b67ef90f093b715a42b589da90af215c733c5a70ba92b1e3298ac71a4d390e805882e96d719fc2d38b6a9c7f0fac1dc4e3d87a2354a6a1c15f0986159c8788d430a0138ee25590dc9c6b0af4719c8430ba538be11d84569c4b190c6704e1b8c8632b270ac5170a3212342c04e1383a20ce238ac7150b1538362678dff87da0ee26fec31b0f3137ee2fd904b125937366e688c89bf3122425a4de788fe12d26ecc569097e0c6c2968dd90ec21f546f0cb570ce206541c085e09bb31d345804dd788320eec22e4b019b9a137a494cb0116222c6420e89289bab0c6c38384569ba340bc2a84dcd82460ce26e5c7610e9a250a6e4c56b1259371620e87ec8f831f043ce46339a962494327462b843618ac37490ee8347068c84186329b83199c6dc4dbd897e15426dcc1db01f202ca6dac4bf1fa92d5e25f8b569b6310dc7f34dab980a12fc5e44da99ada0db26d2c06700ca064a6d1c56916652c7e59b8527163d1b7687885670db936861a789a49b2b2c9c4d68d950986409a6cec34f134d366e2b0851f09e205046c18b41165614a44d84d978b5a17dc2ea4d959666159c5934d918636363e0a683389b1715ac2b48b1e9b0f2cb45908b03167a2cfc6a4c41d1a91360e6bf89a70a562c826bfc5330a4e268a4a2cb53166e2c3420e89449aef0dbc1b8808f1ad935ce046808f06e135be56890f1159135b61908323006535ae046808b03b5304680e84b51822147264dcc9b08c935a61a5881a9acb191c20e8d130b5e0dec5754c978992158464b4d63883a16ba6b0c4c9192d357e2b386dd1f8d1f462d685ff0fa219ba6aec7cf0cd9356e2b585270e8619b26abc35113dd354e2b081410a8a13c26a8c5fb2049353625d84e89a9717ec3084d138d0640bc33f86b90ad21c7c3fa81950c32176486182731a25352626185710f9a153a2aac1950aa932962618ca48893126c04b84489a8f0eb421c4d458d0617ec2b587c09a871bd43b04d3f839a06d269dc569218534161bd823d1a092f762b48bdc9a6f40a430d83329a6b0dec5124d31809e03ec0574d298ae215a45f746fd8b4e1bf46634d2786e60dbc17582949a4b0df41bd8a1c9a3f3f6c3274d1d8c3a33f268bc51f0875344e1c083709a2315c45f34d0b832a0dca684c63906d9341633d8cfda0521bac1998cfd0b79340614482c699ff0eec4a64cfd8776048c2774cf98f221bdc2e34941928219c267bc29519eb0e2c1b64cf389862ada678ccc720da3392677c563208133b61a789a899d3194c7f24ce784e60dca672c5ff0cd92b8e25f8ae299c70f0c3bf4ce186f608f46564cdd81f202ba65ec09703311e0e65e878299b315ac3364cd7862a19da669c3db0b8933462968b3a95c719145714ccf8126072a403c5ff169d112e22588070b79333602880b690d30ed44344cc98a4614b45f34cc78b5a17fc2e94cc5862a0cca43bc09710ed330e02880b08e0b1c141994cbd8d82138a65dc45909c532e6610852117e532de2b5810a996b0eb420b4cb38a46298a658c52317d532be1b681f7036932b62d38caba01616ea055c0ab0589212e2d3884a995310dc28a4ca781a63302203c4070fd932962b8854e994315c48614c9d86a227da64dccc108fe119a388c7110b192f762b58bdc991b1e44375882e98c719043218b4898bf190432388ae9823038c0b54be9805a00bc14d80e519811b763af86dc97c300b45654af3899e00ca4a2cb55128a) (ReplayFast.packedGroup 6 0x1c76261871c803300640ab8d6a90432bac11e8b54903f374434148158ae2130c489866c8f9f1f3c41947d19b5e1eda3c9c4bf19e51d4e2fb86e68ea30d444f945018ac213aa152c9f30a562f9a084c109054a30843a88109054a30745698c210c82140459c837b0d0a19fc3e986b90fa2306a3a8c31b0e930d3459c450182120a946108799069e27ca152c109054a30d42808d9102120a9461a8bcd18123764280c34d16890a960848501054a0c6c3a445018a020a940848749840e1bf2280cd8f0a0116ae29385aa8a030a9408485010e9214b437c47498b9a15a467e86f88dfb0d3467646f9869a2c522e6c34d165d140608482a50f3214041a78dd913a116ae29989de8b53149c5d84501869e27aa1e2c34b14050a960848adf054a2d241bd8647181a15a434287d30df10a9618d8a908213173418d8109054a207c59e42a5821217341918321062618ec15285610a02147c27584e90246052c1dd83c510ce21ac43787928a0316a41a685008b53140415281090b9a0c6c6b745018212173418d8b410c760a942b08adb06261d4a1e2c1090b9a0c6c6ab42a5854a0d3415281090b9a0c6c54a8dd51d1504262e68323064218ec37e81090ac20f1428f84eb09d205040a585010a660f3440988151ad914064b7896b0f250f161e2834d078a04242b086fd0b9a0c4c31d864315d20dec60b856921861d2433d83450696186437a8a0d0a0227521e2c1090dfa173418d8b53078a0c6c59985610c761d440a08820878b402449d41098dfa173418d82a5021214b40d1c34d16310426152834d0b9a0a9437e831b0626190c0de8355114e229458c8b331b4612fc32787b30f6206dc3af87a90efe3f3c26f8b570b5216ac1e28671021207840d149f79cda193a49dc34f1359219e11e837b0e0a253237ec93b10ce27dc37e85cd063640246d0900909a60d3c29c8cfe93ef1bf42e6831b13ee14b46898a8e93ef1bf42e6831b06262eb4549856913ed2eb62d386431baa2cd458d84bf0f521da258fc34f133d2b5e6fc8c1090cf219c49dc34d0df9219e2e6831b1b161bf45d68867127527de4338a9c9277081c57d46fd92761bf415285cd062618ec4fb8ad10266359455a49f78ac21d4a49dc5cd06361bf4152813312891d4e2d387498c86341237ec5a70b9a0c4c32186fd15922b442b384c30f521d4c813820713351bf632185cd06260c6c2d382a50c761bf42b08d048dfb2cac59b856709861ea43a99027040e26c22e6c7490b9a27dc37e8c2b1276402464e493b8b9a1d2437e864317d62b5c1bd8c010ae224ea37ec6fd0e9227dc2e68b1f20120d2c4fd4b1f8e9230142e68adb047a34a461387b72116339249dc4c30d0e32843628381127615424fbc2a50dfb0d342e6c7490b9a1bf46c78b3c8dfb17342b0874913ee2cb458f851f1afe132427483bb167604cc37e841d160535fe6cd83d11b0d2c7e2e6874913ee2c7c6b7cd6f201236726b7cb2d164215c44338b3e93ef363c2e6cb1f0e92173459e8799069e27da2e6c5cd0e92355e54a8dd5167d173658f87490b9a1e646ab901b0476310c3bd8fcf0d5a1f445e185311baa27e26abcab90a6226422e6c5cd163d35361dd8d4c9a3b0f3c2774b1f8e922a445a046238c461402548cd8f05491d8630e85508e931d241a68760911f0d3c4c547498ec21d2458f85270a6614b44478b27135a402458c488f911e1d843a48b1f0a4e14cc2968a910a3e2eb467f90091a27375458d4cff93421584264813309d2267c1dd841d0dfa26aa5d6c2071afd2c7e44787610e922c7c5d68569069e26b48048b1919fb193c670c4bf0f661ec43af89419f9e25042a84bad840e1d4632787b10ea2365258fc88f0ec21d242b488dd18d52bee1a789ae95232a445479009130d223e3b08643111e2c7c8048bad15f614cc4c78ce113dd2bee5d68b1f111e40243b08d57175a223c58f90090ec22bec1a7898e975b1d244478b1f201226941a78760963f1d843a4834d162214b4599864f0f661ec43c78fcf0fa22cc2447c7610e920d3458f888e95f708f4744488f9b162ccc4478b3090a7149c2968bac8f83149c2968ab68c37186c42947618e920a943b087c109921584321856919fa33fc0ca8d13047a0dec33d86870d8a2bec2a84d138ad22ba42d38d1304e60db41c086710fa61d7c38f841d02662ad2689c5690c2a2baa67fc64306de0dcc1c082730ce2430c3e9837b0f1e2ba457285ff1ccd33f62b48b5319fe0654689827306da0e0433887d30ebe1c7c20e8cfc9a2715a46894cff9c262d4a67ec13316191f063b082a50ac21d243218d1d032a33fc67e8bf91592169c18a823d06f61f0433d4cff8ad22cac67f838106da09cc6894d1d8ad2190c1b78373070209cc33887d30faa1a14689837b15d22b242d384c30f4d344e5a985a71b9933f62618d6e95f7186468e4761854a1d245688c17166e08f41bd85a70ac2190c67e867a8e93363c15287491bb21e643b0834f13dd1c9e29c872693ab40245fc49cd848a093401947618a5a38ba3a4c2a50f321d241a789d48e930a943a485330b991d263cc89cd0ad2406c11d8c430ef63f3c3e589d68b9b39dc74442a5854a308456f8bd1186a19142e6831306362d241bd8c0d097e344c1108e7e8b9b0a945e88645186a2b7c6108c0d097e1d245a4837b0cf6344c73f85cd0f4d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37364758dcd1b970e046e5493d927a29d411d8a6f19c229c26e6c5fb0f6e1ad43094ce18f5a0d0c4754ca186ee366a62fc55f08cd2dae7e584e8927b24f453a8b6b05ee0c2c1848a1b14ee19041a68a312036115c18e8a3f05260e0c1bb86850f3e1f4c309876d0bea17945394b6b94de29dc62f8ca116d609c2650ca77069a28c480d831d04b9317e53b8a750c8203440708c5f04a629c41a685a50bf6085451885c720360cf43c386b70626051c3be87a90f72295c2dc84d50c9d317e1388a7716d70d3c03f897c928f17d4824493d94ee18e480d834d146124de35b87d692630c2c2eb49198bf2234a484c1e9070a237a482c4d10a3123ae419908b0f6d237e07a846f20c1234e2d386af0d7237642dd48a180b2302244ad0310aa122163218b6a90d7027c24085128fb70a3c1428108884f03d4213479b80ba44f23b7c0f50602129435286fe8c4711e406144d3811e0ba4073429788e60e841f14237852e0a4c11b84f6893b126c81a44978c2237344174141893a125c0a0851f01be036c2c181b30ad61f6a24ec497069a222a24bc9150282147c06f80db0b0606cc24e858d0ede3f3c24b90e48283037c06d85830366019c03281410326134c48a881b0a523042269c06700ca064c26987fd0a663042269c06700ca064c03485271822134c27ecf73068e3c5a0a0c021002e1e6c0a0888b069a24520a0c53518be037c06d85830366019c450886b09fa24c4311881b028221341be8884911b0d1c7b94885892e3282311c52902f63c5a27ec1b300d601a403385271f7e3dcc78b84fd0c4521ae0d98069115e223429384c30c463dca41dc41909ed200e0ce90f08c0f172c30347db892e1f12311c4970ce20d1c31146e5868a3d6a29ac1b30ad615a448244d38ad61ff202dc05b0c9912762b58914892f01a40338351868a0d0c777405b8366317c1a88803115e0d2c40d9009109a0df440d853b11ee15943ed84d309e6016c09988df021640d48618535093a125c1c383850dca42fa401c351069a037c06d88030a76160447b4803869e1fa21a8c1b300ce0194010801706a2200c45788850a5a20ec3f48157182120ee03383e180ca008400b83e090070d341a888031b4a35a2401c021002e1e6e0ac820702ad0d461a888af069614fc40d4351869a0d423ccc56919c10d461a7853f0fd106ce4a381b306a10f8646981928367251c0d9890900d6019c1a788030f320f8431d903a87c3251c1a78803127a19041f04799928e0d3c401893d0c8218c41f0c79b20361e6449b886b047620ec168c7b706fe402a0dfc539117506ce49e81bf0366057c401894709e601a40328271069a225409f833d061620ec0a3886b06fe311c21d41bf847606cc4a38347126e16942dd877b0d5e1aac3dc85c909f2193a0d9c94703660d3c40141b3928e0d440d983e105a206441a0833d126e08ec49e83e105a2251c32085c10f6e1dec2a28677097a23aa0d9c3e1128e0d3444a80db019a01ac0338021002e06441038eb10eaa0cf441d81b304923b5405781bf1cdd0f86279894701be036c03383e1100614ac2c18f170ae224621f0c94709e6019c032819302460f844758c47097a1cca469c20702b10f8603380650326251c0a38351869a2252168c4f301be036c035806900ce3b9c1688eed09ea160c77742d180d2019c1688eaf03220d42168c35100ce019409181930a8a23ac0348e03007201ac773840f081224f449b8eeb1dca0f841e182d086a3019c034894709e6200c2958eed0a92200c033806500d2380c4a380db019a06041a88eaf11a62252306c60d00e53766733823b04e60b0a6e8c0b10591373621f89129b970bdc1cb4daf888e0a3468444478bde111a6d5c4f3188e23fc29089468e330b4c38c4045815a0112631c64718c5070e08881c288c3190c085445f88c2199c22f47258b861c9438647a58b161e943384d9b8c861a12187c30f060e039a344c1270d11365618f83389b23040c83b4d8f86f21a12173c2e712c11f163e2864e9b0f0b241638307053521b62b48670814302844364d7f811602442324d6f8c5e18c4090400181da00026b2c4bf09c1355e0f68aca93bb34a44ee8c049a2700cc0d78d769a0b133c1dc4cff82ca048267ecdcb11b51086828842099e70234047837297c32f841494c0981223022676c1ff06dd33960d7813903b5327664e8f7b1d360a9c7a14c9d993a0a7c1558e94993b3a1c1518f3e85c30b841494c5184520a62608cc51030205e470741f583ea04640b541f783ee2b2a452cbe5114a2fe2604c3ad0065300631d83389083191c4204beb8c7218b447d87990672144c0fe813902d52d9e5bb856b16cd2f9e09c803297770c7418f8032975b2b6c2b48ad093bb15ac5f248f391e627725a2c5611f9600cc09d84ea959b02b4566413f827e0cf24f4c9a50ae2268a4eecbaf0ae22eea4edc9db13d215c44ee4ab7822a045c31e40458ac601120eec38903b92a8e2f786510aba0c0a548c0a1061e0b124f5c52b13ad00660138018931b27ac2918531131927ae55b852b1315106e20d841e93ab2b045648525133504c628c81310a2525ae2ae83d10962410c27884cb12d6197c0e9846692d715742d081d31546117a493cae5047a2d3a489c5a70ba5229e2588416914b10745cc471d8ae21c72437c9cd2035219e2fc89270c9d) (ReplayFast.packedGroup 6 0xc9e28f86210c96189c3638b2b16922d545a785a50bf616e43bd8fcf0d5624b419385c48d8f192c3638531041a269a3bbc00d0c92192c3bb8185001a192431f89d113a60cb46c9432787b6159428941a38b4a0cbc193898280df003403781a310a6208c09687de9047214c26d86490c96208c41e88890d8e25e44d3865d040a084c494886b06120e5a435c205042624a4312863f0cc6192c43582eb071217944ce89ad06f2390a494c6650cba3b54073486b8cca19740eb82f310a9214e32585310252049c51c41a3801a192432581a30eef06144d041a3801a0d34766406f8c92192c4bd8edd0a6229540928b0e801b147c091807f040e064c1078d0700de003432e866304ca0984228839705860bbc1cc8d9904b901be091851f00fe3ac40c9400d8a3e01fc1038d0704221894310865d0cc6192c313800d06120e5c138838105d60bcc11d85e500de144c2b281a309b61ddc29684971d7204b459d8dcd167d1dde77882e7a16e16fa0d1c64903462f445ed88eb17a9068e0d186490c961be20d1c6490c9619c43e9877d1886068a037c65d0c923a9c5318edd14ce14b46e68bb0801b147c03f8123040e222c0c981ef1a0e083c10886210cba189c073800d072e01bc20b83bb0eee122428982e68eef01fc00682710cba0e5c03f851f1a0e048c10381930422083c037841700b20eec11d8381111607bc31286210cc6192c313894f05ce144c0b2838d0aca075c81184f700660f2c429886b0a5a125c75c812d16062cf43bb8b2c90d7192c4a2812d1dc1214e324864b1252214c681837d14c1214e1e98eb706fa43221e9c32d20190b9e324863f0c96298c76e8a670a5a29545d88b0f06fa24e2037c51f111607bc07386250c92198c19b8e3b10d611fc27b8ea714c63b742968853176a358c5c4400d8246147c03f820f040e222c0c981ef01ce341c10886250c92198c185838f04d600346c8886b08fe13dc037400d8a3e048c0c9888b03de039c6cc81750cca19243318417001a0f4c1e580af201e118c0b2842d00df3a9c5318edd14ce14b43e08bb10ea62ed2006c88b03de039c23486250c421924331862702ba066c0b9851305ce122427b81b5052a00346348c8b18f6314c63082d900dd003601c8075001a1a526ccc1ef0cca188432486630c4e00740168031015e05cc289886b09123acc20b4d078246147c03f820f032607bc32e8d0704ca0e5c1778eb104ba0e6401683ef02e5341e28f8211040e222c324863f0c96341c5318edd14ce14b452a8bb1161e0df46c9c5a5065e32aa683c3fd07ee048c28f807f041e08440c981ef040e1994312865d0c92198c32583ed07de3ac40738309072e09c4432827704761794660845d1a0e24a44a284db0a5a36cc47c8b3c9a0f0cb41a68d0309b640347784d038c923b6c5ec406f8b9e01ba490c92100e9115622a83d8801b405c681829707c6371c6e78d991a0e003407982df03c21e6a681c05d1b7636dc6e18d931a0603cc16f81e1042d3bc63258b49025a29f2774c63f0cfd3b763258edc91173ad44454ee18c922a1c53e8a6d14c21ddc5294edd965619245dc812d14d13b6e324863f195a2f4253bca77025a2f22435ced71d6a1884313886b01cd3b6662389149daf188431381f303de145a76ac57710a93b4e5e1853313a53b3e4d8823d14053b36324864b163a27640928a609d9314b429889f49d8f29840948a389113048c33286490c9635ac4444ec38a5a14c44fc4ebf82d63af6016825c9d7714b452f4eb98c9614b40968b389d6f192452c852d14dd153609186650c92192c6b5854d12053ac63148eb09d6b1884313806700d61462759c46307b13ac6679803e9d5f14c44ef4ea98252283a4e5c3ef0922144a4bdc6490c96268c4bd812d1395299e324864b14ce2c940968bb29d4f19247e68bfa94c719243258a63164204b45d7488b8c92192c4728837025a222a752c38306f22db2751c76d2116310a469c2f711a50ed61da8cc08eff2adc01947698efe1da2750c28906e533b607f821485cf124417341f983f233b217ec2fd22413a762b4866c96d715845b54777897e169c1e185b9083a1dda74dcc490ab214dc02b84e89d330e0c18c83608bab17e42ea4e978ac213ba292cbf5141214945ea4e9588f60caa745c0eb00e53a1e2af84f09d031914342472588f608641cd87249cff00b40a84e7b846a0a4a17ed12505f939b62a08c72823b04740b94357869a26ba10dc21b053e0d5a717c5cf0da938961a18edc9c270d0c7344de19ea6173c7b146e5868e1b920fec1fd1fd1306e60d8bcb0a5a30c26ecc4870766087a53ac30b072e29ce32f82c294e304440b74a4b828e0cf251fc5670b19286e02c80c904a1129623584a493ab2eec01981350671262e0a3854509d925f64be89910a5a262a4c6cac115b614bc4cd497d8a6614c455c493d931a27523f0c3810f3e1f8224bca7714e224f46f08a6f0b4a29d42fd865f1bb2125c51f85ef0bda1df450d8a4b0b7208f41e18a3114ae25f419e4a3f8f3e1f4c3098dcb0cdd125e53a8a6f0cbe29cc2fc84970be2286c51f8df98f3e1f4c3098dcb0ed928fe3be878f1886399c11e82791462115c51f449794ea29cc2fc8a6f0cbe292c2f9830b072e0e043b687d30fae1df43c78691092d3786537823b1bb229c24bec147069e25f26ecc65f14ea)) (q (ReplayFast.packedGroup 6 0x97c37d867900ee099c6f4425f84c2393c2288e53047f0b348a9407780ee395412f823f1c9d1af635e869b228d260e1308e4e92fb11bc3cd497b82f6392a4a7c1fb02e5239e178826704ca09846f48e551c9e086472d894f01c6239a4a7c2f10c15086601d849507ee086472c85cb11161a5454d86df04fe394c12c8e5d088611ac1ce842487e3099472a421985e242620c5c3a107c902fe1a28e4a802b005472b826700db0d0c728401584ce07c41368e511c9e08647278e5100c20d1c725806d07e2062c7268107018210342018413010a13cc72c8e5b1cbe0124236839b017e005243cc60f10f125161cf8e6485fb0b3414f82fc918f13cc27f88c692531444731491f868e394248cc5cb0535242e0c68e6091df063488248e780c6395407a803b00e61a5480b88e71ca20b3c4298e650922122c7318e5d14ba0a5c0f381e309e6392c4238e4c91cf395407a803b00e61a5480b86991cca12442458e631cba0a5c27f84f51c9639840c68ebe918f05cc725488b81e601ca444c38f1cad0ed624483b490eb021c48f47198826397a340c6810df61c62340c5c308f642bc34083e510d7004c386485381ea212e16e8e94907b0d247254823841e05aa34cce5505a603d474a8e510c1e0984727803b0d3201ca286c5310a662f02119c50d0a1e08ca2e4c5a50b911f7e4be898c894b158c22e4443894a3b2c2218e5e894b111421f8e5c813303cc04c835088ab013c0ac405380a619241d6845486a310fc25240c98c920074064427586a209d23c2c14d0ac235aa3bbc7770a4614b4485477791ce149c47747238936164226fc4bd0a46137a363c4bf024e137a306c05d0c191a4e13c80910116023c04680971d2639f420e819d118d1a2e07a821a81ab035c06a838d05f11966045808f0ed515f620e8e330a9d1536321884a801707d42be800a8a0f18243e944a183ea002a0e7c1cf094237b414f8df289430a8c1538e18878f0c2c005432d81b2035c048808f18b50be6045808f1ae6002c18583b10cbe0b120fac08f011a19620e7cdf11c2e0aac71641c1826e059429d81928353347c4174181851a175c07dc2c701f602c2097c3c3105d03fe34885fb0c25011e00686490c9604bc0e0854d078e1a2c3498047163a26c40bc8181024e28e407f8dd3082a31fa07fc65d0c9608345a084a1093606a476b8c8301fe07d41cb41a98c962c343328663080210542048c6d18b231dc63a824108ce141c1cd8a9f039e321c17c8c5d03522cda023c00d03821a2c363832d0c7e08340238dd3082a31fc0c0887513f5011e0e0868b0d8e0804105820d025e19741cb8723001a0f1c197832d0d261534312863f0cc607d420084150812011c3bb8a0309ae32b4506842d01ce20a417985e48eef19741cb818118da183c6458775891609da391c649103604a447f404783821a2c34986650cc6117426b818118ea31ec0238c7689af27ec24d89c883eb18843138d851d6a07d430784d701cd1b1e7668129025a2612345c3c7038204bc00686490d8e1a2c5ed812d040e2a22345c3c70a7e003409781c1078e153432e8dd31b0a3b5c75a860f1bbe083c34583968d8f153410786c683eb03940708dd31b0a183c0fa46c78c962d5445786250cba18fc33183970422080c1038b4114721a2c36381dd10522bfc2f28b530bf23a92363c64b16aa2d24312866307de0f9c2b284890b1a13dc3ba8b5308c2246463c468b85e6075c073848f07cd0f1e0e0864b16560cbc1968bf317ea1edc3578ee8808f11b4325804707360f8c391868b087e2c344e48129078d1a4e324864b16aa3aa45ed45c58f6e171c11d825304e1135e4e58dde87cf18843138ae687a718a4331808f011633cc162800a83eb3ad43c28dde838304bc0fa8207038214fc32e8397001a299c1a683810c96259c59441c183ea081c107812f0cba0e5c0f8800d1ba6361444581c101ea048c310862700fe320c0c98eb10d261a7484d87191bbe0bcc0eb80e707de144a0e0c00d03ea081c091864b069a28b403f8193108e34340e0843a83eb0d3c097800d03e90c9e2b489a483eb19741cb83810c9607d44d78967135507d6196843a825f0e3c09781f5001a09ec0c68d9f068609946a7427b84ca0c9a0fac64b03ea09ec4d1834d13cd09ee0bc818104de31620fac1f501c603020fac1f503de03020fac889020207d46bd838f064d07d60068649040208144bd854902f233aa097c10104ca135c444838f061204bc08683268347100428e412f89ae0994310800d04de09ac1e9838f06120c2c44481010c4e037c07189290802102410a81bd03ea1224245851d02d6041c0d18039030201d434a8697202e09ec0978d151a460f9c69941a3834631c20fac10101c6085409186650cc61174193866503ea05ac00d8db889af0994006853f07a7353c1a1838f1b3d0c9e1938d3d068e337a193c345068633520d1cc8b068a3164283866b190d01be07980f11b01003628f86650c421974313800d00de1ddc26d83270252171429681a307a6277c4f9851307fa16821e9c777001a01bc26d83d3064d068e3bb800d00de136c19385650252135c26d81a313fa0f4e19783d2834718fc0d18a010c7e24b43e9832d0d09171650189e71412169450785b90ef63f3c2e285651259171650185a50b721dec355851f0c42189c28983db125d) (q (ReplayFast.packedGroup 6 0x37a414b82cf08da214c73283db00c6018410e806d1cae0bcc05e80c11c960e6404680911c9a39740f183a11cc623bc8b6835d0b961ba43978283034210a2060c1e7031502f601a8e51010e11b400a8de9052e0b3c37d805d00c201dc37082250d2a13cc8a3817502be05b4725406d80da00d606082f11cca0a5c10b8e5f0c1e11c41748e53010e0bbc72b82cb01ae01a437d80151bd2067c727822704fe396c04c80151bd2017403081e912fa1b8401a8741017909fe17b80150d3237a204cc0991cc5085e060829705d2394c04382ef1cae0bc473282cb0df600546f483fd080a396c72c847b073600f4039879b0d2a07a480b82b51cc60f8c72e859709e6085a0cfc03b053e1d72060c06900ee030472f90a31cba09fc0cf8e5a84ff0304038419f8182397c0348297002a37a403b819f1cc6120c2698e53017239942e7827f1305067e23980890182397c14b86fb002a37a405c8e6505a6067c3cd82198076260a0cfc0151bd2018403b81e71c960b8c0b586950e5503060608e5b052e0bdc00a8de90d32239c73240c1852e1bec00a8de904c202647278e63007611bc10c8e650c1e067c0604219852e00546f482610432393a14bce5504bf099472883431111067e2c4819f111508ce4948e4a817b00cc1d583b31cb20d4472e40639cb63944167806304be11a403080770d02399424584911cba398c04483a1017a42fc85788c707c502f6030807703ce392c00a832b1bd20a5c394869f228e05d40b5409984ca1004246805d1926324472a8099043e14441198e4b124602f433c825d04be0bbc17482f11cae394c73281e5010e0b7a04cc3ab1cb200f41d98e5d091a097c03980990c1e3994178835886bb1bec03080770cf2451c0ba816b1245058e72c803d02c6026472e869f1bb22974731851113450d6634f86a50d2a1b7c23583f71cb224fc1ce8427084a181c732427f80760b4c37d8e9500e6394434a8069153601dc169827f1d2a394c2698e50817302e4242860a8657018403b84f309ea242c0b642e39536114472985cf07e209fc4c142b5874211dc80b83e500c602244e58e550d321bec72f86e1202e07a4731829709e60ad214dc0911cba11cc4c6421789123ffa0d5c2ef04b9062e1cf8e6280c30184725891f00c2392c75e82ef068a395a0b1c60f1289046635e81628183100473040bd8df6451a038c3fd1cbd018603880611cca02e61788e5105e6046a030c07100c239541718e5105ca046a030c0611ca20464726807105de395c1748e5306ba1bec10d898280c31bec05e8e6308fa01846f480b90806396a05cc6810e31018605c8061023239340428a67217e42bc35987ab00ee062c72d85c30e1a004c00183e9210e13cc0ba80c0831702e408c8e4d010a299c3cd803d135902f657380610df602e403881191c9a0214533802f0d661eac05e811b8686395a05ec0e505d6394c10e870d07e6396a05cc07101ca034408c8e4d14ce00bc0108027017a078c0f08e631cae075c00a82ef1cca37a472883f31d2a396a038c1191c9a00bc038818b1cb602e40f183f31cc502e60c58e5b0172397408c8e4d010a046c5338dd90a12407c1fb83fd080639847318e591cbe110c6f4418b83163994013802100ee01c40738ebd1ca2299c07480151d2a37a205cc18b1cca11dc013802100ee01c407380e917ea395c75e8e5100c2046472680850236299c08380b91cb6085c80f838d1cc60d540f187310355085e05c8e5b00e200bc10f40b98316399475e8e510b8602e20c5c0710c1502e6013802100ee01c407380e91d7a39445338473002a02e46f440719d7a3944195818b1ca611a403081191c9a021453380711cb61234243848f1cc6397473281e30a96085c2e791570d2a031453140719d7a3944195818b1ca608742348061023239340428a67020e323c14d8e650922122c7318e5d03c601c485f8717210642bc2e081ab052e0d641af84fa8537087423481191c9a299c38685c30dc621d439481e30536398c1d084891cb90cae5fa8e57002a37a4078838f1ca9062e2348ebd1ca204647268a670316078c7318491091a00547328e5b065637a20c5c4691d7a394403081191c9a021453380710d6642fc8ab90830f5642bc06289191cca062c2438e5b0b8621ac14dc46907c9062e08c8e4d010a299c2348ebd1ca20184038908322ae031448c8e65217e42bc083802d1cba316c14d83550356062a62dce5d1cca11a40428a6700c2455c06290bf0cf242bc2e58a630a96062e731848d1cb6170c0c54a6388d210a41d0839d1cb639641fc83f51bd2298c8a3491988d2041c016848f0922122c72d8e631cba152c0d583a112312fd675e806c95cf046c08c847d08f611dc7318e5b1cba407c6ec491988520d5448c4a67805a0b2c12e8e51059e395416d888894c7061c7304a5d8b1211bc12f86a514ba128a385cde90b1211bc12f83f71cb2444c34f86a514ba1c2a221c05d0b1211bc12f86e10e821c2c2218a5d887a146a16fc47105be42fa4e5c5c31395110e12f84951cba110c23584a280eb1b8c83a87290d2a0f9400280749397099472849ad87ee39624d1c3471c95097e079825e80ef01dc0f88e5680ef01dc0f78e4a931b0ff472d407780ee0d24728497b846a0a6a03bc077002a07bc4bd8de880ef0fc403b86fb81e2097e00a8de880ef) (ReplayFast.packedGroup 6 0x1e9e061803d12411e0e1e18783120d1e962318c5508b901ee03d82708f3701fc20b4769899a05423b0c54501891d763218d8e8ea3190c72146178936185a3a2c52d11711d06596852d16211cc62d187a8802303bc008472f891610d22bac08b0581152e0ce84bf112a434a23ac0850a9611d42ba472b8486092c019401188820042394c4c902b5004623580108e331c647638127024a2c7238cc9d9130a04b44d847178bf60a5a385cc2d0a5e2f6a37dc27108a20b0202dc05b11751bc65a3834d186d1ba63a88b388dc718c431486350c7625ea370c34d168d1b7e405837506fa291a366c37d06f22bc2364c825146220941bc8af48aa704dc0a2803289ab040c26a413f827e154a213c471084d1af62a0896a8003078400045ad8a8a16b235ac46d01851ace2af8d1c8d4f00dc745462389ea188a171c1d305c50ba60e682e88d43132474d469f8c8e1e9a260c37d0981136627b85e9091e136234cc0f903351a263208647166d1a0607c8b588c0f0f0c29687688b17162c2a78495083212922e0c56b0f49154e08485f119d10dae2a98b3d0c0e2c9c2e0836a8c0f181c58c8553167a2d440998b0909362d2c6d18d508c0f0dac2a98b3d0a5a2d4a288c38312cd0dae5a885110c0d02ae2f8836b015635b2303cb530aa62cf432787b11f9e3a7459945c58aca1c422e0c52716a516b60a283d509d9154e5a98211127514462fd8b4a8a130f342744503833a207a27dc6450d11135624280608847108c0ad44d386fe19ea251c1ab08a20db2246c47d187a17fc61f447d8bf217ec61d44778b5a17fc2e342b186fe025c37882b088e716944968937125d11a62f484f705da182a221c6a10c2110a62fd8100884b157c27444239b6216821f8c519022204c21f1c1ab04e10eae35886cd147d04fe2f68ce880db01b429685870fbe0eac09f85891bf62af209fc641098a185c3cf877d069a2a3c55d8abd0f6e08ec22b813f15420de450b406d95ca0f8c56086450b0e1f7c1d5806d18f2081c51243e3958219142c387df07562b942fd807f15be184c3cf83e30d0a09ac22b813f074228921d5c3f10b0e0eac3ef43f589aa3f7218cc3190f510f8e2d283e2875714b45728adf00fe0bdc2c385fb07562eb449643ab8b4a0eaa1f9c58912590fc617b85870fbe2aec55e807f0b4a17ec1f48589125a0eae3e983ab0fa90fa62d2861107c71e7c3d083ab8efa1bdc2e2431784f20c5a1b1c7d30e1e1d7c3b0836287430dfc1bc8aae84671224119439d8c8a32ea1ccce39088238da1b4c2ad1e150d863e5908b105d0d7e33a883486bb17e473343598a36105c1a8c47f0869038e0718a80866f222c23688d0865709e46cb42fd822e2bca179c11303690ba608981ed03690b8e07c82df809e02c2166c56910710ad6018829305320bb4302429b8bde0a34163429789361842113c149044d0a0e5dd833a84ff0f5c620425f8cc2119a119c3ad1981089e1278758844b00bc00f8150843b2bac56d849b1569068662581a10a6214cc5d742199d923b4a10bc091091225720f2c5671561075e32f83968343312c0d08bee834b12c47fa41a1989614bc5dc419f97be15ac5ff418b97c6300a0b6c16d13f6276429089e682db05b474289ce82db14b43fc4163998e16b467c411b883a1f342a941018b4a184435a85b881d30dfc43b40c587a23a1a060c27906320e0c1bb8360817f17bc14685e8817b091c68040b98bda17c4084409b8cc2197c22e8465013303f4057407783da2f843aa81131a7d01c62f88acc80db17ec3d14063982205fc0c38c6e80c30bcc4b2400588de03bc220854b034a1b2484180c50d4e108c002809a806b180c305848b0bd1005600a8035020239541668e53059e1144728401580c6392c01a806111b2247c0368e5b002a37a4237809880db00d423688d880c3018c72580151bd205ec01a807700c6392c0ef8e4d00da01c4728825f1caa03a400a8de900c202e472982fd130502e610589b480ef01b40388e5100ee00d407480151bd2017410c908680ef018403b8087010a394c7268369159501c603189a280db395c05f8063806a018403b8822806b00d472889a300c6018403b817280c702f472b80b900e2397c0318e5b002a37a414b80351ca21bec0368e4b03ce398c2818e611246451c1fb816280db01c472f806d00c6396c14b86fb002a37a428485111cc2398c0c385890e160d7472e874509460fdc49f40bd8172018c72d81e503d208ca05cc06d00c6396c0358297006a394416780151bd21bec03b80b91ca602f472c803d0f36022472e848710ca046a05ec06307ee396a05cc06d052e00d472882cf002a37a437d805d010e42fc00a8de9052e01c472f8679017239640318e5b07ea0d7205cc03d111501c6031898c80db018c72d80710172398c01a8e5100da20f472b80631cb601ac238846b1cca397404881d6817300d4728806d107a395c0318e5b00d601dc237847d08ea397c7328e5d05e6428a036c0631cb600d4728806100ee05cc2888e6308de11f472f8e6505360cdc08d406380c6397c14b80351ca20b3c00a8de90df63a5405c8e6480c70f6c14b80351ca20b3c00a8de90df601dc429806308da39940368e53011e0bb407380671c9602f4060808904b23972060c05d0dc2089434a815f228d02f60f280c11cad01b601a8e51002a)))) (q (q (ReplayFast.packedGroup 6 0xcde03383431df90b9e033806500920e6c19b83431c0d0106035806900ce0b9c0bd8eeb1dce39a477180411dc90b9e035806900ca389c6f78e211c463874020c2a700810abe10680cc837f056411d901b0c7618c40cc81b300d2033419e864b00b60b4401280df01b601ac0338519072a08343e38c45116e160c29a88cf1ee63ef43928fc48367016c066806b00ce147c28c820d1395066680d86310c76115c02d82d106160504035806710361f8c3f783770876147c28c88e4818f0e3c0638e251dbd016e066819912ba083402d419985a203340a68b68819b0b441358159019a05040108017067a406c0a98631037d05660ac8141139d03360cc834f033205040668982833303340acc8af028235a2066c2d116d20504010801702a60334168830b015e056417387dd03320d240a087fd05a201ac03484f9071e1b920ccc1410ffa0b4418587e3004a01ac03283490a3e149c0d985590e960da40cc8097055e1fca0ccc06b00d2019c73c8e131cde39ac27a839f03310da6168830b02821f8c40b806b00d2019c40785f7102617b43f98097118639a21a4c64f0eae0d2216ec2dd10710d260a082d106161f8c32084d285cf0d3c0ac42af87a2229a0acc141103624540af81410042005c0a982d102b2061c0a082d101b603340348067071e08542a08f0506863bb20acc06900ce01947018343071e24fa0a0c211055e0b9c168826b0692081c0a0815907c1050610882af0a3e272c1b4814082b3193c3d9864102b2051c0a041598042005c418815908ae363c45a434985a209ac1858211055e0b9c10381b30a5a193c3d981b70eae0d2409183e1867a05021a4c6410f5e217c2698836855f084415782e705a20d24185826b10b20f84157806b00ce081c80d88310c7618c41bf8d170a310d260d982e700d6019c29685c519110b9e45f82d112e20c2c13582f7040e292c22b884d11fe0e84740879f1346184a168c7e905ce0844106806500d209c411d8965069219041a787e3101e202416887dc85cf0b9c06d80cd085210144b5889a88530b9c1a481b300ca01a4138823b092a10a42c881b30d6a15942c744298ee21dcc3be87570c9e14b447887b711e90b9e21487e9069201ac034806700ca25941388211041a08ec173897b06721d5431d863114fe239432787b30efa06dc42284dd0eba1edc46046cf8bda156c3a544dd901223c447b890e85cf19d41cb8381041a190403580650a82116c20b856507760b9c438880b107d0b9e2b282e688531fa41a4806b00d201940d987ff082e0eec138823b09ba0f441b486cf0a66205c404880f0fe6126c21446cf8c9e1ecc3dd877d0da216fc4a8872311a913760d986cf09ba1fdc47885331a3e16fa26ec06700ca14b432787b30efa06dc26e84e30c32048c2de806310111b3e4b281b300ce019410381930246227c29686cf10e5227e42c883106fe10ec35a856503661c4429687ab11e223d4418837f126d1ffe20487e9069201a403287ff12ca09c411d82070a3e193c3d9877d108a227c0c88754908b20fc3db8844913f193c3d9877d0476227c46087b71179227e3ae89228fff1ffc3f480db019a226e4a282148fff147c1a485490ffe0d3c3fb47ff86921fa444d84bf069e1ffa44dc1b30c9e1c443d98565036e24ac58047e986922554034806700ca008400b82710476226c44f87b70d5e1ee4327851f117e1fa4031853302a208340d94955869a0d2245fc211117d0d261a4895492bf0e04475434992be25c4032806904e208ec06f80dd00ce27ac1c0860b0bf61eb41a4808093d701a40328271047623aa4e7c34f13070d343f4497b8042005c106821102a50abe29d897b055d0f86033853f07c10cee4c1833a939736ac76c492b80d6019c49549b5870619ca4d6c3790a0513ee25f84fa934717ec4af498d84f232324b2c06900ca0c2c4b248e591ca1ff429187f6930718ec277405b80b605024bec0ad0be20b2245fc06b00ce050445f8c8892f7051c02d496b8a8a051c6d24965849209c24aec5390a820502472c5310a5623924a2c14d18023a5a49fc06900ce019470f83471c0d116e2ac845a92770a441b949378c8624e2497cd25152e0dfc519492994460df454e492396ca21c248fc37706f22892485c5eb0bc91e362a28369828e3694005878d0c76242c1b4491989ee17a41768e7a8dc70bac37143698b5a27541e6836892170c743c645d38ba6184247bc12709bd1f063e08ac50a462ae2413c08d104d20d66c58835165923be60685691841239e04180891d05236604380851e492346321864517a1231e2a0855909e122ee7e584ee83430f0c226416d834205b244acc21186e30d42d78c0c9117154c27643699f96262a156c2ad06d239c42228f12834b17c40d241f383e61682223c0bf0916111a444c37906ea28e243cc5ef100921de7e68c2d17f614845ed487588a209c20bec5ef0b660a2c2f2411982fa0462435c28d0ed5214e124833c907b23e461446b58a3e23dc62341778a4627aa020c6b502ee010217fc08505fd20e60758e94906b15c4590477f8b6216cc2a945d3887e174a063c347018d0136032804d0efd20961ba8a1290470d344d04015802a3b041518ec4903f2b7c57588eb15c9202e1bf90c28ff30dfc550457f8afe2fea238c47110f11f3654f834b13351eae55c806d157d) (ReplayFast.packedGroup 6 0x19e2af893f084a13ac1e7813d04fe019a4e7c9851d4a26fa2b9c0e50ae5273680d833900aa3fda4e5cdcd13fd250e4758bd28f0716943c1462b8efa1e3c4178dd7122513b64be87e5048201c4114808f00b20eb422a836917d10fd6293843a83df19041fa843a823b1d3c276819303de04722dcc77d036e16e430c84e081bf22e44a1812301bd0b1e047808b058d131e29d84c908490e461898ce685b3131c208891307220b6431549c19716149c5c4496589862592469c8d3161e149c5894283934613e2123c247050526e62d385b91a9a19da4d1c321051226861b98cf505e5260e1c1885a92f70f0c06d4971934214b44d3496b93ea126c4e248e7971a126c5e048d184820d2403848b78bf2219c42d87cb12121842445c631116e0fb4173427f8c7609fa034c31b00d120a61bb888a8d9f194436746e3810a239a359c64111a10d9e1b386e288e3132c35941638bfe058a169c2d308e1078e31b8bea800b078c00241818bde0602292c8290a4925963238cd692c3122400743e19ae60f8241bc8370a5a149c52a47f992c20de43fc4961947a0ddc50b416f94e236540b7422f845e0dfc1bb8a44845f2aac1bc8a20831f214c30f824906160e94117818f04e12576495855681832b6461480c116e9255642d8dcb10cd0abe3fe82af067909fe18e87fd04fe0b9a3f7c64f0f721a443d9878f1d12169c42d85f910ce17541c187ee92a317e46fc49458b4618e473b85ba87330b9c1cc48bd8f0a22f249fc63b099a132c033492b87aa0f343fe81411cd92166084885881bf0eec06f492994a20dfc559492394be0dfc55f491d94de0dfc5694915922a29041bf8aa6922b0ddc1bc8a1c90b3216457e83771539243e30f810891ff264c1bb89b88b5716ac5238377144516ae1bc837f15590a962d582a491ef17e466c48f5938214ac5c448f18a5a2b621ccc399005a019a476cbd7157e03045b046e58a821b92034c0690ea9050e126814282ef05dc5db853113c9229e4538a1106ee289a472c52d1845235651a837f1531234e29685231641233e52d852d092d137e52c84df14c9230e59f85271651230659f852d163522ae29c874e902f0f4423345098a8a13ac2a2850909f11f6e5ee881689a3178420f81ad0fb6039a191cb390a5a2c520fcc451058506c62968527176905a600e82431ba1048619184d102d206c4090416782ce07e464443fb87f60ee22d4ccc90b51067e0cf8569115522fe45f8a1f06f22aa245fc37f06ee290a413ccd1162d14362868826917b05344a2833911770f541e682e6916f18ec18f8130916b406c19e814905cd07ee0ff81fb0a290a560708295115f0e2c20f48a786fe0de4545483190620b0a450c34d168503e607c82c4913f0d3457d45798af2108a18bc19d062d21be494886f06fe28da20dc0e10716106a44dca9515262a2c1b18a1091170dfc1bd8a2690e70dfc5714871956e054a437c32506f624a20c5cbe3031615c45f648659d862f1c29989d690bf2c2c1b5841d166921661bd837512520424556484d91da3092422c0d101ca12e241fc103097120e62968523172d20de6598a569063330c16247f78fee3abc5d8482990522ecc29589d2905314c429189e0904f27cc29689d090370f3419b48179a222ff22d4c5a917811ff60a787fc9027157c407c80b09d613a41e784f89017157c265814109f20f5c27840a38146039a404c1ff01cd1ffe3ff8bed0a5627e23ffc5330a4e27923fec13d00651fee26185711359140e26185710a051fde295852313a11fce18d901b049a1c1c3aa811302a51fbe34586108fd317e414b47e38776126c40047dd83ba0f821b1c379070621b42b4819d06c51f560f88729a09a0852211c4c90ab2108a29bc5370e51108e624853708451f461bf8d9a8dcb05343728c728f8f17e406e40df8ac6037a3bfc643181d1dce0ce8d4286770c4418480e6849f13bc19d84cd0996093c12380328ebb06b41874445855a05ec011c023123a10fc2228df68e5b355c0ed472b83f61472372c14d18011ad62f880dc802f005c45d45c5802e209a2aac0171115154e00b877e8a6b005c39544f9802e154a26cc01709b1135600b84d48157005c0554283802e0a0a10bc017042d0bf600b82fc89bb005c8514455802e2282030c01700c110a600b8b6a87c3005c6d4430f802e0c3a1ccc01713a90da600b8d128693005c60441dd802e077219bc01716890b9e00b8bba85a3005c71d42af802e27320ecc0171ad906fe00b8d768367005c4144199802e25820b8c01710c9027e00b809e82b3005c0b84105802e0412073c01701cd055e00b8fd28067005c0194141802e3f2a09ac5a50fa1037e056804503b610642aa40dd8d22234c30940db883a1fea066c28d1a1202fa063c63d00d7005c0ec4069826a019e00b886e80cb005c045845500663f2c02dc3cf0849010617181d302a2055408b9042804b005c0a48be680470e646fa40218d3e1f5200bc2d104d60334011801700b60504010802502ae037c035806700ca406c0cc863b0c6210240d98519041a3ffc29a8f1702f63912012c2d116d20562011c02305a209ac0348067018d008e0ac864b00b60b441858141004a037406d802304760cf422b8293033206fc20782af0a9213cc1c7872d00820d1c0358067066e0d2417383431dfd0d2603383431e05)) (q (ReplayFast.packedGroup 6 0x44c01786610cbe033c2c0851520060fdc1fe8233013628f46608277121508ce01786b30476333421a846918a2180c272852b0fbe0344523838d0cf61bac28b8a1f0dc5033e089802f047603840678bf712b6182c295854307ee101447d85150f4a284411945439936119c50883fd11f514ae01786b302ba12e421a85e709ca1f7c523867b0dd6145c3718c431485145e28687b70431139651186e3091a06741a38f7489bb10ac212800f048a002c3308439049a092480a84250cbe19840a9802f13ae08ec4ad908d0a3e1acc204840f0c16119c21a85e7144613161d086e31c36290a21cc13d055e0f346b0442b84d6003a209c1ad03c9100e2bd89db09f90eae60988b917a90b3661082cd1819099e12489450d5e060a0f2c38b0bc1060e3dc867f0c9e0e8203eca8917b621cc60c404d93c20e841ce900d17a1003e0268439067a406c00780790c76115c20a840d00fa25f448f81d3100901f621281830cc213a2026c4c5117a406c31884dd02de002c21c864b067a18d431c831d001e013403c807d0c76115c1338413081a100c1dc816d0a9207942f587bc83cb15ec20c816d0a92048c2728563147a10bc215827703ca12341d58fab1f260a7c7a741e58c9e1ecc38781b7087603041a4837705420d3c0f242a19f560a847c944e582da15240598c9d06921c7226ed01b0016003c03c84151115131680d8439067a002c00780790c76115c21281830cc222ec20a84e888e711cc20e8ad1181a1d4c609447397b230ec3c18c3488c3265c1bb89bc887309bc00742a5891a27747e241498dc6153444a400fa036002c18e831f067a048c007827103561144513825d03ae0b0c45e88b50292038407282f1115e074c3ad82a50a9205b42c18c9d06920eae24690a51f890d264478733097a1e4c56142a58c6218ec1f68a128333309c5c08ae506ee042a033cb85136a30aa007c00b06120c4400788b503320fac0334199801e22f480d819902de0cf4005831f08ae0c7445a81490c9605b42a4830906160c4431c86350c760a941a483b9079617cc2a14349875a105c10084dc854b09741498639142217b415283490bc6167c2b987bc854b18e431d84170772038e07184dc83330c2419e901b0016003c45a8149062218c431c863b07da222c20483b90332019c10ac42b087107964de85f71375068e5758c3f170e00ac5ed40c19312030447683770e8a2dba0ccc43100cf0804073400f88ae406c18e830906160a4c18882f70c62002c31c863b067a048c6989015042a10dc1c7819904ba167c00781a303ca019c1ed8dd907ee0ff422f87bd0756276c47e8a47054a123428b8a030dce283a152c6410ffe0a94262847312d50eae22f8445075612345d48ab5174a1b9c5d543ab8a5614cc5cb4067a03618c422b833d00160c2480a81990b3e048c31d863906160c741498311042a10dc00781a303ca09741c7831f0f7a05b415788bb00ce0ee46f3841683cb115c185901b00160bdc18e831f0c7218ec19e851f0a92139420082af0772106420381e5091a276c6f189ce83cb101c1d086f503c9068e318863b0345003e2cf82f710c6178c07184190a36003c20b851d0a3e03fc1d086f503ca279c4c289bf13f60eac4f841e583ca184c4ee85fb1862118461341e597f630b40f28c1893132b6455f86a9159d23f64bb898913220d8c4c7471d95b62b443548ac0880f10ec2d5822f080e22fa37ac79f0f42366c37a8bf3181a1c7450140ff8c9e10ec3dc85ab01fe22fa28bcbf911fa28320d1c1a30a2d292e21d867f0d061a1c24686910c021b0430988ed11723062523c5ab122a08bc3a988be8db3075436c4a458c6218ec509c5810a3927464e88445171926364c68adc8f932dc460e87c915a526365e78c3300562de241ecc1f107a2dd456c898d1851247e2f78a128743247c1d08a48948729f46068c4f16f528f60eb908d08cd278632089e10c9d288e511843a944f275c12e48af886e36540b5443995ae00bc21c485b90b6266a26ac02b137d0a5626a8396846b0a54329864b046a2b1c45782f2944708bc744891493cb0ba42f042958636349c14a82f290b7265c42d899893c7279442d89e29443256c2f4907f03ad287e22f819d034e173e1a385ce8dc730d45438b850dc6305a0cec2ad14a62d6c55a8b9d04f206747684a1d93ce15c44f8477393362b445578adb15921dcc5124a1383ae0b8c1b382c08dc7190c627468d8abe119216ec091085e0e620bfc1dd0bd601842f140ed830e0b74371817f1c0a382c7008e091c2237ac16780ed0d191b8e1a38e0e85bb38a40bf8e02830f1b8c0c3817b1e1e3c6416e8e748dc7061c0bd8eec85a71b8c7ac8f6d1c563a3478f8eef1eee110402e81df05a5284601a85e4941710c427b4a058eb6167c01a85b1201d1d6e2f285e7012201aa02bc05710e1166e2cd875a860b0b3c18249ffa0360c741f145cf9bc20d1404085cf1dc51ef63de834706863c123dec7bd1ebd0c160788305224a446a4e5ca0b139628124f7c22f087527ae4f1857113dd27863d981b70eae138c3fc867a93af0344070821482e70ce40c9831f040605ca351c6a306a527567b883471e291fc63f88c4293a738c472385cf1c810f8e1f183968b6b192c0a98183063e045c2da826b0c7a10841cb44258faa0e5a1e7cbfb0ae2306213fc5f90885) (q (ReplayFast.packedGroup 6 0x19340b68139000217ac2b98277000e05ec2f986d882f716c42f14001829a05b42508025037a048c0eb81cd03a60564301829900023e647bf8e9f1f7217e436a400182da15ec00089dd069210ec33582a080033e447d48f3500023aaa0acc5b1034d04e6434826d089d031e326816d0af6062c78b8ddd075e026c43480c103562232060c56303ae074c232409b9f7a1c240bd826d1c890206015807d029a1522015c07d0056003c12484a1048a00940848139082605ac1f6814d024608ec4f28381010214542b290590c0a026c2c186f50e1624b447587d3181a30845018bd1036e232204dc7c50ce60302040c1090b620fb42048d050862082c0ee40678e3a1edc42686708057003c12484a1048a01f401283ed029a10ac01581e30d66019c04081d7040232a42b290110136416407284890fbe1bd438582370bca341423e866d07761f4c3be868511d20ddc5bd409b8102026c301848d018d02063df85730101031e7dc8437068a3c6204dc23b0136288406880e502fe075c234409b82460562040cc850a29019e015807d029a003c35982490942091401283ed03c608ec06380670fbe219410c850d0a2e1dec375834f0d5a020420c8d05077624e43a9846081031fb4230867a80cf0fb4091864f0f661df40db878f00ce34141dd85bf09c626345ae8abb17960cac5e6406799521224808402b801e093412484a1048a0bf403e802507da053409c842b066a048c11d864b0a3e026c01587bf0bd615cc13b806703460204642851d0c5a08d2040c48d083222543f8895f1875019e2d881590bc500ae28f82fd07da048c11d839703ae195c100843700ce18b415781a305da34141e5808108e62ad45ca8ba900562d6a176c1bb0a3e048c20c83ad0102103c51e42af847605640d3c4f70bd20bb45104159883210bc0408c2d17b630dc5d58c19078633f2040c0c102b21c8c3b8877d036e02020accb9d0d522e52060cbc9174630843c18c2681030eac04087b7140502061d587b7181a30844648bd080cf18f443f851d00d615942c09059091a0a6403380e504ba069c2e780808137147c00782490942091403e802507da053421581230476031c32787b30efa056431685050a16026c1c080c1083208d62048d048183193c3d88fcf0f6606dc387877d087614ac060409b8a3e193c3dd86d10f6606dc3be82990c060fb4091823b03ae06ec0e9809b1a0a0eec1e585bf09c626343e487231719026e32787bb0da21ee434887b3036e1c3c20c83ad0876030404d8467092a164430888f916e61444611409b896a039412e809a82b3003c1248245018e0a64301824d09420bf403e802507da0534215833502b21efc2b98c850a39056632583970cae10dc31e851d128a15944c687110f91031e325800f049a002c12282fd066a01f409c806b0ca218f40ac83ed117a10ac09182490476031c1c087bf0ae617ac13b85e30832404428a851f0c9e10ec3d987b10efa06dc7e7852b13121c741bb87b716fd031e1f681d7086e080406385152022416450540c78a0a031a04dc09b0c9d031e21b851f0376048c11d82610812103c3278a3d01371ecc3dd843b0efa06dc368809b018e0d3c4b587b711fd031e2c8834f136e27cc650899081371c7413a87b7109901f603e800f013605b4124823b018e27941c082350dce207a11ac9e5070205b43e2834f13b504f616880cfa11a117a063c07d01361f54007816d0a920914513816f0f79026e03e842b0016003c19a82450492192c49f813d055e0f3404d84e90c9a198432d84250c7a16c411a409b827a002c0078245055e0f3449f807d08560924126851f019e193419a864b018e27742bd864d084a1dcc32b863d076e16c404d8603091a31446668fad1f2a0a8c75640cf80fa193428f813d0016003c12282af127e10ac19a8249049a08ec32580cf018f194c0638234819f109432b863d0b62288a03ec00b001e0cd41228249049a0bf406784dd02a627343f981130bc207941c0807d0d6608ec272881f0dce1bd4283870b94122f542978c268deb1c2c50746e78dce1acc30444e58d6608ec272858390ca1434475821889cb048c11d864f0f661ec43be81b71f9e1bd42f68e150b0618b41f78469083214ac272471d979e22e460546f58c9e1ec47e787b3036e1df4091823b0a560b3203ec4dd001e1acc28f80cf049a054c08985e1070209243f98335139a002c12282fd024608ec200807d0bda160c40f86090dcf1acc28384fb950628245ea8c1306fe13ea304ca89183230b41bf8d3a8b07193c3d987b10efa06dc7e7852b0c9e1ecc0db90490f8a17d42b2851d0c5a13dc20c84e59312139421d45438b06141e41988eb0a0d10565d58c37187a1e0c5ed42cd8876248c49489f715ba182453d407d801e0924666840f0812105426e86b30a3e033c1268153022617841c0833506e609cc01789cd024608ec1c99015086a150c40f807d0b0637342fd82cc8b072e9c0748a828a87193c3d987b10efa06dc7e7852b087624a427284451331141e2838a7c80fb2eac03e8c3707862f6a295c9670a561ccc45c86190b76301a295cbc310da2ef2272c37f124622e453544dd801e002c122813d055e14e41f690150873404465440cf801e0934122800b08561094330843904920cd44e684dd019d08ce1d090c2819f109480a8a2702a6) (ReplayFast.packedGroup 6 0x1e628f823b004a02cc1c08079103d02ce33a90d4804b08ec015400580020834012826d0009028e342895080f30e8429e80c10d66147c29e80230f9e13ea011c3cf17b615fc544400580020094122800b0086092400287f3049a054c0898213066a0dbc0ee86cf02ba0dcc14781e502ae0e04329802f0cea42344e6823b0c96098401180a306be164c03c8599103e026c1f780b3130a287465e89c8816711145cc8a53172a246c5ce40a38bba028c55b85770c9901e63258001004a0934122800b0086054c017800504921fcc089833506e61b3c0ae821306de077433a80230d6608ec14781e502ae09cc84689cd02460d7c2cc809b07de136403c805f0c9e1ecc3be81b7128a137c4e180e91325028e33385dd10aa193455b4079888a091402182490fe61b3c109864b06be166404d83ef09b2039432787b30efa06dc4a284df13a21b1c5cd40238bbe0d642cc835e800b02cc0008025048a002c02180790cea0e5c126815302260cd412485eb03e2319c17786b3042615cc0308381211a108401789cd0476192c0028565018e0f641fb84530d9e08cc35983970702008c4e580951d46028a011c1870046274c4f740c7800219d403c8397004a108432580050ae607c42c285970aca02cc12682450016010c0a983350702045c04d850f0c7a0004122800b00861acc12480a3216e2512051c915218502562d590c8804714c43fc90c8800b02cc03c80010cea0e5c012824d048a002c021815302260cd412485eb03e2319c17782130ae601841c0908d084200bc4e6864b000a12c4202859b06a20ff42f9851502fe008c07680c08047145400082450016010c35986750476008c02fc52502ee37343fb40238492028a002c0b300f2000433a8397004a0934122800b0086054c0898335049217ac0f88c6705de0b2c109857300c20e04083802f211a273411d85870b42199c2ad815d086a026c2f3821f09e6008c40f848d0dc6067402f89d5068e3dbc79082d31d1e00140ef809508e9008e0638a23004627144e188eb138d008e01182ad021e04640ef81e7068e3c7a063c445144614c43fc89d11c362e42059c001004a0914005804300f219d41cb824d02a60cd412486b3070242342108117139a192c28f853d081216742cc864d0e9616d431e85db0d9e02cc060844504ce2e92059c001004a0934122800b008619d403c839702a60cd4124853d0c9a192c08b84210c7a147c35980a38876099c48a407984d6009202bc3a1073a2ee45308bbf0a062d8a021c559125624fc3614025800219d4325901b08ae18ec31a86310c720c7406a895d041a21c403c89ff0616192c80d8639000218ec18e845701aa25743188635041a21c403c804f003e015c18482e1004a05bc059838f06120bdc06a81230426010c10280e702ae105c13283c1091e121c2f180a3127a149413a80c713d628740bb87530fed031e22f844501ca1b8c063819c81cb14c447a40a388be028a063c44502be2e62060c3a1130a28744f889d90a9626fa059c51f0002115c06a901b0c760c744ae820d024616542ce840101aa00041098309040a039c17b80b30c06124c20c84070d660e8452540b38d9e028e07f86b3082a0e840c186870d221b0430985fb0755009680d86310c76084c29e83f107de081407340158a7a222a007c01502f239d477d82a31ded00060008339063e003c12484a1049a0b9c31c8755048a03040b780a3070217ac2b982770166031c45e816d0a9209b4031885b004a276426a8a0c8167000419c80a30eaa003c12484a1049a09140d580c102de18ec21584250cc204342a48409002d028e00080c106720c7c0078249094209341738755048a039445e826b03ae06ec100820b03160a64301816b0a92028c059418b82b210bc059c0b30e59039600080c102de0ce4007863b048a275c072825d04d606ec086c4eb02da100c136806281cb0004007824901820ce4250863b0a9222ec277826b037503060008339063e003c12484a1049a0b9c3aa83ed018215cc08686310c7607fc39540c780fa1d6c0fb8dc08183003c1228249049a000419c875509420b9c18f888b018218c41f686390c76031c14c860301ca0c240b5c26105e903961f684090402082c682821501cd031e31c80c701c20394086c16b1489031e149807d1422199c6dc82011595030631883ed0c7218ec0608573190a1cac39440c18a3e0fb411d80c114460e8424684091a0a10640a440c193ae0fb41498a1103ae0c4480a8263021a1472051c3cb05a2026c6ec83eb0146117a012c64f0f623f3c01290e513c5019e32787b11f9e1ecc0db877d00ce1f144b3819e813709b420b40818b621d6c807860a80fb10bc1d4402b8c9e1ecc3be843b122a1edc45f402593f627e44b389f48003003c12484a1048a01f4012800108260cd4251802b02de053432589e50712194c32683af10d2020405c82d1094902060b68549070215ec091823b010213f40b681a2810315ec0c5809b1e2d0006015816f00fa053400782490942091401281bd08560cd4091823b0c9615ec040816d0c9a031c00083cb056a03041c0857304ee001c43481d303463ea47e08eab1f8a38bc7c841a393ba193c3d987b10efa06dc09ccfcf0a5503061cb80c10cae21a2000c64b001e091419a807d085609242508025029a00ac0b78081018e))))) (q (q (q (ReplayFast.packedGroup 6 0x7365378a7b0fd229e20dcc6510bde1e2a0d5c5d715ed069e4d78723134d068e4978684833f17d441d419d899214ec2aa4199914e20a41be8824831f1a6416440078616001a0c5ca9306fe28ba0c3c6cd1459060e5158d8f15dd05fe2a2855482f705bc296817982d628c20bbc34f12e105ce0b6853102df05bc1be837b142d05be547837f1455057e0af8a2882db05b41be837b12ed05b64c3837f12f105ae1bf837d1529059e1a68af482bf0dfc1be8a8c81fb0b7c07e841682b327c420e89c882a714ec3a740e181c21d6208fcba5181a107461a409f9a4e027c08f414d8f0a053412783d5079a091c01941498f761b4439141438c821e8a087c10f174504f665c8bd0827332c45e2411997f230ac2908bd8822f1ac40e580971365043e2908b98821b2f241e18ba281ff0a344d0407980f2283a07dc6430f1103ce4b78851119a21f44718693126903b62de894d0b4a30ea074cae90ea22b7a072c5e50bce16c421a40e18302013c14d407b80f6039a068c5a50b8d031e24884688133026422e40c18c22125431540b387a2317a04fc0e119ed026e3458612812b28342fc8a0e80f317ec504407786861eb2034c62f0c5a0ee2033c0d101a6182a031c0fb0585017e025887480af283c50488eb1405013625885ed1fe9010e31b832d028100ae2d28014804b19443c040158c8632aa002c83f0135000600082110009002e574837f150d0016000800b000a187c0fa890f00d2115c20d802f063606d4383400b80021e343598207000a005411d82490056288c012800b0702010c026891511d622fa026c6b30d0619fc7e786af009a20cc60d404d9c36250c3db88e4808726342d580671c362e0c6268c1480571acc26240258d66288c3e08877106e16a4269861b00ad002e000800b000a00541248143073208ec3c6807f004a081c35983ed099e013419c81930c62144c2b281fd082e0eec1e580430056288a026c123000200140a1800b0732180c1f68015049200c414c823b0f1a009410386b304d609840eb81bb05ea083c0c4908d1952085c04f846311f6159468283bb009a00ac021c3a1201a290a00ac0010286002c1cc803100fe00540d5838f04e1005680d833d0002050c00583990062001400a830b031e247c1718d86802b000403f80050286002c1cc8025203618e431883130c760cf4091878d040e05d400a857b00620a64301802f03721acc021887700ae0e844ee848d11b23d440a483a31f2a3eec79b8e4908d60b5c0f0803b01e6088a02bc8370b521f0452387d11baa1f4c02b84a7033e23cc25f849e808715ec30186b30306010c35b82a50776101c511843b0832245445f85ab045e0ee42db85f919a500561f6801480571acc015805f122a0d84117405f8d063f3c02bc7cb125a308c2968bd28057263441e85ab00ae0254303875107062d7a012c001040e00043c68005004a092411d86b30a7e147c0c18a230d5e0e844ee86e31886042c61040258002064419e400580021e34012802b10ee00143598457047607d403487551bfa187c18d806307020e2c1c4820f05d207741b9843104e601dc03c8543103d00ae0028001063607d403483ed02ce050c3aa802508ae08ec0178dfd0c3e1e340da837306de09cc175805f07021acc015838100f31acc03c80b311d617ec41984430fa6239c342852d123902ce46780b300da2b52059c0e906fe2e7c4308b8e80f3015c03380e911e21eaa033cebb092d015e5d0852d1725009602b8025000a1d5409184570476000430f878d00fe05d4192857b00c6423403389dd1d56391435186a680ef0f2c09e40678702019a031c31b06da0dbc147807680af0014000831b03ea01a41f68167005e1d546fe861f028606d41b9836f05d6015c02fc3cb05ba04f202bc005063600046fe81f500d200bc1f68167036a0dbc1c0837304e61e3435984570476187c0158001000a37f430f831b03ea01a401783ed02ce06d41b783810eaa1e34359812308ae08ec32787b30f621df40db81390599009600280250ea900ae40f85430c11003e3bb89031296148448b40058002081c000807f001e00140b9851f001e0014000878d067a214c359823b03061abc01589dd03321edc5214005867218c431d833d0002050c005839907da14fc289826b000a0e5c2b98c84800b197c002400f8002050c00583990b6200c403f800f0492015c107826b072e17ac2b9819100fa20fc0bf83b31969015e0078057066a0924000814300160e64328864b0cbe09ac0ac864d10d1015e000814300160e641f6853f000a09ac0eb85730871001612480010286002c1cc85b1006201fc02b815905ba0eb40024057805e00c418482b31409003e000807f001e0c2c2f7802383f209c2007d01b024600040a1800b073200c403f800f041e27fc17b830905c2008c10180e700021e340a1800b073216c480d86b30c760fac218817b077217d41dd804310ee184c3cf8685122a16e43fc404393c2015a012c1910001008e318863b07da14fc00ac4370a31003e80d86310c7600040a183990b6200c4328807f0c96197c48c82dd07660eb40c88005882e21141498a1080030014429800104260cf412687550672083405782450016010c359801502de08ec03c8025074202cc1c085eb103e0304031802304d2003c3e78524804b08ec33a805f0049) (ReplayFast.packedGroup 6 0x37340b6c211113d056e00d823b0876403400a851f07760f0c2d28b170ab213c40ad8055099a08440a84149869a05220b1c20f1061052600d823b069e25e41088a31146a1edc357877d0f72193c0588a36814315c405041178786138205bc5f502f902c63e9879f07e6352a025c34d1b39006e05b80010292012c00d8b0506fa2932025c04b000202dc0b1892f022e14cc293816d03020df4058871a830300040588b2282db26a41be897e82c729bc1be8b38803702dc0008149125e0c2c14e804b0c9e1ee43d886911f9e006c44e8b471466226445b837903560daa00dc1e506fa006c0e64149800202dc0a4834d1609052602580b7022e00043208181053a10ec34186851f9e1e7c0b1814907ea02c40c28911121a05b45f84181809602dc000864103461e7c0b1834d0301061600086e083032d1c38b8b4282c700043a441498dd214cc4fe8717140102c603f84c90b5a0c2c05886fa825f199c40240fd8bf60e8c2c48d5c816f0d340a480b7030a14cc185800101fa2c2c4cf8b0700fe04bc2fd81810d6e16243eb866c81fb052408b80b7030a14cc000830b01fa054c03f827104a6058c24d8181146a0de457c801b06d6358c59841638002085c5a6836b10be058a0a9c9af1356126c2fd8327204903f60c285270a660004185829d0a3e190434186851f9e1e7c0e5807f01fa126c3f4818106d62c9443c84c90b5a02c610780b081fb0c2c000807f04e2094c32086830d562ca45a6893908ee17241dd836b07b6054c07e8878839700044d787e70fd605b44d541858002012c1858b03167e072c364801b00020dac2fc81cf030a36720e7c5a70f0e1bdc3be878f0f42174c41741cb8002225c449829d0c821a0c3428fcf0f3e2cec0b6c5fb1a9620cc4968909028502de1a6804b0292045c00080b702d621bc0af8533093605b40e582f70c2e1e747e788d50bf63a740c541cb80fe000446a81818bf60fa205bc0010c821a0c35581810a6602dc585899f025e0bdc0a185fb160d04be03f800104e204bc58340b78302149c29980010c821a143cf81d3016e2a7424d8d4b153102de00086410d0a1e7c0eb867b0dd61a1c35f86830d56025c05b82f70c2e2ca45a686410cf61bac34386bb11d20eec0a98123039502de0eb807f04e2094c22880010c8202dc24d82970892352c40085f508322c941dd8d610cce1fa42f3836a816f01fc0008b4d1652169447485c90b8e132423d87a70b5a02dc0e741d7800228dc24d8d4b1469074e2998001135e126c6a589aa8303000402586410d0e1aec34186ab1606125c54a8b3f012e06044d3818505ee050c2fd8b3a830b01fc0008271025e2cea0c0c1850395052621d81170096193c3dc87b10d223f3c0c0837506fa0dec24b81d302922944416882b147622dc00d8a4e82930df41bd81d30616193c3d887b30efa19040eb8149150a08642d381a9188609cc1dd832905820b0c33b866709760b8c27742198c9e1ecc3c78a850b4e176420e8a6a83af193c3dd86d10e46085a0e9c64f0f761b44000886f0e4628520c0c64f0f623f3c3dc86910f6610ec000864103a6057c44088831616060414e88b700360daa0e9c64f0f761b443dc86910f6610ec000804b03ae0a7418581d3042e175c39186c883af0004437816b093618cc46a4117822e000402581d7069a0c8a0ebc1170002012c0eb843b06fa24bc0f28a4d0616175c32789250399075e08b804b0002087c59c4117869a0004025821903be045c117830b0306209c3c386b70dee17ec3be87d70f42184433681d70b122c0a117c00103be19040bd86850f0e1e7c0c182f70c26088e2fd88268307000403f8271104e04be12985a50bf6171a08bc0010096077c327843b03061ecc3dc87b1022e1df43c786911f9e0a7418585d706d604bc2088881116d087e5a38b050293052432742178002085a10cc34d0002012c10c81fd061605dc37e864f03061ecc3dc85d70efa1a441b5812f163d086602581770875060e320864f0f66060c6718180822f045c0b7421790de24c436f42158002227a0f7c1e50e7d05a62b981b2822f27dc0af404b8cea000408b8211113e084c025834d0cea0dac4a8878f069e26ac4cf8dc51349012e18585ef10f205a402583e2822f07bc1088001069e0d5c08b81fd0c821a143e9834d13d2081649689aa822f00040fe86fd0ab219d432087270a6e108c2bc86a1024608941dd856505e643241c081bf0caa24dc3698981132a045c4f641ef8002081410886fd02e60d3c41186410d0a19ec3e986eb06ae085441985a511d20cfc0f74215869a26aa102c21100020812105c2ef04e1081621d81fd869e05b203ec5b100f9016e265805a80cb013c03241358c8604d20d0c645034107e642c886e8083013c02040ab811a02aa0b5c16b092d07de4bc83791339077e0ef8b0a830328a46c78aec8143130c2be401f8bde175c14d80a10116029c0f181dd088e18e403581af0e79006e14681810036007c0f38639195e1cf20f3c0bf088e10d20f2c37d06ea29020dcc6490371078e14680cd06e236bc245875c83af16946a5890709362c4a0e9c77d06d620bc62180490b4e1e3c32083bf03a60d540eb8b3f11520dac3c7875f10be2cd416c87f483c317d46d7412f825e077c3f48b1283bf2cfc3038b1a83a71e3c0e981d78bf2174a0e9c6df0d09)) (q (ReplayFast.packedGroup 6 0x190407e843a83fb126c0cf41f9950e04b45ec41f797aa04b454141e582461d820f1cc791a69077e560812d1449075e12080710776106467e418788323f82022c3d10482011424a818683a716c40d7806b0a6a029c14d41cf8f6e17ec47587ad0ef61df416d8fcf0f3e24b430886130ada237a0e5c7050f6d056e29c81cb02b5073621684a48397052c1ea8e96836310c41e68e3e835717b4069842d095a1e920d4c05b066e0f5c0a584f0834f222457f837d149100ae11e802a8347169407d419f8bf60e8a0c3c4191abd061684588e8830715ac6ae418196821cec58e40998abe0264346417b8ea2403449c836b047a2b820bcc8391381005611e8643002905de46e836a82e71d6c2f4848b00c105be047808b058905b61e6853482d7123c20b4169999e20120b1c08f0ae9056e40d84288293410c3b480c48287050428441398bda10bc1e584a48203158c0548764818f031c27b40ff885e00ca060c001008502ee0d88138809712cc6774043808608340124043804a010c05d80c10ac2012c44f80ff0a660d346c189ab163e35842fd849b0776040207fc64f0f761b441a68b1f069e069a060c34d00960d3c4118607133d02ee1038024802b19ec69b801480870094106804301760304099834d1b05030605d804b0c9e1eec3688721069a368205dc0431c7a0092021c025041a0094103889f018202ec2f686430086193c3dc86b70b4a259c2fd83430b8d03060128207113e02ec2b1819f0c9e25542fc87b30f72197c34880c080870d345988b1700862cea06ec1e310d502ee1a68176816f2a440ee40a586ea1a1203bc18506d1010e2b4852d11ae12fc3278c6b0f8a10643d985f5067e1cc427b402580020294012807700860d341b585a7016e147c05d81332086031441a863b134209cc30a88c2817702941a6836b004a01dc0218643026620d405d85f91baa1f2c44d86b50fad02de052834d06d6009403b80430c9e06a43f787bb07761b4444f8b3f166a131c51f8b28814b0004012807700860d3405b80a50a3e04cc06e8d82814b10ec05281fd0a8a037205bc025069a0d3c03b80430c8602dc099883501fe061c29386c881ff430c1c18af507ea2bc205bc5ed0abe10ec0fb819907a204cc2a290431afe20d440580b718d503762f6855f0ec20f448218d7f0c76060440540bb966a28dc6278afc804b19d403b8043004a05a40674025808601dc324855f0cea009203bc043000203fc05d834f02860d341b58971118217e403b817b0be203740d1414380020d3c07f80430ab619d41a6836b02da17e46ea81430be22544258862a828708444c340bb81fe000432787bb0da2050c1a6836b0176260c0a441438c9e1ee407f8001008606ac2f88211113e1f1c0cf40ff8002010c0bc817302b6147c1a7834d12e2230403f807702f60c2c14685d70cb201f412581d90e7a03fc4a9819280ef190c34287d30f0e0d34000814305ee01dc0c141438002088c0a1415b82e605e402185ed0002193c3d987b10ebe3f3c052843b02b605ac0b784bf02c618e43cc40a58bda0c2c14685d70cb201f4052824b0fba0f842168381128e179a0b9c17900860004321855b02a606ac28f834f0422227c0b9834d0d0a12c43e987370aca08120d5c43b042207f20bcc0430bda00040e581ab069e05e41a68971118207340118383047623ac41341798002190c0cc834d02f207346268740839b2bd42968aee8357072c02185ed0002193c0d587b30f621df43af8fcf069a0d3c21d86c903ee008c11d85bb0b4618640b18a06839700040218643036a06641a7834d042226744bc8c4d134906d633a855b01aa17b432883030762084c312857300c206cc43141ab8c9e1ecc0cc8d9a8347008c3eb8077847601dc41340bb80020dac327843b1d121ecc3dc87b104761e3c3488fcf0822068c6ea886706ba22dc05d821a83470004021889f03f217c4011419f869a0daa0c5c55f0a8a203a0c2c29107c1060614889a082d30f440b440cf89620f4422d8557118e0ed406741538ca217c42ad8365060618a4312815282f306645158861146105a633a8fd90aad008e03f830b0045058e74e819f0fe9056e0c5837d03160dec50c4153851a10cc22380a503b9052659a8b1b167e14b439040438002010a058c31b051a1cf40f38cf5005e06d2021c34d0086006c11d8b070f6e1dec7e780771615010e1a6801b00860dac0a4823b18861df43cf877b1f9e1aac0588b3b0fd22d320a4c01b0476310c3be867512a205b2058c5ff08ee0d0c3374043869a05240ad816906f20dfc02188d502b605a41bc837f00860c2c2f78af9069e0a340b189aa8087060400d823b0f6e1abc3be87b90c9e05e42f7801b04761edc35787b90c9e1dec7e7877d0496090c18580430cb20614299852702a602c4594807f0a12070457e81bb00d60a341c48a10830b01dc59f417982f202c454e4181803608ec0c08b3b0c0e2c5a0c0c7b70ef63f3c0ef807780ee20ca0b4c15b003608ec21d900d002a16944138169003608ec80683bb0876147c00a85a50c32168c32086870d8a2cec4518b31069e0fd412582430fea26ac59280430aaa10646ff41698776006c11d864116762a6459883f5056234ec59282f7070206ec6b0415b82b6060400d88d50bde19d4109830b0762330c418886b02d1060633a801b0476) (q (ReplayFast.packedGroup 6 0xace09b89a3201e0ac61088580807f14e41fb84c91912144c3188165079a13242d69009056200fc29a42b199e60abe1158032855b0c2c0b1419ba09e1f0c0cd81710581002632986510266196c6b08d47001215cc8b6800681ff024407f42a98bca1cbc2f442a587f2102c48241d583aa06ea150c37b005508ae1158229195e408a08bc9070c32045a14dcb6d0d0a1f8213fc4c304fd0a66149821104f90a4e00082990a4e0a4a14cc0c100023a42149c34d042d0a1606080968503190c3fd427f8a521c52127c07f0a7e105a0f9c9bf00020d3412240eb870619ba01bc03701d506d667981b4824f049c0f940ef81de23120d8c4cb036106a62b081a8829b15840a6424d8c921e2a124c24f16a9027e31d809e846b07d42684217842e2ce20dbc38100fb01f412640df836e1d7c06f421781822d020adc4c902b506ae1e88133096206ac846823482cf2ddc0008166842b242430941198bf20922052c34b166d011613385410a8a08544fd853913ce147c1498a0d13e20a6405280451336280c321868706f609fa052c545042a02944df89f105262834142854113f6283c29c89e70a3e272410b83a71abe1b743b88419032a02fc4cd8a031b360dec14040a5842a1514052841913e20a1413385410a8a08544fd853913ce147c2618d5f042e01144cd83770232280a052c2150a8a0a4c50682850a8227ec507851f053627241d38771014a0a0214dc2670ac20f442f6840f08b90a662a28539042a279c261828504ce15044fd8a0f0a3e1b1436883a713920f442f6858a8527099c2a08545042a27ec29c89e70a3e172c14989f102b20114084899b137e0ddc14c86ad192a280a14cca0f0656025a149c215050a33c404b4285842a15142a089fb0a7215ac4f3421984323312133c2150a8a26144f8826706fa0a02133c2150a8a15044fd8a0f0a72279c26185671406190c28f86831fc21d1c7e78419092a085c2af83d108ba17b447b8a0c842b1514133821485030004122427f917a0912133c5410a8a09fc060851f0c9e1ec47e785390a8a277c6e489fc848b09d44d8415982b228320fbc9630bfe25ba0dac1dd06d9028e14281f6813700045a4800116aa05d404d87cd0c86025c2fd8ce104821e7430982a90489026e0008b4918c6099c33a820d07620a045aa809b034e06d4051836a836b19d41d8820d036a17bc109409b87020d5404d836b0bde054c109409b8bf2026a140c67507620e040f88001169209cc175838d051a0a4c1b5426780022d245a0828116aa099c1398299051a0dac2d386150ad22cda133c0011692099c5aa830b07620a84539426785020e04000826718c62d245aa829b06d617e4752809a853700045a4828105360c2c3bc82a18476338404b429b870200045a4827305260dac146829995fe069c74c860119290a4e000880710ad0a060008b4116920c2c5aa8097048217ec670879d04760a5c4be826884ff27ec1a68001134d09f6000827484f314a42b58e7284eb030437e426d8a42191465b426986962c32133c34b069e000451c42638dfa0f145a4425f850a0e241b8424f80862d1a057cc9b015e329c04c424b809e044c0e881508233190c7f040df897e037a053c0a7058902ee05d811883032f241a6818083ab07c4676418180022c4a0bfcb5506ea2e1a075c27d01d60a020aac8d3030103ee00081d5202a05540a4883e815721245aa409784962e0404b80fb049e098c03e8a8300022d3c323825f184e0df43418fcf091a05fc336407d88660a346d780cd00fa0dc4245859f0155098e12f809704962e0407d824f049a30ec61e8ba7184e358c609424d8bde0a346d780cd0916019c2cf883083ef17c4168810111a105fe2b48c1281f730c41258b810712025c4b182630bde0a341268a110c6e168c31c85b30b620dcc0e98001169e0c54323896315060df432a80fb0dae0eec1a58333141205fc0fb4263987a0e040008b4f0c8e025c61d848d0eda215c3e982730f1e244c1858263174e1f94541837d16d9098e20e8c1281371db43eb869110ae3a8c04d827e8497092c0008b4f06ea30c4609864303ca084461341e5870634ea04bc263049e2a0c12f8c2715ca0dfc61e81e5174e025c24d8001169e191c18a834b141230c449382670666048c226807f0a8a0eec08e426795ca093c541837f00022d3c323870283cb098c1278a83186200045a78315124e190c572837f0cf640a41a5833303ca282212fc001169e0d2c12f4263800230c44938ae5169e0c54323824f15060dfc0fb83bc84bf0844504424b8002092c5a7424f8002093a128c1dd00ed093e5a782070495093611d830b0ef1092e1a58a08814b191c05242498ad61d0c66c407589062022009c01d1cfd000e23d85c300ea1c34009800312420f9203dc33b00f5091e5d3892d1755077e0ef8a9e8283052c0a041e383c631e451c42418bf63f3c35582411065091633d8b6d0dee09061a180d0846f130c2b884a883e714bc0f9410f821e2e5211ac65f04bd022e045809108c508ce4ee80c10fb508be114800104a106160c2892c817f1cf431c80be84471504062421f8962205a10dc99b04f226fa10ccecf133505ee321817a823f047c44a421789ae283a109c38f01f303e441842058ad240e445c41f38e4240dc45c41ab8962156c2a0845b019e07cc0d5858481fb) (ReplayFast.packedGroup 6 0x99413586650c42198c313853f0406035403d83ef0a26081c08284890f4a006a06ac62919e60352063c629018e33cc1e340c784d60994137830906160c44041853f0406199431286210cc6192c313807b04220fbc2898207020a12240f187a5082e031c1dd817b023d0396325804281c717fc68740e198ee123c64540df98ca31dc2e18c8a80cf14bc03340db8636107c1b98381032a1ed2040c08116ad019e2b4806681af0c8449d40198aba082400c408b8ab612c404540d382f2043a068c1ef0875015602a81ce8177015445b40b780aa183205ac05511bd02c602a85fc81370154377409580aa42fa048c25d08a208c46334079807e084403c408981120a9c1558d58811334641518d1a810f0ae4117408590ee17dc05d4083807e015a038ca890bf22a1a02bc057141a01c44e48a0f010627ec6b189f080e3015c5068a030b4e283c038808313f600041228133008a410c4f384bb004223da038c08500020914038898506fa1c6432386550dae0862042c001048a01c44c2837d0e32191c04280870be200041228071130a0df402b8a0d14060c2c1618273012a2212043ca03139200041228071130a0df4323867b0e9a1bac38c811713b1021611d806880e3283c0388057141a020c084821b13360004122837b0c8e19fc35c8d97012d01c60428419103a021c0388201011209cc3f2830705a1022604380850832283c5018071092a020c4fd8057141a27c41ae87351ff9021e042805702b102165078057141a020c4fd85af13e1020e1068985000209141be807980f2280a034c7031989015e5018055141e0004122881900f20dec1be8375133626140f9801f0476025c02b838100d2073c4fd407980aa283c00082450c8e20646cd879f0fa6025c03c892d1066067c15082148103210c1ff406781be075c3b8856e80ab0154060805500020d3444e40638012060202ac95700c601544b6806708221e5c3ca86db0136024446589010ca6093202ac055064a02d4058887b010e1944040884f00ce19d40428089010619a42ac893312020af436584c0810f020c043864b0c9222c4480895701221bcc39c40b18102019c0dc890101221c4c04d88cb02a6238442780850112020c49982bd0ece1b4c26088b1016203842d1823b12ae0f0c225409b8102213c042808706f2437a048c08501121b1415e8932811f111c2f7828d016d0206106806680d32a8c314843280cf2524499808501121c7c36287d90ad225cc49681c880c7000405a4055800222c2020c5630bda129423380a901fd00fe1a5834f013500a62fd829a804f023c04880d701b22df2004c00100120f541dd800500c6030404b8029004e1c9c0a881150226010439e803e8083009c3938001000a00241ea802902a2044c03180c1079a0eec02081bf091a0e0440680c1012e1dec4744041812e00fe47481a718c6402a013c0270052018c06080970012000463183d5079a0eec2ac8055047600fc019822b008101563338029001204cc185818e807f002427385590cce009c01480630182025c0008c63079a0eec29c8133099208ec185803f0266002403180c10052199c2ac830b04760eec076877b0d5a025c24680f904e6399c0338c3e807f00fc020c1a7034500fe14681e7024220c402080d301c9009e014800100120f540028027112205443934029899214e4280813b00120f541e6813300aa00fc014833680ab018c06081330012083404b84c90a72140409d85a500020f341dd8005091a0fdc474877f02621dec318862d01b61aac02a815b0a6a03440bf8253047209cc6468067910e0612031c0050002098a02fd1010591015609d800907aa0f3467982e90335010631690590a26019c1f7830f106100266b0830b1156002402a8c97000a08ec26485370a7204cc00082250dda044413a81bb03aa010407d838106b2015c222826880130c2c6b08667192e04cc161805f059100160048d610cce0c2c0b781330a7222ac0028063026e13244c585ad2012008c29a901907da01a428c40639bce146c3cd40058266001401fc031007d00160048d611122067400488ab1ac222442a981b107da14dc29c8133000a00246b088ab0cce132429b85ad201204cc16380630aa60a1c145819d07da3834228824f00fe09c418680e2807f17bc2d9812e805317bc014808f01ae02041544009801200fc80481330bde1a640f8838f042621ac143838c801300fc2f783cd099216b480480090266192434c8c390e4e0f7409b86590ed60b241148032825f0a2c154403f842204cc8048165025e00fc00d878d034e318c53a827303821b8c2468884825f04cc0b2803f079a13242d68d73037e0f8414481430d0204ba0b2c03f079a13242d682f902ca0f841148c3902850596004803f05f20f3426485ad0a7219240b6822d006613e40b282a5032505b6804816d02ca04dc6b781ed154905b601f82f902d9068e0d181c1984230340f28b7a81b707dc4718959126a036c4b7419b80660764750403fa01214e409983f703f600fc0e08573033507061e6853907ee07ec01f81c1055a0f348048282838313242d6900902661c9c33382c700c60aec1b382eb071a0a2467f8032807f14e41fb81fb079a13242d69009081a00fc1588c490b0203642b981c1055d0ac601f853907ee07ec1e684c90b5a402415985730561)))) (q (q (ReplayFast.packedGroup 6 0xc8465780d6800703ec00d807b00060034007827101aa08ec03d806f02ea451c34d868f0cba01ec1cb83810422192c01780c111420304324864b069a085c58a852d12cd00be03d865d072e0e041038175012e0d4c18a802f14fa00e41be833310ba1c02017c07b0cba257c1cb401b80f6003c138823b0c96092432480d50de203041038285062a2a24424837d039500360078c65001a315c06a81890035003606a800d001e31940c6801b868e3162006c01b005e31d43248c8309b600345ed84f30531006e01b8c5701aa000c63f802f18ea00d463d843f0cc6199422e801b0c1e322c03d865d0c92011c1e9820f04220e5c2798061073e034c0708c87190613fc0c68c58806f0354001802f003631fc3078c8b00f619741e9820f072e01840c8816a806b006c0018c7f0c1e322c03d865d0eea0e5a017c0030cca198c01a802f081200dc641803d08c500be00d802f00b200d46298043000631fc324803b0486012421e844102ba115463d404980f6198c01a800318fe006c07a802f18a60164021800f18ca0b3c18086ff0d4a00ec162876f084e11ac645825918f5010e14e82a3045e31a201ec0d518a6000c63f801b00f61924331860f191609641628c69054601b4108803d15b500de01780d5000631fc32483f718ee11b42048c83006a314c00d800f18ca0b3c03d865d0cc6192c064815d1436115414e82c518f611043b7820f04220e5c101860f02e2034c645849107cd00d606a8035000631fc0298c7b08d600bc02c801b001e3194167807b0cba198c02182b700921dbc21e8036809300bc001805900860adc02986630c4a17a400d8c7f0c1e180c6454037840e084c1cb4035805e016414e8048805f003c039401b8036081c06a401b803601ec0078d390c92192c1388c8102220d1c66d401b81aa000c03d8d8118da003c69c806f007e014400d8cbf0c9600bc02e8025006a01d41a1834d12ce2d0a00dc07b1946006c34b867d0cf2199432481bd03b603dc17d803701de0a746ba843d1afa0eb40648961057e3624044846f013620446b8402f840e1924325802f004a1be2017c07b197e19240178bda80a301ec65f86490c960354028820701560174017c00300f63604324802f093208440c0405d8072000c03d800f1a72011c1a08271097a08ec09a8096807319247788bd0805f01ec6368039000601bc00d869500ba003c69c804706860d1c2798d7119b6253c4238097005e041c67d825704aa0bfc05b8d8907be0f046bc4051840e000c03d8c6d00de006c34a9075001e34e432e86490c96011c138802509e6014437880430762084415b838101f235644b382d480eb19243258249179e04b453d40358a460032007c003006a003c03d8d8100de098469581eb0d3a114484d823f1acd003e1308451001e01ec33182c300061994312865d0c9603541f183d3072e083c1038211003a00b40b98cdd007a078c10e903f01d100f632580c12065003e1308451007a003a024c0d50087081c66e403d80f6198c22882c30cba0f8c1cb801d04b607c44598090806b000c63f807b18da1894331826118c2114463482c3053e00f464582f1006900f6307803b95d6039456e401b807e451a00cc0431041003e03d80891946326414f8c9e8007103c31286210cc6189c001848108fe121424184af09ee144c007829913ba12346f2400f8006120c31086270c4a11fc25784810a26198c24284f71bbe376c24680e50fb5000e042803d00061994331800f1a5a10141fe8dad0032353c0828d7f0091006601d807b1b0a027434a90171b7e0e6c33c80f100ba188431382cf0e4a02c46ef8107073e376c2898479129e0254061816119d5003e1fe803d000601ec32480190036003c138804985de040c0f880e68037006401e81fb107e101401e800300f619943318d7f04160b4200cc003007a09dc03d86250cc612dc00d81ff02e2179400c820b00e9006e25b8085007a000c03d86250c42198c3138513003607c40d981570bca0bbc024829901e212346c64085807a0ff4065827707fa032c0458405190600f433286250c42192433186271916037c177810508a212c42598d7f0bca01d42898084819731dc64186250c42198c313847f090a120c25584af18f613dc6438513052613d4452408b9906192406a82850422306a039c07b04e1012630180030c42189c20283fd081e012428980730d2a405c045848d053236fc4258d4e8117370c6ef8db30c46379200dc6650cc6032c06c8027003212e42028d7e803318a4679807b02c61924331864b0116006400d80f2809303fc63a804918c100f603d865d072d000e01e840518ea00fc03d83fd1b4e09846a080031b660f4c087403d84c2035410881130c4a198c01e848108fe120c27b83e7081e08cc6ed8de50532123201ec07b01aa197410383d30c9600fc0818397092a189433181b3020a07742f2843d07fa00f424680c10dc2038c2fc8c2e807b01ec31f864b1b1a322c6aa8dc301e200f4182839b079203040d383a282270eec3328663090a04146bf810f80f6197414a410581aa084441f40ff807a00ec69040fb80fe035207cc5a9027901ee06a838f04f6084403d86490c9606340e1857b0466376c6658155065e09ac69740ed970e17e45c240d58c96031e01f827500ad01ee32580c704ea031c188830b0612) (ReplayFast.packedGroup 6 0x445c2800f00122fe41408032803b00dc002800f041a30ac0088b850c8e0dd40f24011800a00a45d4800f001600441068c2b110e00041b5802d00ae30fc24d801d17b2002413f8bf8805b081c0084029800a004432982070052015a008c005002200b46154011800a00041b58a870c8e0df41a5805700220654007896f0ad234ec1c0836f064200fc0fc810b0a3e204c5d4849d187d00fe002800106d6191c543837d0016195436b86d3062a0ccc11d83b10cbe05a2008c00500020dac543837d0c8e004432a86d3038900b6000802c80230014543800106d6049402b8211000a00041b58a8706fa191c005812b001e0a744b48c2b110e195434186870da640bc36881c71a761c7c2c78387070a004201ed02f128100a6002800f0016004c0068c2b17b2019c0938a8680170014000800b170a0dac0148a870c8e313c0074029841a0014005802900020dac3238ae9170a0ddc44390c280170004002800b185600b61b580050059002e01b80050b0e0424005803d03f2001418a864715d219ec814803e807b001401e403f866608f4019403d8b0e04240058a8715d2191c18a834b00ae00cc11e86550dae0ccc0918c3f001a099c03f8ba90fc60472016c211005900ee002848c804b01ac04740158ab60052002c001007e0d3412280050422085a002c03b007a00941a68249037a0304582849b000a2c8c29385c107ea04646ad838103de07841b54005807e0d340028244807b00ec0de8025069a092401f82450182190449786850f3e084410b8b430bf603f414b815e804b00f41a6803f048a084410b800d007606f40608025125e218201ec34d007e09141088217001a0304012852d11320a74124803b037a193c3dc87b10d223f3c05d836b018209245a1851112ce06dc57b403b80760d3401f8207048900ee1a680c1146500e60d681af015a17c43f2805f014500de000836a804b000458a40058422081c0128037000a1e3449786f10e920d3407e8b42806f000410380250e9200041038025069a2c542968711006b15a400740078616195c32883970c06001a019c0830002081c53e821111de30dc5a4837d18c6008c6ae40319fc208846ae402f8002031a009c5f10ab6004a014c3831709007629781290409000e001813e802f000c0cb401580060d7a009c00306050036009800d04f9004e041800d802e004c006800f0abe04cc2a28761028e048c00e85f10bda0664014819918c61a1c34186c50c0200bc00a821714722bfc4018b2a802b19ec3758683002a2ba418a89b8805f30d45a48a7d16f60c5c56f4029853210ea00ec01d069a00a200ec0290ec2051c00b80130c820f440a2801d0132106400681990abe151427484bb001e04cc41a8fe0805300343b081470026005c0078029042e28e41b18afe8053004c1e88761028a007404c8419001a051c0cc855f0a8a13a425d800f0c8e3f8400b813313b900762af83d11afe062c2a284e909761d840a38017002600340998233003a00a4060829901a100a6631800f034e1b8c0e086870b4e1b147ee8551006e430c1ad80ec803b005c09983d10abe1514274863709760a2c0be83a90bea1064119800f0a9e006e36287d90cd9005e00d8211002d006e32f85f10bda033a00bc2230abe087c0278541002600040a44013917a0f446a980c6801b0034009801b07a202e4025855f1afe13bc2388637099a00a400b802f015a0074084402f9afe326c03b829102e500a62af83d109de18ec23880b90096040405484ab1936076c2e2828f0369006e2af83d1001a004c05c8d7f0276052c00d81a9028200cc01480ad021210bc09c806b07f500a6006855f07a2004c05c8d7f003606a420780b28037052c1e880b90096157c6bf80310036326c00ec02904a1006e05681d101ae0422009c00d07a2354c35e822309621b94026813b0082092c06b400d87a2004c2a082230036155c02d85f1034a268c266800d00c9004e09980390be2004c0608299087600044974013807217b42f8813313ba00ec02b80350c8600bc00e851f00260312017c00103c5007634287710fa600bc2c687cb1855004e01c85ed00760f442f8855f09d218ec04f89a1003a004c0438456807704cc4ee80390be2003c1e8855f0a8a1d840a2814709d2016c63181e309761a1c34186c51f9e15440ca8547037d00e6099803913ba0004631803b010500360a7855f1afe1ff400689a3015d00ee2af83d11afe003c2a28761028a062c27489a30976078c0c38098807304cc06086410abe0f446bf82990c9e1d5c000827d0ec2062c4d1892f0cf500d661b8c35184209e45f9402f8b1a30b2007c00f018200ba007c00f007e081c02b402d8696015a014c4ab0399008e2fd8096801f00040078689005a00d459b8a6d062a3034011802915a208f401c8c050cf640a4052833300ae0114091807f0ec204743f18b9c807300d400080a50422015a014c035005a008c0008689001e00240148c170bf201e401bc9dd1ab900a601a802300122f9401680010d12003c0dc8c051a8a025a011c03500022cdc6068a6d177e00b40078689025a0c5433d834b2052015c199823b047a2b44011865f0052025a01ac025005f00042e6402d9832009460540298c8600a200dc1ab0445003e000800f06fa2cbc007837d004a2cda007ca6d069a28ba006c02d0522)) (q (ReplayFast.packedGroup 6 0x3600680048023013c0458005006616940008c63001a00440058683003209244b2800e80330004008808b18c617ec6ae8017800a00241194011800a0034045800100120074012800706ea004401080971aa100460008025003a005402a400b81160014004805f00de07f403940058002002c01280010022013c002806d1082085c342856b0fa600e433640118032002e0028001000d0016014801b000a0114005801f007e005c19280850c8e00b432a823b0da6333c43c400b8052006c0028045009e00440208325003e0214323800b0cfe1ae41858033005a0d7411d827305820e94049804700420682002c00506fa009c008804f0006007c02a4005809e191c32a867b0dae1d34011800503020c54199800f097e3594015869e8047191c0088023006a3572013c029009e007c3238325010e012c00c8459004d00a604d829d00320dec0278647002200a40c080751a8a022a014c01f053a00640188029009e125c1bd826c80630dec323812d00a2134a016c01b003e005c02b4005803e013c002401b8c8e0dd434287d30035009e00f8325009a02543d780368037006c008402182ce126c023401f864a081c06340118022000400ec24906fa00540294011803a005402780490022191434386c1003e01cc3d781230eaa024200fc0110c8a013c0248683205e007400c800f0ad212fc46d8b57007a10640ca8313017e00c4005401d80860044322804f0092079400740038006125c038800b003e00a466c87d30f1e00cc1ae800f1ac6008402c800d0039007e001801f092d00861398645000616bc2b484bf01b61744010401f8016000c038801f04e6002400e86450066169c0078569097e036c010c7cb004200b200fc01f0d721f5c01a866c803f0d740194019802a009c00f800901060c9404386470cf640a400c40578c8e01a2028d029198900ae2db8032804f007c19280870c8e1a0c04582410065007e000804f010e003c10b800910821a0c7e7805104910026027800100110066012801900650026004802518c600cc045801f0246003433d80132052009c00cc019198a0922013c08b00660094631867f0d221c5c02b4025802a021a00fc0090a7213243a7850100660eec0008087126e022a00dc02301d5005e01f812d00810056103802e8027012c0158216800708340078015003e002c0098003002a012402e841d0ad200cc2d386430036187418987f506de1b141c087d910d9004e0018015002601dc00b4003802a00942f8800300260e540b78016804b00540198025001617e4013805b083a3524489854d00de1e4400486eb0e9a01fc0c08c7d1aca08ec09183310eb2001a013c00b0066169c32185691ac6009c02f800900d612fc03082730c2901862b4837106e60e041898762804f358c26180890fa61e3c3d483910ba9009600a801f8bde0a3439e802706e218e404740158066065400a80490616007c02d8025001617bc146886b014e1a02012c5a7023617e420e807b1c6a018a00ac0330c8606540128007002a002c2d38061003f0c2c00f4061801615a418a801b1ac617e43e588150fa6017c3af80091b7a01aa00dc05d083a12a411b84bf00e6002400840158ad2065400a80cd1b5e10642fa801b0e3d00560468015011d00960d78195011a0c6c1138061004a10ca030c0610ad2002c03c87d30ebe36f4878806700c901e601985a7063615a43e5886d00ba0e041b68273029a02040084067883a1c7c6528db500c601ba00bc2010006097c1ca839305a213b2009c28d0bde194c05685630fca005c009406580be0024035406183ea0c6c2f88563015a089c67280bd11a212ac259823500c2039c0b882e50fc901860d98cf480af019404c806106f60c540e5404f842200ba01cc0230491007e0468038802b02340e940139ae60372003c24900f2003c0098085041a085c2b4800700c2126c6a8808a8027001c030800f0066027400f804f001605dc4bd4007801e17c4003801f001601f400a8216800f003c04280070026085c006804f00ce081c02b409d80c200cc00f800b02ee169c004806d0142003a03ccc630d0a1f4c3cf80330cf61bdc14e8079011616942fd819f0b8e20cc496861305b607a405a40518ad224b4045402d805a15a403e89ad0016007c028407d80fa013c25f88410ad200cc2d387cb0c2a1f4c139875f0f520c645ab83131a16014203ecd63001a018200fc249003e015618585d7047600cc045895f00f9007e14e80790066083400f821704760154045409b847a00ca044c56b01110266030823d00c900160028a76806700140194023800a008a04bc00516cd01c6002807080af001402b4095800a077a048c0050155022e0028096811300141234087800a078a042c005034d020e002884880ff0014086407b800a34a203cc005115901de002897480eb00145dc4073800a2fea037c00517dd01b60028b2a80d700145ca4065800a2ad2030c0051619017e0028b9880bb00145d5405b800a2e8a02cc00514a5014e0028a8880a3001457f404f800a2c72026c0051581012e0028ada809300146164047800a2d6a022c005155d010e0028b86808300145b1403f800a292201bc005159100b60028a3880530014534401d800a2982008c00517b5002e002800f00222e1400e8a8700162f643228c4e80170014005801d150e) (q (ReplayFast.packedGroup 1 0x14008804f002a00ec0068009000e00741be80028013318c019808b010e002c0c18012800b0044027803b000a00240008c63040e003c042807b1ab9) (ReplayFast.packedGroup 0 0x5e013c00880010076318c00b8d5d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35765 : (runProg 6 (evenMask 217) (s35765,get4 s35765 0) p35765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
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
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h54 h63 h64 h80 h84 h94 h96 h100 h109 h116 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35765 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4020 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 (R u80 Z787 80) 96),(R (R Z4891 u114 114) u120 120),(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5819 u109 109),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2848,Z6748,Z2848,Z2848⟩⟩,⟨⟨Z194,Z4269,Z194,Z194⟩,⟨Z1047,(R (R Z5048 u115 115) u120 120),Z1047,Z1047⟩,⟨(R u71 Z2010 71),Z6012,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3322,Z6924,Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4583 u124 124),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1205 u20 20),Z5363,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2212 u59 59),Z6264,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3563,Z7259,Z3563,Z3563⟩⟩,⟨⟨(R u28 Z560 28),(R Z4746 u115 115),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1553,(R (R Z5579 u115 115) u124 124),Z1553,Z1553⟩,⟨(R (R Z2451 u109 109) u127 127),Z6514,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3780,Z7659,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z827 1),Z4933,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1888,(R (R Z5841 u114 114) u124 124),Z1888,Z1888⟩,⟨(R u121 Z2949 121),Z6810,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z287,(R Z4295 u115 115),Z287,Z287⟩,⟨Z1078,Z5225,Z1078,Z1078⟩,⟨Z2050,Z6056,Z2050,Z2050⟩,⟨Z3372,Z7010,Z3372,Z3372⟩⟩,⟨⟨Z436,(R (R Z4630 u109 109) u115 115),Z436,Z436⟩,⟨(R u121 Z1279 121),Z5383,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2243,Z6370,Z2243,Z2243⟩,⟨Z3642,Z7331,Z3642,Z3642⟩⟩,⟨⟨Z615,Z4789,Z615,Z615⟩,⟨(R u1 Z1672 1),(R Z5735 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2501,Z6588,Z2501,Z2501⟩,⟨Z3828,Z7718,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4099 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z888 u20 20),(R Z4973 u114 114),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1928,Z5874,Z1928,Z1928⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6870,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4402 u115 115),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1123 u94 94),(R Z5275 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2091 57),Z6128,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3443,Z7114,Z3443,Z3443⟩⟩,⟨⟨Z479,Z4659,Z479,Z479⟩,⟨(R u28 (R u27 Z1343 27) 28),(R Z5401 u124 124),(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨(R u100 Z2279 100),Z6418,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3689,Z7516,Z3689,Z3689⟩⟩,⟨⟨Z658,Z4849,Z658,Z658⟩,⟨Z1720,(R Z5768 u114 114),Z1720,Z1720⟩,⟨Z2629,Z6644,Z2629,Z2629⟩,⟨Z3873,Z7837,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4220,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5019 u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1973,Z5974,Z1973,Z1973⟩,⟨(R u126 Z3202 126),Z6897,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4547 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R Z5303 u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2161 u46 46),Z6200,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3505,Z7209,Z3505,Z3505⟩⟩,⟨⟨(R u27 Z512 27),(R (R Z4703 u115 115) u124 124),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R Z1469 u61 61),(R Z5548 u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2393 126),Z6468,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3737,Z7602,Z3737,Z3737⟩⟩,⟨⟨(R u7 Z719 7),(R Z4871 u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1782,(R Z5792 u109 109),Z1782,Z1782⟩,⟨Z2761,Z6700,Z2761,Z2761⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4026 u114 114),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u80 Z797 80),(R (R Z4896 u115 115) u124 124),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z5824 u109 109) u114 114),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6756,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4276,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,(R (R Z5054 u120 120) u124 124),Z1054,Z1054⟩,⟨(R u71 Z2018 71),Z6020,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3326,Z6963,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z392 1),Z4594,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z5369,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2224,Z6272,Z2224,Z2224⟩,⟨Z3585,Z7264,Z3585,Z3585⟩⟩,⟨⟨(R u80 Z573 80),Z4770,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u96 Z1581 96),Z5708,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2459,Z6522,Z2459,Z2459⟩,⟨Z3787,Z7673,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4068,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),Z4941,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1897,(R Z5847 u120 120),Z1897,Z1897⟩,⟨(R u121 Z2953 121),Z6814,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z291,(R Z4301 u120 120),Z291,Z291⟩,⟨Z1087,(R Z5230 u115 115),Z1087,Z1087⟩,⟨(R Z2055 u36 36),Z6072,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3378,Z7024,Z3378,Z3378⟩⟩,⟨⟨Z456,(R Z4635 u109 109),Z456,Z456⟩,⟨Z1293,(R Z5387 u120 120),Z1293,Z1293⟩,⟨Z2249,Z6380,Z2249,Z2249⟩,⟨Z3651,Z7364,Z3651,Z3651⟩⟩,⟨⟨Z624,(R Z4793 u114 114),Z624,Z624⟩,⟨Z1680,(R Z5748 u124 124),Z1680,Z1680⟩,⟨(R u57 Z2515 57),Z6604,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3835,Z7727,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4107,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z901 84),(R Z4977 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5918,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6882,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4412 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1128 u94 94),(R Z5283 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2112 121),Z6152,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3449,Z7141,Z3449,Z3449⟩⟩,⟨⟨Z483,(R Z4667 u124 124),Z483,Z483⟩,⟨(R u27 Z1358 27),(R (R Z5406 u114 114) u124 124),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2291 u124 124),Z6426,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3707,Z7541,Z3707,Z3707⟩⟩,⟨⟨(R Z677 u46 46),(R Z4857 u124 124),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1735 u36 36),(R Z5772 u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2637 u52 52) u59 59),Z6656,(R (R Z2637 u52 52) u59 59),(R (R Z2637 u52 52) u59 59)⟩,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4224 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5027 u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1977,Z5982,Z1977,Z1977⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6904,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z334,(R Z4560 u109 109),Z334,Z334⟩,⟨(R u71 Z1167 71),(R Z5308 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2183,Z6216,Z2183,Z2183⟩,⟨Z3521,Z7221,Z3521,Z3521⟩⟩,⟨⟨Z532,(R Z4713 u124 124),Z532,Z532⟩,⟨Z1487,(R Z5559 u109 109),Z1487,Z1487⟩,⟨(R u63 Z2404 63),Z6476,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3752,Z7618,Z3752,Z3752⟩⟩,⟨⟨(R u7 Z725 7),(R Z4876 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,(R Z5797 u115 115),Z1791,Z1791⟩,⟨Z2770,Z6713,Z2770,Z2770⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4031 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 (R u80 Z803 80) 96),Z4921,(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨(R u100 Z1862 100),(R (R (R Z5829 u109 109) u115 115) u120 120),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6761,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4284 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1067,Z5199,Z1067,Z1067⟩,⟨(R u71 Z2023 71),Z6030,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3335,Z6974,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z415 65),(R Z4599 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z5374 u109 109),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2233,Z6284,Z2233,Z2233⟩,⟨Z3594,Z7275,Z3594,Z3594⟩⟩,⟨⟨(R u80 Z585 80),Z4777,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u96 Z1641 96),Z5713,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6572,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3805,Z7682,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4082,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),Z4945,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1909,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1909,Z1909⟩,⟨(R u121 Z2957 121),Z6825,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z295,(R Z4307 u124 124),Z295,Z295⟩,⟨(R Z1102 u54 54),Z5264,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u100 Z2067 100),Z6084,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3386,Z7046,Z3386,Z3386⟩⟩,⟨⟨Z462,(R (R Z4642 u109 109) u124 124),Z462,Z462⟩,⟨Z1305,(R (R Z5392 u109 109) u115 115),Z1305,Z1305⟩,⟨Z2258,Z6392,Z2258,Z2258⟩,⟨Z3666,Z7384,Z3666,Z3666⟩⟩,⟨⟨Z637,(R Z4797 u124 124),Z637,Z637⟩,⟨(R u65 Z1695 65),(R Z5755 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),Z6620,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3858,Z7776,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4116 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z915 u114 114),(R Z5009 u120 120),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1954,Z5950,Z1954,Z1954⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6888,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4524 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R (R Z5290 u109 109) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),Z6172,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3456,Z7176,Z3456,Z3456⟩⟩,⟨⟨Z487,(R (R Z4682 u114 114) u120 120),Z487,Z487⟩,⟨(R u28 Z1410 28),(R Z5412 u120 120),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6436,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3716,Z7565,Z3716,Z3716⟩⟩,⟨⟨Z683,(R Z4862 u114 114),Z683,Z683⟩,⟨(R u100 Z1749 100),(R (R Z5777 u114 114) u124 124),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2738,Z6672,Z2738,Z2738⟩,Z3881⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4230 u114 114),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5037 u115 115),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1987 7),Z5994,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z6911,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4566 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),Z5331,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2188,Z6232,Z2188,Z2188⟩,⟨Z3531,Z7226,Z3531,Z3531⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4722 u120 120) u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1497 u94 94),(R Z5566 u114 114),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u63 Z2413 63),Z6498,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3759,Z7626,Z3759,Z3759⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4881 u109 109) u124 124),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1817 u115 115),(R (R Z5802 u114 114) u115 115),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u126 Z2818 126),Z6719,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4041 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R Z4929 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R (R (R Z5835 u109 109) u120 120) u124 124),Z1871,Z1871⟩,⟨(R u57 Z2945 57),Z6795,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z268,(R Z4289 u114 114),Z268,Z268⟩,⟨Z1074,(R Z5203 u115 115),Z1074,Z1074⟩,⟨Z2038,Z6046,Z2038,Z2038⟩,⟨Z3353,Z6987,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z424 65),(R Z4622 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5378,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2239,Z6354,Z2239,Z2239⟩,⟨Z3620,Z7289,Z3620,Z3620⟩⟩,⟨⟨Z602,(R Z4781 u120 120),Z602,Z602⟩,⟨Z1659,(R Z5723 u124 124),Z1659,Z1659⟩,⟨(R u80 Z2493 80),Z6578,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3821,Z7701,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4092 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z859,(R Z4950 u124 124),Z859,Z859⟩,⟨(R Z1922 u109 109),(R (R Z5863 u115 115) u120 120),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u121 Z2962 121),Z6858,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4392 u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1109,Z5270,Z1109,Z1109⟩,⟨(R Z2080 u120 120),Z6108,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3422,Z7062,Z3422,Z3422⟩⟩,⟨⟨Z472,(R Z4651 u114 114),Z472,Z472⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5397 u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u100 Z2270 100),Z6406,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3674,Z7492,Z3674,Z3674⟩⟩,⟨⟨(R Z650 u109 109),(R Z4820 u114 114),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1706,(R Z5759 u124 124),Z1706,Z1706⟩,⟨(R (R Z2581 u52 52) u54 54),Z6632,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3862,Z7793,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4214,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),(R Z5015 u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1965,Z5962,Z1965,Z1965⟩,⟨(R u126 Z3197 126),Z6893,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4535 u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R Z5295 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2145,Z6188,Z2145,Z2145⟩,⟨Z3491,Z7184,Z3491,Z3491⟩⟩,⟨⟨Z491,(R (R Z4688 u114 114) u124 124),Z491,Z491⟩,⟨Z1455,Z5538,Z1455,Z1455⟩,⟨(R u126 Z2386 126),Z6450,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3727,Z7585,Z3727,Z3727⟩⟩,⟨⟨Z696,(R Z4866 u124 124),Z696,Z696⟩,⟨(R Z1763 u114 114),(R Z5784 u124 124),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6688,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3885⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4243 u120 120),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1032,(R Z5043 u114 114),Z1032,Z1032⟩,⟨(R u7 Z1995 7),Z6004,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3318,Z6916,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4575,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1186,(R Z5335 u115 115),Z1186,Z1186⟩,⟨Z2198,Z6248,Z2198,Z2198⟩,⟨Z3546,Z7242,Z3546,Z3546⟩⟩,⟨⟨(R u28 Z549 28),Z4735,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u62 Z1510 62),(R (R Z5574 u114 114) u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2434,Z6506,Z2434,Z2434⟩,⟨Z3763,Z7637,Z3763,Z3763⟩⟩,⟨⟨(R u71 Z746 71),(R Z4886 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1848 100),(R Z5812 u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2827 63),Z6726,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4022,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 (R u80 Z790 80) 96),(R (R Z4892 u114 114) u124 124),(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z5820 u109 109) u120 120),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R (R (R Z2872 u115 115) u120 120) u127 127),Z6751,(R (R (R Z2872 u115 115) u120 120) u127 127),(R (R (R Z2872 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4271,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R (R Z5049 u115 115) u124 124),Z1049,Z1049⟩,⟨(R u71 Z2012 71),Z6014,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3323,Z6926,Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4584 u124 124),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1206 u32 32),Z5366,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2220,Z6266,Z2220,Z2220⟩,⟨Z3566,Z7260,Z3566,Z3566⟩⟩,⟨⟨Z561,Z4747,Z561,Z561⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z5581 u120 120),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R Z2452 u127 127),Z6516,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3782,Z7661,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4058,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z828 1),(R Z4934 u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1893,(R Z5843 u115 115),Z1893,Z1893⟩,⟨(R u121 Z2950 121),Z6811,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z288,(R Z4296 u115 115),Z288,Z288⟩,⟨Z1079,Z5226,Z1079,Z1079⟩,⟨(R Z2052 u36 36),Z6058,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3373,Z7011,Z3373,Z3373⟩⟩,⟨⟨Z440,(R (R Z4631 u109 109) u115 115),Z440,Z440⟩,⟨(R u121 Z1280 121),(R Z5384 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2245,Z6374,Z2245,Z2245⟩,⟨Z3644,Z7337,Z3644,Z3644⟩⟩,⟨⟨Z620,Z4790,Z620,Z620⟩,⟨(R u1 Z1674 1),(R Z5736 u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2507,Z6592,Z2507,Z2507⟩,⟨Z3829,Z7719,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4100 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z891 84),(R Z4974 u115 115),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1931,Z5878,Z1931,Z1931⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6871,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4403 u115 115),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1124 u94 94),(R Z5277 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2095 57),Z6136,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3445,Z7122,Z3445,Z3445⟩⟩,⟨⟨Z480,Z4660,Z480,Z480⟩,⟨(R u28 (R u27 Z1346 27) 28),(R (R Z5403 u114 114) u115 115),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨Z2281,Z6420,Z2281,Z2281⟩,⟨Z3690,Z7518,Z3690,Z3690⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z4853 u114 114),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1729,(R Z5769 u115 115),Z1729,Z1729⟩,⟨Z2632,Z6650,Z2632,Z2632⟩,⟨Z3874,Z7841,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4221 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1002 84),Z5022,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1974,Z5976,Z1974,Z1974⟩,⟨(R u126 Z3204 126),Z6898,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4548 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R (R Z5304 u115 115) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2162 u46 46),Z6208,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3506,Z7215,Z3506,Z3506⟩⟩,⟨⟨Z515,(R (R Z4704 u115 115) u124 124),Z515,Z515⟩,⟨(R Z1470 u61 61),(R Z5549 u124 124),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2394 126),Z6470,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3738,Z7604,Z3738,Z3738⟩⟩,⟨⟨(R u7 Z720 7),Z4872,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1787 u36 36),(R (R Z5793 u109 109) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2766,Z6705,Z2766,Z2766⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4027 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 (R u80 Z798 80) 96),(R Z4898 u120 120),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R u100 Z1859 100),(R (R (R Z5825 u109 109) u114 114) u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R (R Z2876 u115 115) u120 120) u127 127),Z6757,(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R (R Z2876 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4278,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1056,Z5194,Z1056,Z1056⟩,⟨(R u71 Z2019 71),Z6026,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3327,Z6965,Z3327,Z3327⟩⟩,⟨⟨(R u1 Z398 1),Z4596,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z5370 u120 120),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2225,Z6276,Z2225,Z2225⟩,⟨Z3586,Z7266,Z3586,Z3586⟩⟩,⟨⟨(R u80 Z577 80),Z4774,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u96 Z1582 96),Z5710,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6524,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3789,Z7674,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4077,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),Z4942,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1898,(R Z5848 u124 124),Z1898,Z1898⟩,⟨(R u121 Z2954 121),Z6815,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z292,(R Z4303 u120 120),Z292,Z292⟩,⟨Z1088,Z5231,Z1088,Z1088⟩,⟨(R u100 Z2057 100),Z6076,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3382,Z7031,Z3382,Z3382⟩⟩,⟨⟨Z457,(R Z4636 u109 109),Z457,Z457⟩,⟨(R u28 Z1299 28),(R Z5388 u124 124),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2252,Z6382,Z2252,Z2252⟩,⟨Z3661,Z7366,Z3661,Z3661⟩⟩,⟨⟨Z625,(R Z4794 u115 115),Z625,Z625⟩,⟨(R u65 Z1689 65),(R (R Z5750 u120 120) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2516 57),Z6612,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3837,Z7729,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4108,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z902 84),Z5005,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5926,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6884,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4415 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,(R (R Z5286 u109 109) u114 114),Z1129,Z1129⟩,⟨(R u121 Z2117 121),Z6158,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3451,Z7158,Z3451,Z3451⟩⟩,⟨⟨Z484,(R Z4668 u124 124),Z484,Z484⟩,⟨(R u28 (R u27 Z1397 27) 28),(R Z5408 u115 115),(R u28 (R u27 Z1397 27) 28),(R u28 (R u27 Z1397 27) 28)⟩,⟨Z2310,Z6428,Z2310,Z2310⟩,⟨Z3708,Z7552,Z3708,Z3708⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z4859,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u100 Z1739 100),(R (R Z5774 u114 114) u115 115),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2719,Z6660,Z2719,Z2719⟩,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4226,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5033 u109 109) u120 120),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1981 7),Z5984,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z3231 63),Z6908,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4562,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R (R Z5310 u120 120) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2185,Z6218,Z2185,Z2185⟩,⟨Z3522,Z7222,Z3522,Z3522⟩⟩,⟨⟨(R Z540 u91 91),(R Z4714 u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1490,(R (R Z5561 u109 109) u115 115),Z1490,Z1490⟩,⟨(R u63 Z2407 63),Z6480,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3754,Z7619,Z3754,Z3754⟩⟩,⟨⟨(R Z728 u16 16),(R (R Z4877 u109 109) u114 114),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R u100 Z1792 100),Z5798,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2771,Z6714,Z2771,Z2771⟩,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4034,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 (R u80 Z804 80) 96),Z4923,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R (R Z5830 u109 109) u115 115) u124 124),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6770,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z247,Z4285,Z247,Z247⟩,⟨Z1070,(R Z5200 u109 109),Z1070,Z1070⟩,⟨Z2024,Z6032,Z2024,Z2024⟩,⟨Z3341,Z6976,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z418 65),(R Z4603 u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5375,Z1235,Z1235⟩,⟨Z2236,Z6292,Z2236,Z2236⟩,⟨Z3595,Z7278,Z3595,Z3595⟩⟩,⟨⟨(R Z596 u92 92),(R Z4778 u114 114),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u96 (R u80 Z1642 80) 96),(R Z5714 u120 120),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u80 Z2484 80),Z6574,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3806,Z7684,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4083,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z853 65),(R Z4946 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1918 u109 109),(R (R Z5857 u114 114) u120 120),(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨(R u121 Z2959 121),Z6833,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z296,(R Z4308 u124 124),Z296,Z296⟩,⟨Z1103,(R Z5265 u120 120),Z1103,Z1103⟩,⟨(R u100 Z2069 100),Z6092,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3388,Z7047,Z3388,Z3388⟩⟩,⟨⟨Z464,(R (R Z4643 u109 109) u124 124),Z464,Z464⟩,⟨Z1313,(R Z5393 u109 109),Z1313,Z1313⟩,⟨Z2261,Z6398,Z2261,Z2261⟩,⟨Z3670,Z7387,Z3670,Z3670⟩⟩,⟨⟨Z646,Z4815,Z646,Z646⟩,⟨(R u65 Z1698 65),(R Z5756 u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),Z6626,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3859,Z7782,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4191,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,(R Z5010 u124 124),Z917,Z917⟩,⟨Z1956,Z5954,Z1956,Z1956⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6889,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4528,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R Z5292 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z6180,Z2136,Z2136⟩,⟨Z3458,Z7177,Z3458,Z3458⟩⟩,⟨⟨Z488,(R (R Z4683 u114 114) u120 120),Z488,Z488⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),(R Z5413 u124 124),(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6440,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3718,Z7569,Z3718,Z3718⟩⟩,⟨⟨(R u80 Z689 80),(R Z4863 u115 115),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u100 Z1751 100),(R Z5779 u115 115),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6674,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4231 u114 114),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1023,Z5038,Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z5996,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6912,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4567 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R Z5332 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2189,Z6240,Z2189,Z2189⟩,⟨Z3533,Z7232,Z3533,Z3533⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4723 u120 120) u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1498 u94 94),Z5568,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u63 Z2417 63),Z6500,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3760,Z7627,Z3760,Z3760⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4883 u114 114),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u100 Z1845 100),(R (R Z5805 u114 114) u124 124),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2821 u114 114) u120 120),Z6720,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4042 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z4930,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1876,(R (R Z5838 u114 114) u115 115),Z1876,Z1876⟩,⟨(R u57 Z2946 57),Z6800,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z269,(R Z4290 u114 114),Z269,Z269⟩,⟨Z1075,Z5204,Z1075,Z1075⟩,⟨Z2044,Z6048,Z2044,Z2044⟩,⟨Z3355,Z6988,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z427 65),(R Z4623 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),(R Z5379 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2240,Z6358,Z2240,Z2240⟩,⟨Z3627,Z7314,Z3627,Z3627⟩⟩,⟨⟨Z606,(R Z4782 u124 124),Z606,Z606⟩,⟨(R u1 Z1663 1),(R (R Z5726 u109 109) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u80 Z2495 80),Z6580,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3823,Z7706,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4094,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,Z4968,Z864,Z864⟩,⟨(R Z1923 u109 109),(R (R Z5864 u115 115) u124 124),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u121 Z2963 121),Z6863,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4396,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1114,(R Z5271 u114 114),Z1114,Z1114⟩,⟨Z2083,Z6120,Z2083,Z2083⟩,⟨Z3425,Z7089,Z3425,Z3425⟩⟩,⟨⟨Z473,(R Z4652 u114 114),Z473,Z473⟩,⟨(R Z1339 u94 94),(R Z5398 u115 115),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2272,Z6408,Z2272,Z2272⟩,⟨Z3675,Z7495,Z3675,Z3675⟩⟩,⟨⟨(R Z651 u109 109),(R Z4821 u115 115),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1712,(R Z5761 u109 109),Z1712,Z1712⟩,⟨(R (R Z2582 u52 52) u54 54),Z6634,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3863,Z7795,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z88,Z4215,Z88,Z88⟩,⟨(R u84 Z944 84),(R Z5016 u115 115),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1966,Z5964,Z1966,Z1966⟩,⟨(R u126 Z3198 126),Z6894,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4539,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R Z5296 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,Z6190,Z2151,Z2151⟩,⟨Z3498,Z7185,Z3498,Z3498⟩⟩,⟨⟨Z492,(R Z4695 u115 115),Z492,Z492⟩,⟨Z1459,(R Z5540 u124 124),Z1459,Z1459⟩,⟨(R u126 Z2388 126),Z6452,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3729,Z7598,Z3729,Z3729⟩⟩,⟨⟨(R Z703 u94 94),(R Z4868 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1765,(R (R Z5786 u120 120) u124 124),Z1765,Z1765⟩,⟨Z2751,Z6690,Z2751,Z2751⟩,(R Z3967 u124 124)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4247 u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1038,(R (R Z5044 u114 114) u120 120),Z1038,Z1038⟩,⟨(R u7 Z1996 7),Z6006,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3319,Z6919,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z363 71),Z4576,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1198,Z5336,Z1198,Z1198⟩,⟨Z2200,Z6250,Z2200,Z2200⟩,⟨Z3547,Z7244,Z3547,Z3547⟩⟩,⟨⟨(R u28 Z554 28),Z4742,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u62 Z1518 62),(R (R Z5575 u114 114) u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6508,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3775,Z7639,Z3775,Z3775⟩⟩,⟨⟨(R u71 Z748 71),(R Z4887 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1849 100),(R (R Z5814 u120 120) u124 124),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u63 Z2830 63),Z6731,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4023,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 (R u80 Z794 80) 96),(R Z4894 u115 115),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z5821 u109 109) u124 124),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R (R (R Z2873 u115 115) u120 120) u127 127),Z6753,(R (R (R Z2873 u115 115) u120 120) u127 127),(R (R (R Z2873 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4274,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,(R Z5051 u120 120),Z1051,Z1051⟩,⟨(R u71 Z2013 71),Z6016,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3324,Z6953,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z370 71),(R Z4590 u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5367 u114 114),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2221,Z6268,Z2221,Z2221⟩,⟨Z3568,Z7261,Z3568,Z3568⟩⟩,⟨⟨(R u28 Z562 28),(R Z4749 u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u63 (R u27 Z1571 27) 63),(R Z5582 u124 124),(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6518,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3784,Z7662,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4059,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z830 1),(R Z4935 u124 124),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1894,(R (R Z5844 u115 115) u120 120),Z1894,Z1894⟩,⟨(R u121 Z2951 121),Z6812,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z289,Z4297,Z289,Z289⟩,⟨Z1081,(R Z5227 u109 109),Z1081,Z1081⟩,⟨(R Z2053 u36 36),Z6060,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3375,Z7016,Z3375,Z3375⟩⟩,⟨⟨Z452,(R Z4633 u109 109),Z452,Z452⟩,⟨Z1288,(R Z5385 u115 115),Z1288,Z1288⟩,⟨Z2246,Z6376,Z2246,Z2246⟩,⟨Z3645,Z7340,Z3645,Z3645⟩⟩,⟨⟨Z621,(R Z4791 u109 109),Z621,Z621⟩,⟨(R u1 Z1677 1),(R (R Z5741 u114 114) u124 124),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2509 57),Z6600,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3830,Z7720,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4102 u115 115),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z892 84),Z4975,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1937,Z5898,Z1937,Z1937⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6878,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4406,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1126 u94 94),Z5278,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2100 57),Z6144,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3446,Z7124,Z3446,Z3446⟩⟩,⟨⟨Z481,(R Z4663 u120 120),Z481,Z481⟩,⟨(R u28 (R u27 Z1347 27) 28),(R Z5404 u114 114),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R u100 Z2283 100),Z6424,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3691,Z7533,Z3691,Z3691⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4854 u115 115),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1732,Z5770,Z1732,Z1732⟩,⟨(R (R Z2634 u52 52) u59 59),Z6652,(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,⟨Z3875,Z7850,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4222 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5023 u114 114),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1975,Z5978,Z1975,Z1975⟩,⟨(R u126 Z3205 126),Z6900,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4554,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R (R Z5305 u115 115) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,Z6209,Z2177,Z2177⟩,⟨Z3517,Z7219,Z3517,Z3517⟩⟩,⟨⟨Z523,(R Z4709 u120 120),Z523,Z523⟩,⟨(R Z1472 u61 61),(R Z5551 u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2401,Z6472,Z2401,Z2401⟩,⟨Z3739,Z7607,Z3739,Z3739⟩⟩,⟨⟨(R u7 Z722 7),(R Z4873 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1788 u36 36),(R (R Z5794 u109 109) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2767,Z6706,Z2767,Z2767⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4028 u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 (R u80 Z800 80) 96),(R Z4899 u124 124),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R (R Z5826 u109 109) u114 114) u124 124),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R (R Z2877 u115 115) u127 127),Z6758,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4282 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1058,Z5197,Z1058,Z1058⟩,⟨(R u71 Z2021 71),Z6028,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3328,Z6968,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z404 1),(R Z4597 u114 114),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u84 Z1220 84),(R Z5371 u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2226,Z6278,Z2226,Z2226⟩,⟨Z3589,Z7267,Z3589,Z3589⟩⟩,⟨⟨(R u80 Z579 80),Z4775,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5711 u114 114),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6530,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3801,Z7675,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4079,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),Z4943,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1900,(R (R Z5850 u120 120) u124 124),Z1900,Z1900⟩,⟨(R u121 Z2955 121),Z6818,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z293,(R Z4305 u124 124),Z293,Z293⟩,⟨(R Z1100 u54 54),(R Z5232 u120 120),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2058,Z6077,Z2058,Z2058⟩,⟨Z3384,Z7035,Z3384,Z3384⟩⟩,⟨⟨Z459,(R (R Z4639 u109 109) u120 120),Z459,Z459⟩,⟨(R u28 Z1300 28),(R Z5390 u109 109),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2254,Z6386,Z2254,Z2254⟩,⟨Z3663,Z7377,Z3663,Z3663⟩⟩,⟨⟨Z628,Z4795,Z628,Z628⟩,⟨(R u65 Z1692 65),(R Z5753 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),Z6614,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3839,Z7731,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4114 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z904 84),(R Z5006 u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5930,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R (R Z3069 u91 91) u115 115) u124 124) u127 127),Z6885,(R (R (R (R Z3069 u91 91) u115 115) u124 124) u127 127),(R (R (R (R Z3069 u91 91) u115 115) u124 124) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4416 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R Z5288 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z6160,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3452,Z7174,Z3452,Z3452⟩⟩,⟨⟨Z485,(R (R Z4675 u114 114) u115 115),Z485,Z485⟩,⟨(R u28 (R u27 Z1398 27) 28),(R (R Z5409 u115 115) u120 120),(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨Z2313,Z6432,Z2313,Z2313⟩,⟨Z3710,Z7553,Z3710,Z3710⟩⟩,⟨⟨(R u80 Z679 80),(R Z4860 u109 109),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u100 Z1740 100),(R Z5775 u114 114),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2731,Z6664,Z2731,Z2731⟩,Z3879⟩⟩,⟨⟨⟨Z141,Z4227,Z141,Z141⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5034 u109 109) u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1984 7),Z5986,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z6909,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4563,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),Z5329,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2186,Z6220,Z2186,Z2186⟩,⟨Z3524,Z7223,Z3524,Z3524⟩⟩,⟨⟨Z541,(R Z4715 u124 124),Z541,Z541⟩,⟨(R Z1495 u94 94),(R Z5562 u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 Z2411 63),Z6484,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3756,Z7620,Z3756,Z3756⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4878 u109 109) u115 115),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u100 Z1793 100),(R Z5799 u120 120),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u126 Z2806 126),Z6717,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4036,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z806 80),Z4926,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z5832 u109 109) u120 120),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6773,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z261,Z4286,Z261,Z261⟩,⟨Z1072,Z5201,Z1072,Z1072⟩,⟨Z2030,Z6036,Z2030,Z2030⟩,⟨Z3351,Z6978,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z421 65),(R Z4614 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5376 u114 114),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2237,Z6350,Z2237,Z2237⟩,⟨Z3596,Z7286,Z3596,Z3596⟩⟩,⟨⟨Z599,(R Z4779 u115 115),Z599,Z599⟩,⟨(R u96 (R u80 Z1652 80) 96),(R Z5715 u124 124),(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨(R u80 Z2487 80),Z6576,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3808,Z7686,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z35,Z4084,Z35,Z35⟩,⟨(R u65 Z854 65),(R Z4947 u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1919 u109 109),(R (R Z5858 u114 114) u124 124),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2960 121),Z6850,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z297,Z4382,Z297,Z297⟩,⟨Z1105,(R Z5266 u124 124),Z1105,Z1105⟩,⟨Z2071,Z6100,Z2071,Z2071⟩,⟨Z3390,Z7049,Z3390,Z3390⟩⟩,⟨⟨Z469,(R (R Z4644 u109 109) u124 124),Z469,Z469⟩,⟨Z1322,(R (R Z5394 u109 109) u120 120),Z1322,Z1322⟩,⟨(R Z2266 u36 36),Z6400,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3671,Z7392,Z3671,Z3671⟩⟩,⟨⟨(R Z647 u109 109),(R Z4818 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u65 Z1703 65),Z5757,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2556 u114 114) u115 115),Z6628,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,⟨Z3860,Z7783,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4200,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z932 27),Z5012,(R u27 Z932 27),(R u27 Z932 27)⟩,⟨Z1957,Z5956,Z1957,Z1957⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6890,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4530 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R Z5293 u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2138,Z6182,Z2138,Z2138⟩,⟨Z3465,Z7181,Z3465,Z3465⟩⟩,⟨⟨Z489,(R (R Z4686 u114 114) u124 124),Z489,Z489⟩,⟨Z1447,(R (R Z5415 u120 120) u124 124),Z1447,Z1447⟩,⟨(R (R Z2320 u46 46) u61 61),Z6446,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3719,Z7572,Z3719,Z3719⟩⟩,⟨⟨(R u80 Z691 80),Z4864,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u100 Z1753 100),(R (R Z5781 u115 115) u124 124),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6676,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4235 u115 115),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1025,(R Z5039 u120 120),Z1025,Z1025⟩,⟨(R u7 Z1992 7),Z5998,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z6913,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4570 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1177,Z5333,Z1177,Z1177⟩,⟨Z2194,Z6244,Z2194,Z2194⟩,⟨Z3534,Z7233,Z3534,Z3534⟩⟩,⟨⟨Z546,(R (R Z4724 u120 120) u124 124),Z546,Z546⟩,⟨(R u62 Z1507 62),(R Z5569 u120 120),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2423,Z6502,Z2423,Z2423⟩,⟨Z3761,Z7629,Z3761,Z3761⟩⟩,⟨⟨(R u71 Z742 71),(R Z4884 u115 115),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1846 100),(R (R Z5809 u115 115) u124 124),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2825,Z6723,Z2825,Z2825⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4044 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z4931 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,(R Z5839 u114 114),Z1879,Z1879⟩,⟨(R u57 Z2947 57),Z6806,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z270,(R Z4291 u114 114),Z270,Z270⟩,⟨Z1076,(R Z5205 u120 120),Z1076,Z1076⟩,⟨Z2045,Z6052,Z2045,Z2045⟩,⟨Z3357,Z7003,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z428 65),(R Z4624 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R Z5380 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,Z6360,Z2241,Z2241⟩,⟨Z3632,Z7326,Z3632,Z3632⟩⟩,⟨⟨Z609,Z4785,Z609,Z609⟩,⟨(R u1 Z1666 1),(R (R Z5730 u109 109) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2498 80),Z6584,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3826,Z7707,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4096,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z882,Z4969,Z882,Z882⟩,⟨Z1924,(R (R (R Z5866 u115 115) u120 120) u124 124),Z1924,Z1924⟩,⟨(R u121 Z2964 121),Z6866,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4398 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,(R Z5272 u115 115),Z1118,Z1118⟩,⟨(R u57 Z2086 57),Z6124,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3427,Z7101,Z3427,Z3427⟩⟩,⟨⟨Z476,(R Z4654 u115 115),Z476,Z476⟩,⟨(R (R Z1340 u92 92) u94 94),Z5399,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u100 Z2273 100),Z6414,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3677,Z7506,Z3677,Z3677⟩⟩,⟨⟨Z652,Z4822,Z652,Z652⟩,⟨Z1717,(R (R Z5763 u109 109) u115 115),Z1717,Z1717⟩,⟨(R Z2585 u54 54),Z6636,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3866,Z7812,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4216,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z969 u91 91) u115 115),Z5017,(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1971,Z5966,Z1971,Z1971⟩,⟨(R u126 Z3200 126),Z6895,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4540,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R (R Z5300 u114 114) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2157 u46 46),Z6192,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3500,Z7202,Z3500,Z3500⟩⟩,⟨⟨Z493,(R (R Z4699 u115 115) u120 120),Z493,Z493⟩,⟨Z1461,(R Z5545 u114 114),Z1461,Z1461⟩,⟨(R u126 Z2390 126),Z6460,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3733,Z7599,Z3733,Z3733⟩⟩,⟨⟨Z705,Z4869,Z705,Z705⟩,⟨Z1777,(R (R Z5790 u109 109) u114 114),Z1777,Z1777⟩,⟨Z2752,Z6692,Z2752,Z2752⟩,Z3974⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4248 u124 124),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1044,(R (R Z5045 u114 114) u124 124),Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z6008,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3320,Z6920,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z364 71),(R Z4579 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5337 u120 120),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2204,Z6252,Z2204,Z2204⟩,⟨Z3550,Z7257,Z3550,Z3550⟩⟩,⟨⟨Z555,Z4744,Z555,Z555⟩,⟨(R u62 Z1519 62),(R Z5577 u115 115),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2449 u109 109),Z6510,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3776,Z7654,Z3776,Z3776⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4889 u114 114) u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5817 u109 109) u114 114),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u63 Z2834 63),Z6742,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4024,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u96 (R u80 Z796 80) 96),(R (R Z4895 u115 115) u120 120),(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨(R u100 Z1857 100),(R (R (R Z5823 u109 109) u114 114) u115 115),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2874 u115 115) u120 120),Z6755,(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4275,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1053,(R Z5052 u124 124),Z1053,Z1053⟩,⟨(R u71 Z2016 71),Z6018,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3325,Z6955,Z3325,Z3325⟩⟩,⟨⟨Z387,(R Z4592 u109 109),Z387,Z387⟩,⟨(R u96 Z1210 96),(R Z5368 u115 115),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2222,Z6270,Z2222,Z2222⟩,⟨Z3570,Z7262,Z3570,Z3570⟩⟩,⟨⟨(R u28 Z566 28),Z4768,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u63 (R u27 Z1572 27) 63),(R (R Z5584 u120 120) u124 124),(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨Z2454,Z6520,Z2454,Z2454⟩,⟨Z3786,Z7667,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4060,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),Z4938,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1895,(R (R Z5845 u115 115) u124 124),Z1895,Z1895⟩,⟨(R u121 Z2952 121),Z6813,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z290,Z4299,Z290,Z290⟩,⟨Z1082,(R Z5229 u114 114),Z1082,Z1082⟩,⟨Z2054,Z6068,Z2054,Z2054⟩,⟨Z3376,Z7022,Z3376,Z3376⟩⟩,⟨⟨Z453,(R Z4634 u109 109),Z453,Z453⟩,⟨(R u28 Z1291 28),Z5386,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2248,Z6377,Z2248,Z2248⟩,⟨Z3649,Z7347,Z3649,Z3649⟩⟩,⟨⟨Z623,Z4792,Z623,Z623⟩,⟨(R u1 Z1678 1),(R (R Z5745 u115 115) u124 124),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2512 57),Z6602,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3833,Z7722,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4103 u115 115),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z895,(R Z4976 u120 120),Z895,Z895⟩,⟨(R (R Z1945 u46 46) u54 54),Z5902,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6880,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4408,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1127 u94 94),Z5281,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2102 57),Z6148,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3447,Z7139,Z3447,Z3447⟩⟩,⟨⟨Z482,(R Z4666 u124 124),Z482,Z482⟩,⟨(R u28 (R u27 Z1349 27) 28),(R (R Z5405 u114 114) u120 120),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R u100 Z2286 100),Z6425,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3696,Z7540,Z3696,Z3696⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4856 u120 120),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R Z1734 u36 36),(R Z5771 u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2635 u52 52) u59 59),Z6654,(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4223 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5024 u115 115),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1976,Z5980,Z1976,Z1976⟩,⟨(R u126 Z3207 126),Z6901,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4556,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),(R Z5307 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2180,Z6212,Z2180,Z2180⟩,⟨Z3519,Z7220,Z3519,Z3519⟩⟩,⟨⟨Z526,(R Z4711 u120 120),Z526,Z526⟩,⟨Z1484,(R Z5557 u124 124),Z1484,Z1484⟩,⟨Z2402,Z6474,Z2402,Z2402⟩,⟨Z3741,Z7612,Z3741,Z3741⟩⟩,⟨⟨(R u7 Z723 7),(R Z4874 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1790 u36 36),(R Z5796 u114 114),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2769,Z6708,Z2769,Z2769⟩,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4030 u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 (R u80 Z801 80) 96),(R (R Z4901 u120 120) u124 124),(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z5828 u109 109) u115 115),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2888,Z6760,Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4283 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1064,Z5198,Z1064,Z1064⟩,⟨(R u71 Z2022 71),Z6029,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3333,Z6970,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z405 1),(R Z4598 u114 114),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u96 Z1222 96),Z5373,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2232,Z6280,Z2232,Z2232⟩,⟨Z3591,Z7274,Z3591,Z3591⟩⟩,⟨⟨(R u80 Z583 80),(R Z4776 u109 109),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z5712 u115 115),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6532,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3803,Z7677,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4080,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R Z4944 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1903,(R (R Z5853 u114 114) u115 115),Z1903,Z1903⟩,⟨(R u121 Z2956 121),Z6823,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z294,(R Z4306 u124 124),Z294,Z294⟩,⟨(R Z1101 u54 54),(R Z5233 u124 124),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u100 Z2061 100),Z6080,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3385,Z7040,Z3385,Z3385⟩⟩,⟨⟨Z461,(R (R Z4640 u109 109) u120 120),Z461,Z461⟩,⟨(R u28 Z1302 28),(R (R Z5391 u109 109) u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2255,Z6390,Z2255,Z2255⟩,⟨Z3665,Z7383,Z3665,Z3665⟩⟩,⟨⟨Z631,(R Z4796 u120 120),Z631,Z631⟩,⟨(R u65 Z1694 65),Z5754,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2521 57),Z6616,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3854,Z7770,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4115 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z907,Z5008,Z907,Z907⟩,⟨Z1951,Z5942,Z1951,Z1951⟩,⟨(R (R (R Z3092 u52 52) u59 59) u64 64),Z6887,(R (R (R Z3092 u52 52) u59 59) u64 64),(R (R (R Z3092 u52 52) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4516,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R (R Z5289 u109 109) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),Z6168,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3455,Z7175,Z3455,Z3455⟩⟩,⟨⟨Z486,(R Z4679 u114 114),Z486,Z486⟩,⟨(R u28 (R u27 Z1404 27) 28),(R (R Z5410 u115 115) u124 124),(R u28 (R u27 Z1404 27) 28),(R u28 (R u27 Z1404 27) 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6434,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3713,Z7563,Z3713,Z3713⟩⟩,⟨⟨(R u80 Z680 80),Z4861,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1743,(R (R Z5776 u114 114) u120 120),Z1743,Z1743⟩,⟨Z2735,Z6670,Z2735,Z2735⟩,Z3880⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4228,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5036 u114 114),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1986 7),Z5988,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z6910,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4564,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),Z5330,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2187,Z6224,Z2187,Z2187⟩,⟨Z3527,Z7224,Z3527,Z3527⟩⟩,⟨⟨(R Z543 u91 91),(R Z4716 u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1496 u94 94),(R (R Z5563 u109 109) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2412,Z6492,Z2412,Z2412⟩,⟨Z3758,Z7622,Z3758,Z3758⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4879 u109 109),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u100 Z1796 100),(R Z5800 u124 124),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u126 Z2807 126),Z6718,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4038 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,Z4927,Z811,Z811⟩,⟨(R u100 Z1866 100),(R (R Z5833 u109 109) u124 124),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6794,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z267,Z4287,Z267,Z267⟩,⟨Z1073,(R Z5202 u114 114),Z1073,Z1073⟩,⟨Z2032,Z6040,Z2032,Z2032⟩,⟨Z3352,Z6986,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z422 65),(R Z4616 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R Z5377 u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2238,Z6352,Z2238,Z2238⟩,⟨Z3613,Z7287,Z3613,Z3613⟩⟩,⟨⟨Z600,Z4780,Z600,Z600⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5718,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u80 Z2489 80),Z6577,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3809,Z7699,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4086,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R Z4949 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1921 u109 109),(R (R (R Z5860 u114 114) u120 120) u124 124),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u121 Z2961 121),Z6857,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z298,Z4384,Z298,Z298⟩,⟨Z1108,Z5268,Z1108,Z1108⟩,⟨(R u100 Z2074 100),Z6104,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3413,Z7059,Z3413,Z3413⟩⟩,⟨⟨Z470,(R Z4650 u114 114),Z470,Z470⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5395 u109 109) u124 124),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2269,Z6404,Z2269,Z2269⟩,⟨Z3672,Z7396,Z3672,Z3672⟩⟩,⟨⟨(R Z649 u109 109),Z4819,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u65 Z1704 65),(R Z5758 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2570,Z6630,Z2570,Z2570⟩,⟨Z3861,Z7784,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4211,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z935 27),Z5014,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1963,Z5958,Z1963,Z1963⟩,⟨(R u126 Z3195 126),Z6892,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4531 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),Z5294,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2140,Z6184,Z2140,Z2140⟩,⟨Z3489,Z7182,Z3489,Z3489⟩⟩,⟨⟨Z490,(R (R Z4687 u114 114) u124 124),Z490,Z490⟩,⟨Z1450,(R Z5537 u115 115),Z1450,Z1450⟩,⟨(R Z2321 u61 61),Z6448,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3722,Z7582,Z3722,Z3722⟩⟩,⟨⟨(R u80 Z693 80),(R Z4865 u120 120),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1756,(R Z5783 u120 120),Z1756,Z1756⟩,⟨(R (R Z2743 u54 54) u61 61),Z6680,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4239,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1028,(R Z5040 u124 124),Z1028,Z1028⟩,⟨(R u7 Z1993 7),Z6002,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3317,Z6914,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z361 71),(R Z4571 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R Z5334 u114 114),Z1182,Z1182⟩,⟨Z2196,Z6245,Z2196,Z2196⟩,⟨Z3545,Z7234,Z3545,Z3545⟩⟩,⟨⟨Z548,Z4734,Z548,Z548⟩,⟨(R u62 Z1509 62),(R Z5570 u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2432,Z6504,Z2432,Z2432⟩,⟨Z3762,Z7631,Z3762,Z3762⟩⟩,⟨⟨(R u71 Z745 71),Z4885,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5811 u120 120),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2826,Z6725,Z2826,Z2826⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4055,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),(R Z4932 u115 115),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1885,(R (R Z5840 u114 114) u120 120),Z1885,Z1885⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z6809,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨Z271,(R Z4294 u115 115),Z271,Z271⟩,⟨Z1077,(R Z5206 u124 124),Z1077,Z1077⟩,⟨Z2046,Z6054,Z2046,Z2046⟩,⟨Z3359,Z7005,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4628 u109 109) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R Z5382 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,Z6368,Z2242,Z2242⟩,⟨Z3633,Z7329,Z3633,Z3633⟩⟩,⟨⟨Z611,Z4788,Z611,Z611⟩,⟨(R u1 Z1668 1),(R Z5733 u115 115),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u80 Z2500 80),Z6586,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3827,Z7712,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4098 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z885 u20 20),Z4972,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1925,(R (R Z5869 u120 120) u124 124),Z1925,Z1925⟩,⟨Z2965,Z6869,Z2965,Z2965⟩⟩,⟨⟨(R u7 Z305 7),(R Z4400 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1121,(R Z5274 u120 120),Z1121,Z1121⟩,⟨(R u57 Z2089 57),Z6126,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3441,Z7112,Z3441,Z3441⟩⟩,⟨⟨Z478,(R Z4655 u115 115),Z478,Z478⟩,⟨(R u28 (R u27 Z1342 27) 28),(R Z5400 u120 120),(R u28 (R u27 Z1342 27) 28),(R u28 (R u27 Z1342 27) 28)⟩,⟨(R u100 Z2277 100),Z6416,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3679,Z7508,Z3679,Z3679⟩⟩,⟨⟨Z657,(R Z4824 u124 124),Z657,Z657⟩,⟨Z1718,(R (R Z5766 u109 109) u124 124),Z1718,Z1718⟩,⟨(R (R Z2586 u52 52) u54 54),Z6638,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3868,Z7827,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4218,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z997 84),(R Z5018 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1972,Z5968,Z1972,Z1972⟩,⟨(R u126 Z3201 126),Z6896,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4546 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R (R Z5301 u114 114) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2159 u46 46),Z6198,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3501,Z7206,Z3501,Z3501⟩⟩,⟨⟨(R u27 Z503 27),(R (R Z4702 u115 115) u124 124),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨Z1464,Z5547,Z1464,Z1464⟩,⟨(R u126 Z2391 126),Z6464,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3735,Z7601,Z3735,Z3735⟩⟩,⟨⟨(R u7 Z716 7),(R Z4870 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1779,(R (R Z5791 u109 109) u115 115),Z1779,Z1779⟩,⟨Z2755,Z6698,Z2755,Z2755⟩,Z3975⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4260,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1046,(R Z5047 u115 115),Z1046,Z1046⟩,⟨(R u71 Z2007 71),Z6010,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3321,Z6923,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4582 u124 124),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5338 u124 124),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2207,Z6260,Z2207,Z2207⟩,⟨Z3551,Z7258,Z3551,Z3551⟩⟩,⟨⟨(R u28 Z556 28),(R Z4745 u114 114),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u62 Z1520 62),(R (R Z5578 u115 115) u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6512,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3778,Z7656,Z3778,Z3778⟩⟩,⟨⟨(R u71 Z751 71),(R Z4890 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1851 100),(R (R Z5818 u109 109) u115 115),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u63 Z2836 63),Z6744,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4018 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35765 ok35765)
