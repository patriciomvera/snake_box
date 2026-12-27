import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s15233 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1144050653250650208) (lf 286725) (lf 286725)) (lf 1387172460461703188) (lf 136904835899593) (lf 105559156588555)) (node (node (lf 1433735) (lf 8560009907512451268628) (lf 1433735) (lf 1433735)) (lf 4765294659) (lf 17114800375) (lf 786460)) (node (node (lf 10805829787) (lf 8560081971703559094304) (lf 10805829787) (lf 10805829787)) (lf 6376005711) (lf 3391789) (lf 1144008871808434220)) (node (node (lf 102816082665643) (lf 936857586492899398) (lf 102816082665643) (lf 102816082665643)) (lf 193520556703776) (lf 3391869) (lf 125357211287616))) (node (node (node (lf 1597587) (lf 720658411603361814) (lf 1597587) (lf 1597587)) (lf 1107986675349635222) (lf 7315742821) (lf 6443188235)) (node (node (lf 11879587985) (lf 6051252714582900473878) (lf 11879587985) (lf 11879587985)) (lf 11953940559313576148996) (lf 136905708339384) (lf 125351036878888)) (node (node (lf 12886220958) (lf 8560226086891635212320) (lf 12886220958) (lf 12886220958)) (lf 12396576851988690042896) (lf 3408193) (lf 1053944574500094004)) (node (node (lf 59926403915789) (lf 8560289157077627813956) (lf 59926403915789) (lf 59926403915789)) (lf 59930430971941) (lf 3489890315) (lf 139651399532616))) (node (node (node (lf 598057) (lf 6125012663782550487052) (lf 598057) (lf 598057)) (lf 102816283967642) (lf 1144045712696983726) (lf 17046757502)) (node (node (lf 29139004465171) (lf 936849887629803542) (lf 29139004465171) (lf 29139004465171)) (lf 927851487757353094) (lf 140204243140798) (lf 136347495530536)) (node (node (lf 8338730055520019054755) (lf 972874287541518372) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14564237461) (lf 3391835) (lf 15301640244)) (node (node (lf 4228243495) (lf 8560289163674697580624) (lf 4228243495) (lf 4228243495)) (lf 61029808365639) (lf 126452897726504) (lf 128649974726742))) (node (node (node (lf 79174300680324) (lf 828744804740546580) (lf 79174300680324) (lf 79174300680324)) (lf 17114325167) (lf 2023635) (lf 1026922976333217820)) (node (node (lf 102815008776339) (lf 972867689800564762) (lf 102815008776339) (lf 102815008776339)) (lf 972891882211819716) (lf 3211535) (lf 16643981352)) (node (node (lf 10847144907794660253730) (lf 8560226090190170095654) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 12765696388194831515674) (lf 3391851) (lf 12482986042)) (node (lf 106114751766673) (lf 9076870068535266394278) (lf 1138740) (lf 128649974775898)))) (node (node (node (node (lf 1106053) (lf 136354743648356) (lf 1106053) (lf 1106053)) (lf 12416606359) (lf 136355080077512) (lf 1144019866924613643)) (node (node (lf 1695919) (lf 891813891221798932) (lf 1695919) (lf 1695919)) (lf 13624713411) (lf 2089207) (lf 16643981340)) (node (node (lf 10671579287) (lf 999900283084193824) (lf 10671579287) (lf 10671579287)) (lf 14027448523) (lf 3375413) (lf 94564443177004)) (node (node (lf 6862972516324592599178) (lf 1044953873557291070) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 7181492323) (lf 3506557) (lf 13422395464))) (node (node (node (lf 303109) (lf 1071978764957499486) (lf 303109) (lf 303109)) (lf 16644571321) (lf 7315693613) (lf 1138778)) (node (node (lf 1812127763) (lf 7010483406417541988374) (lf 1812127763) (lf 1812127763)) (lf 15369576645) (lf 1007723) (lf 102260353220648)) (node (node (lf 2885984291) (lf 6494001601647080685604) (lf 2885984291) (lf 2885984291)) (lf 14027440272) (lf 3547567) (lf 13422362676)) (node (node (lf 95119232770189) (lf 8560226107782356140102) (lf 95119232770189) (lf 95119232770189)) (lf 128108474425509) (lf 5771591691) (lf 737356))) (node (node (node (lf 221195) (lf 972865489837752332) (lf 221195) (lf 221195)) (lf 35738356244511) (lf 9372022478413690945710) (lf 5771690012)) (node (node (lf 5838659603) (lf 8191246163922941165590) (lf 5838659603) (lf 5838659603)) (lf 1035941177349128326) (lf 3227907) (lf 704552)) (node (node (lf 55528357437477) (lf 999917875538673700) (lf 55528357437477) (lf 55528357437477)) (lf 47834326425623) (lf 3318163) (lf 15704342580)) (node (lf 11879702695) (lf 131407277777123) (lf 139647037456424) (lf 786518))) (node (node (node (lf 385041) (lf 8559964871516177481748) (lf 385041) (lf 385041)) (lf 175926223028272) (lf 1728691) (lf 1053947873035026460)) (node (node (lf 18143888236557) (lf 1044953871141371930) (lf 18143888236557) (lf 18143888236557)) (lf 58829979623499) (lf 3195163) (lf 94564442865708)) (node (node (lf 15503515811) (lf 8781650069469870669862) (lf 15503515811) (lf 15503515811)) (lf 53332690001999) (lf 3359091) (lf 126456320278586)) (node (lf 105564995960976) (lf 1908841) (lf 900822189115768890) (lf 15435874394)))) (node (node (node (node (lf 1597573) (lf 136354877866086) (lf 1597573) (lf 1597573)) (lf 12416508055) (lf 109412288176133265261412394) (lf 13422911560)) (node (node (lf 401425) (lf 7674728321559367811092) (lf 401425) (lf 401425)) (lf 14161600707) (lf 1693419988264583272) (lf 94564442800168)) (node (node (lf 14966579351) (lf 7674737335355692335136) (lf 14966579351) (lf 14966579351)) (lf 13893198023) (lf 3506485) (lf 125355869110316)) (node (node (lf 8633913991695749628042) (lf 8191246189211708604484) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 15369789603) (lf 3408255) (lf 1144024264971337800))) (node (node (node (lf 11074117765) (lf 7453151215494289850380) (lf 11074117765) (lf 11074117765)) (lf 11585104751532957909018) (lf 69826438291535) (lf 786443)) (node (node (lf 14161191059) (lf 8191075027137100775446) (lf 14161191059) (lf 14161191059)) (lf 1026930679425286276) (lf 208915397509228) (lf 1116994970222805032)) (node (node (lf 11476967587) (lf 6494019616045590200356) (lf 11476967587) (lf 11476967587)) (lf 1728707) (lf 3227975) (lf 6040502324)) (node (node (lf 96768634470540) (lf 8560289158177139441734) (lf 96768634470540) (lf 96768634470540)) (lf 127558718603428) (lf 229387) (lf 15301640268))) (node (node (node (lf 1269899) (lf 8191102043237306908684) (lf 1269899) (lf 1269899)) (lf 140200686117051) (lf 974899) (lf 136347495235612)) (node (node (lf 188437) (lf 1044953870872936470) (lf 188437) (lf 188437)) (lf 7047028807) (lf 3449251) (lf 125351037239336)) (node (node (lf 125905692565667) (lf 891813892429758502) (lf 125905692565667) (lf 125905692565667)) (lf 12618104422856248672326) (lf 3490145) (lf 109963645616186)) (node (lf 16040452267) (lf 131407277777095) (lf 105557411659787) (lf 1144039658134208598))) (node (node (node (lf 1187975) (lf 6051252713483388846100) (lf 1187975) (lf 1187975)) (lf 106115691389089) (lf 958517) (lf 6443155484)) (node (node (lf 1279039888305635340) (lf 972867690203217952) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 128656485138570) (lf 3440925) (lf 102266124582956)) (node (node (lf 7046766631) (lf 891813893100847152) (lf 7046766631) (lf 7046766631)) (lf 17047478478) (lf 3408249) (lf 9372062984415078187066)) (node (lf 3557187603) (lf 66527500754985) (lf 1053944576715079738) (lf 17046683738)))) (node (node (node (node (lf 1204363) (lf 139653681234026) (lf 1204363) (lf 1204363)) (lf 16577454231) (lf 130857656139978) (lf 1106006)) (node (node (lf 5436219409) (lf 972891878654083092) (lf 5436219409) (lf 5436219409)) (lf 8338874188302428700867) (lf 136905775456441) (lf 105557411659816)) (node (node (lf 53330676293661) (lf 7674755349754201849888) (lf 53330676293661) (lf 53330676293661)) (lf 16040714439) (lf 3506491) (lf 128654404042796)) (node (node (lf 24741897609229) (lf 972891881875308612) (lf 24741897609229) (lf 24741897609229)) (lf 15772442819) (lf 9060122635) (lf 126457259802696))) (node (node (node (lf 13221798021) (lf 7231799293808627335180) (lf 13221798021) (lf 13221798021)) (lf 102816351084699) (lf 140203773485263) (lf 15704342539)) (node (node (lf 14161240211) (lf 972867689532129302) (lf 14161240211) (lf 14161240211)) (lf 12027736546106405347394) (lf 14093884496544902398014) (lf 13422362664)) (node (node (lf 12013854883) (lf 7010555471708161441828) (lf 12013854883) (lf 12013854883)) (lf 1728709) (lf 3359063) (lf 737332)) (node (node (lf 3288719399) (lf 999917878088810570) (lf 3288719399) (lf 3288719399)) (lf 1892455) (lf 105562176487464) (lf 1144042956669141068))) (node (node (node (lf 42334217805837) (lf 999917873928060940) (lf 42334217805837) (lf 42334217805837)) (lf 12819325103) (lf 811059) (lf 105557411659804)) (node (node (lf 1269787) (lf 6125039693076896153626) (lf 1269787) (lf 1269787)) (lf 7047094345) (lf 3227913) (lf 1117018059967332392)) (node (node (lf 125355399856260) (lf 972886382303821862) (lf 125355399856260) (lf 125355399856260)) (lf 52232909840411) (lf 3424613) (lf 1116994970222952506)) (node (lf 1450033) (lf 127008828350631) (lf 6040223755) (lf 1144042956669141078))) (node (node (node (lf 1302667) (lf 7305631310497920057364) (lf 1302667) (lf 1302667)) (lf 106115624206496) (lf 8121147479) (lf 139646433181724)) (node (node (lf 2080595991) (lf 972868789714862112) (lf 2080595991) (lf 2080595991)) (lf 42336231399437) (lf 3211559) (lf 109962706092076)) (node (node (lf 7046832169) (lf 8191246178216592326704) (lf 7046832169) (lf 7046832169)) (lf 53332689952801) (lf 3539321) (lf 12885639232)) (node (lf 12550824099) (lf 66527500509225) (lf 1144016568994218042) (lf 15704342624))))) (node (node (node (node (node (lf 548869) (lf 126459138850916) (lf 548869) (lf 548869)) (lf 1387172460461588500) (lf 136355080093924) (lf 12885426187)) (node (node (lf 1695879) (lf 7674584206371291693076) (lf 1695879) (lf 1695879)) (lf 5033746499) (lf 16712130791) (lf 15301640220)) (node (node (lf 10805829783) (lf 882806692772347936) (lf 10805829783) (lf 10805829783)) (lf 5302214727) (lf 3457325) (lf 94564443144236)) (node (node (lf 102815948431523) (lf 999907981276201030) (lf 102815948431523) (lf 102815948431523)) (lf 1859683) (lf 3416479) (lf 126456722931776))) (node (node (node (lf 1597603) (lf 720658412006014998) (lf 1597603) (lf 1597603)) (lf 1107989974287171734) (lf 7315742797) (lf 125351037190155)) (node (node (lf 14027071633) (lf 6125039690877872898070) (lf 14027071633) (lf 14027071633)) (lf 13490495683) (lf 136905708208312) (lf 426024)) (node (node (lf 105563922088080) (lf 999917875270238240) (lf 105563922088080) (lf 105563922088080)) (lf 14027440328) (lf 3440961) (lf 1144016568389681204)) (node (node (lf 11068532857727317475340) (lf 8781650085962545086532) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 107598678076773038304280644) (lf 102258473926667) (lf 704588))) (node (node (node (lf 1188989886728896516) (lf 972862191302819852) (lf 1188989886728896516) (lf 1188989886728896516)) (lf 855786745484361882) (lf 1076488969238724782) (lf 17046790270)) (node (node (lf 3557007381) (lf 7453367393773962166294) (lf 3557007381) (lf 3557007381)) (lf 8486430125394151096454) (lf 3162371) (lf 6040502312)) (node (node (lf 1351717) (lf 8560081973902582349860) (lf 1351717) (lf 1351717)) (lf 1613973) (lf 3440987) (lf 1117018059967332404)) (node (node (lf 7449468967) (lf 8781650092559614853200) (lf 7449468967) (lf 7449468967)) (lf 56631493189671) (lf 1105960) (lf 737366))) (node (node (node (lf 94567664820362) (lf 7674521155976508391444) (lf 94567664820362) (lf 94567664820362)) (lf 17114325151) (lf 2023603) (lf 12482723868)) (node (node (lf 86871821664394) (lf 7674728324857902694426) (lf 86871821664394) (lf 86871821664394)) (lf 1044949476249747652) (lf 3244303) (lf 17046683688)) (node (node (lf 1324114368224616482) (lf 8781587019075087368230) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 1826911) (lf 3441003) (lf 12483035194)) (node (lf 864788446912544912) (lf 9076843046387410583718) (lf 136348502523956) (lf 786522)))) (node (node (node (node (lf 1138821) (lf 139653278580836) (lf 1138821) (lf 1138821)) (lf 12819308711) (lf 1925227) (lf 109960223178824)) (node (node (lf 7600842271574581133446) (lf 999900282278887444) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 14161584323) (lf 2023655) (lf 17046683676)) (node (node (lf 12819095707) (lf 8560145022098342395936) (lf 12819095707) (lf 12819095707)) (lf 14027448519) (lf 3391797) (lf 11543461932)) (node (node (lf 8633859947400709554314) (lf 8560289153779092930622) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 15504023779) (lf 3539325) (lf 13422477384))) (node (node (node (lf 565253) (lf 6051198665889813790732) (lf 565253) (lf 565253)) (lf 1531963) (lf 7315497005) (lf 139647037456474)) (node (node (lf 10134659219) (lf 7305631311597431685142) (lf 10134659219) (lf 10134659219)) (lf 13490495621) (lf 1007707) (lf 102260621656104)) (node (node (lf 3422871587) (lf 828753601907441700) (lf 3422871587) (lf 3422871587)) (lf 114912791167120) (lf 3227973) (lf 622644)) (node (node (lf 97318390243469) (lf 8781587036667273412678) (lf 97318390243469) (lf 97318390243469)) (lf 125909316706469) (lf 6040027147) (lf 139646433181772))) (node (node (node (lf 352267) (lf 6493992581253686394892) (lf 352267) (lf 352267)) (lf 69823350956091) (lf 1007735) (lf 6442778652)) (node (node (lf 10671546515) (lf 7674755344256643710998) (lf 10671546515) (lf 10671546515)) (lf 1646665) (lf 3252619) (lf 128649974726696)) (node (node (lf 55528894308389) (lf 828759099599880230) (lf 55528894308389) (lf 55528894308389)) (lf 65427317907527) (lf 3375457) (lf 16643981364)) (node (lf 16040468655) (lf 128108608643271) (lf 94564040146955) (lf 136347495694422))) (node (node (node (lf 385035) (lf 6051225691885624573972) (lf 385035) (lf 385035)) (lf 175926223028256) (lf 135255098540210) (lf 12885426204)) (node (node (lf 15944730714125) (lf 6125057710773940551712) (lf 15944730714125) (lf 15944730714125)) (lf 129206509461699) (lf 3293467) (lf 11543150636)) (node (node (lf 1035923583015338118) (lf 8560081977201117233194) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 69825498701911) (lf 3391859) (lf 128655343566906)) (node (lf 105564995944592) (lf 66527500755045) (lf 102263910137914) (lf 15704342618)))) (node (node (node (node (lf 1204359) (lf 139653412798566) (lf 1204359) (lf 1204359)) (lf 16577405095) (lf 109412288167125515646877738) (lf 1144024265575612488)) (node (node (lf 663569) (lf 7674737328758622568468) (lf 663569) (lf 663569)) (lf 15235342531) (lf 206716307161204) (lf 11543085096)) (node (node (lf 14966841503) (lf 972886381901168672) (lf 14966841503) (lf 14966841503)) (lf 14966972619) (lf 3522869) (lf 9150611975841031946284)) (node (node (lf 1417261) (lf 8560181070686570725444) (lf 1417261) (lf 1417261)) (lf 15772475619) (lf 3441023) (lf 13422559304))) (node (node (node (lf 13221601413) (lf 7674512144379207122956) (lf 13221601413) (lf 13221601413)) (lf 11585104749883086422042) (lf 69826438291503) (lf 15301640203)) (node (node (lf 10403111059) (lf 8560009908611962896406) (lf 10403111059) (lf 10403111059)) (lf 1630279) (lf 2089087) (lf 105559559241768)) (node (node (lf 12013838499) (lf 7674611236765148987428) (lf 12013838499) (lf 12013838499)) (lf 1728659) (lf 3293511) (lf 126450683002932)) (node (node (lf 95119165653132) (lf 8781650087062056714310) (lf 95119165653132) (lf 95119165653132)) (lf 1044961022799544484) (lf 1138716) (lf 1144039658134208588))) (node (node (node (lf 1400971) (lf 8560054939110678544396) (lf 1400971) (lf 1400971)) (lf 12953575599) (lf 1007715) (lf 864785690750451740)) (node (node (lf 270359) (lf 8560289131788860375062) (lf 270359) (lf 270359)) (lf 57729796874309) (lf 3383707) (lf 786472)) (node (node (lf 125905692565637) (lf 8191210143922015158310) (lf 125905692565637) (lf 125905692565637)) (lf 12618104422856248672278) (lf 3514795) (lf 102260621803578)) (node (lf 12819226791) (lf 135805324288199) (lf 109960223064116) (lf 15435874390))) (node (node (node (lf 1302673) (lf 6125039689778361270292) (lf 1302673) (lf 1302673)) (lf 106115288670369) (lf 2023543) (lf 125351037157404)) (node (node (lf 1279039888305586188) (lf 6494001599448057430048) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 44535388921925) (lf 3490077) (lf 864785692898099244)) (node (node (lf 3288670245) (lf 936849889374634032) (lf 3288670245) (lf 3288670245)) (lf 14966964382) (lf 3424633) (lf 109964048269376)) (node (lf 1532083) (lf 57731273269289) (lf 12482723851) (lf 1144050653250650202)))) (node (node (node (node (lf 1335435) (lf 9372063010803357253738) (lf 1335435) (lf 1335435)) (lf 855785096216887446) (lf 130857656139946) (lf 136348502523990)) (node (node (lf 10805715085) (lf 8560226080294565445652) (lf 10805715085) (lf 10805715085)) (lf 1613893) (lf 136905775325369) (lf 5771788328)) (node (node (lf 6510092321) (lf 972888580924456992) (lf 6510092321) (lf 6510092321)) (lf 16040845519) (lf 3522875) (lf 136350985551916)) (node (node (lf 26941055082509) (lf 8191291225207982391364) (lf 26941055082509) (lf 26941055082509)) (lf 15772442787) (lf 102263641554955) (lf 128656283091016))) (node (node (node (lf 1237127) (lf 7453160222693544607756) (lf 1237127) (lf 1237127)) (lf 104466155454634) (lf 140203773452495) (lf 16644104312)) (node (node (lf 7748434236364146507923) (lf 972868789043773462) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 113812943986883) (lf 140203773386943) (lf 5771984936)) (node (node (lf 15235080355) (lf 7305703376888051138596) (lf 15235080355) (lf 15235080355)) (lf 1728661) (lf 3408215) (lf 139646433181748)) (node (node (lf 4228259887) (lf 8781650089261079969866) (lf 4228259887) (lf 4228259887)) (lf 61029942616135) (lf 109960223064104) (lf 16643981388))) (node (node (node (lf 81000833945388945089052676) (lf 8781650055176219508748) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 12819325087) (lf 679987) (lf 5771788316)) (node (node (lf 50031738724379) (lf 7674566195271317061658) (lf 50031738724379) (lf 50031738724379)) (lf 119310502125765) (lf 3195149) (lf 1144039658134208552)) (node (node (lf 1026915284114751620) (lf 8191246172719034187814) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 12765696389844703002698) (lf 3457381) (lf 12482953274)) (node (lf 35737416605737) (lf 131407143297191) (lf 126452897726516) (lf 16643981398))) (node (node (node (lf 1433739) (lf 7674566191972782178324) (lf 1433739) (lf 1433739)) (lf 869299194036617376) (lf 8523800679) (lf 125351037239324)) (node (node (lf 4228112411) (lf 8191102054232423186464) (lf 4228112411) (lf 4228112411)) (lf 44535388872717) (lf 3309863) (lf 94563771973676)) (node (node (lf 1400875) (lf 999917876343980080) (lf 1400875) (lf 1400875)) (lf 193520556818512) (lf 3187075) (lf 1026926274868412480)) (node (lf 12550824083) (lf 136904835916005) (lf 900825487650652224) (lf 1144042956669141088))))) (node (node (node (node (node (lf 548899) (lf 128658162139236) (lf 548899) (lf 548899)) (lf 12819308723) (lf 128108541542600) (lf 1116998269764829248)) (node (node (lf 1433759) (lf 7674593213570546450452) (lf 1433759) (lf 1433759)) (lf 6644359235) (lf 2040055) (lf 1144039658134208540)) (node (node (lf 12819112095) (lf 891813892027105312) (lf 12819112095) (lf 12819112095)) (lf 6375989319) (lf 3178801) (lf 11543429164)) (node (node (lf 129204227498147) (lf 999913478834339920) (lf 129204227498147) (lf 129204227498147)) (lf 6913040483) (lf 3441021) (lf 128655746220096))) (node (node (node (lf 7158066364012550996100) (lf 792723702625468452) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1107989973884518550) (lf 7315742765) (lf 1106010)) (node (node (lf 14027202705) (lf 6493974572352735019030) (lf 14027202705) (lf 14027202705)) (lf 125907571876035) (lf 136904768684216) (lf 136347495333928)) (node (node (lf 12886220944) (lf 1044953871544025120) (lf 12886220944) (lf 12886220944)) (lf 114912791167120) (lf 3506497) (lf 1026926274868150324)) (node (node (lf 11068532859376786243596) (lf 972891882009526342) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 107598678076773038304280612) (lf 105562176487452) (lf 139646433149004))) (node (node (node (lf 1138699) (lf 6051252709085342334988) (lf 1138699) (lf 1138699)) (lf 1564735) (lf 1144045712696787118) (lf 1144050653854679160)) (node (node (lf 3556941829) (lf 7674728322658879438870) (lf 3556941829) (lf 3556941829)) (lf 1035937878814244998) (lf 3187075) (lf 6443155496)) (node (node (lf 29139809902627) (lf 972886382169604132) (lf 29139809902627) (lf 29139809902627)) (lf 118761350267028) (lf 3473755) (lf 1144039658134208564)) (node (node (lf 7449600047) (lf 8781695128555888640080) (lf 7449600047) (lf 7449600047)) (lf 61029808136231) (lf 1138728) (lf 139646433181782))) (node (node (node (lf 94567463469188) (lf 972859992816402452) (lf 94567463469188) (lf 94567463469188)) (lf 9371810785588751483038) (lf 1859795) (lf 1026926274868150300)) (node (node (lf 102265185853578) (lf 8560172040397571784730) (lf 102265185853578) (lf 102265185853578)) (lf 1044953874766045380) (lf 3326223) (lf 1144050653250650152)) (node (node (lf 1324114368627277863) (lf 999917875672891430) (lf 1324114368627277863) (lf 1324114368627277863)) (lf 53332690034775) (lf 3457387) (lf 125356808634426)) (node (lf 105564995961004) (lf 9076870068535266164902) (lf 139647037456436) (lf 139646433230938)))) (node (node (node (node (lf 1204357) (lf 128658296356966) (lf 1204357) (lf 1204357)) (lf 12819308695) (lf 109412288176133265261609034) (lf 109960223260744)) (node (node (lf 139277) (lf 8560145015501272629268) (lf 139277) (lf 139277)) (lf 15235326147) (lf 2039929) (lf 864785690750451752)) (node (node (lf 14966579355) (lf 7305793446681575456800) (lf 14966579355) (lf 14966579355)) (lf 14966989007) (lf 3424565) (lf 1144008871808548908)) (node (node (lf 8633913991695816810634) (lf 7674737355146901635140) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 15772459235) (lf 3359103) (lf 1144024264971305032))) (node (node (node (lf 4630618117) (lf 6124985642184786214924) (lf 4630618117) (lf 4630618117)) (lf 34638576050203) (lf 1957999) (lf 139646433181707)) (node (node (lf 10403094675) (lf 7674566193072293806102) (lf 10403094675) (lf 10403094675)) (lf 125907571875973) (lf 1007675) (lf 1026922976333217832)) (node (node (lf 6644097059) (lf 972868789983297572) (lf 6644097059) (lf 6644097059)) (lf 14027391120) (lf 3162439) (lf 136347495530548)) (node (node (lf 96768634470564) (lf 999917877820375110) (lf 96768634470564) (lf 96768634470564)) (lf 128108474179749) (lf 6442680331) (lf 786508))) (node (node (node (lf 614411) (lf 7674584201973245181964) (lf 614411) (lf 614411)) (lf 11732417495893935505438) (lf 974947) (lf 125351036780572)) (node (node (lf 86871553228934) (lf 972891878788300822) (lf 86871553228934) (lf 86871553228934)) (lf 4899528773) (lf 3318163) (lf 737320)) (node (node (lf 55528894341157) (lf 972874287675736102) (lf 55528894341157) (lf 55528894341157)) (lf 52232641372183) (lf 3408225) (lf 17046683700)) (node (lf 11745452199) (lf 128108608643239) (lf 102263641554996) (lf 139646433230934))) (node (node (node (lf 9961593105864873607178) (lf 6125012668180596998164) (lf 9961593105864873607178) (lf 9961593105864873607178)) (lf 175926222913568) (lf 991349) (lf 13422362652)) (node (node (lf 18143888187405) (lf 6493992592248802672672) (lf 18143888187405) (lf 18143888187405)) (lf 113263322349706) (lf 3375389) (lf 1116987273641361452)) (node (node (lf 2751782949) (lf 1044953872215113770) (lf 2751782949) (lf 2751782949)) (lf 53332690001951) (lf 3252619) (lf 9371999934020294885434)) (node (lf 1466419) (lf 57731273498665) (lf 102263641784378) (lf 1144042956669141082)))) (node (node (node (node (lf 1335431) (lf 9372063008604333998182) (lf 1335431) (lf 1335431)) (lf 16577405079) (lf 131407411962027) (lf 6040420363)) (node (node (lf 3288604689) (lf 972886381095862292) (lf 3288604689) (lf 3288604689)) (lf 14161633475) (lf 206716307144808) (lf 1116987273641295912)) (node (node (lf 4362346525) (lf 8191246169420499304480) (lf 4362346525) (lf 4362346525)) (lf 16040714443) (lf 3359035) (lf 9371972904725949218860)) (node (node (lf 26941055131685) (lf 7674755369545411149892) (lf 26941055131685) (lf 26941055131685)) (lf 15504007363) (lf 3506559) (lf 1144024264971386952))) (node (node (node (lf 11074183301) (lf 972858892767887372) (lf 11074183301) (lf 11074183301)) (lf 105015911276715) (lf 140203773485287) (lf 1144039658738401380)) (node (node (lf 12013723795) (lf 8781370837496880168982) (lf 12013723795) (lf 12013723795)) (lf 56630687899719) (lf 14093884496544902529118) (lf 1026926274868150312)) (node (node (lf 15235063971) (lf 8560054952304818077732) (lf 15235063971) (lf 15235063971)) (lf 1777875) (lf 3342663) (lf 704564)) (node (node (lf 96768634421388) (lf 972891882277961802) (lf 96768634421388) (lf 96768634421388)) (lf 125909249589412) (lf 139647037456412) (lf 15435874380))) (node (node (node (lf 1663115) (lf 8560081960708442816524) (lf 1663115) (lf 1663115)) (lf 17114341567) (lf 1007667) (lf 94564442800156)) (node (node (lf 270357) (lf 8781650060673777647638) (lf 270357) (lf 270357)) (lf 5436416069) (lf 3178761) (lf 136347495694376)) (node (node (lf 94569074278532) (lf 8191237165519779430438) (lf 94569074278532) (lf 94569074278532)) (lf 16711885001) (lf 3539297) (lf 1053944574500241466)) (node (lf 16040452263) (lf 135805324288167) (lf 9060401204) (lf 1144040757645852758))) (node (node (node (lf 1433745) (lf 6493974571253223391252) (lf 1433745) (lf 1433745)) (lf 106115624272048) (lf 8523817079) (lf 139646433148956)) (node (node (lf 4228128799) (lf 7305658338692754096160) (lf 4228128799) (lf 4228128799)) (lf 59928820162635) (lf 3522845) (lf 8412580083304722071596)) (node (node (lf 57727649128485) (lf 1044936280431722544) (lf 57727649128485) (lf 57727649128485)) (lf 17047478430) (lf 3449251) (lf 12885524544)) (node (lf 1466531) (lf 66527500738601) (lf 12483387450) (lf 15301640288)))) (node (node (node (node (lf 1597579) (lf 139654620758136) (lf 1597579) (lf 1597579)) (lf 1107989974287270054) (lf 130857655943338) (lf 139647037456470)) (node (node (lf 11879456909) (lf 999917874464931860) (lf 11879456909) (lf 11879456909)) (lf 55530505150531) (lf 136904835801273) (lf 6040223784)) (node (node (lf 53330676293649) (lf 972891879459389472) (lf 53330676293649) (lf 53330676293649)) (lf 1712209) (lf 3309887) (lf 102260353220660)) (node (node (lf 59926672416805) (lf 8560226106682844512324) (lf 59926672416805) (lf 59926672416805)) (lf 8634112179769926238370) (lf 136348502523915) (lf 9371999941716876279880))) (node (node (node (lf 1368199) (lf 7674521151578461880332) (lf 1368199) (lf 1368199)) (lf 104466155454618) (lf 140203773452463) (lf 16643981323)) (node (node (lf 1220629) (lf 8191102048734865047574) (lf 1220629) (lf 1220629)) (lf 127007083520195) (lf 140204243271902) (lf 128649974612008)) (node (node (lf 12013887651) (lf 7453277329477995986980) (lf 12013887651) (lf 12013887651)) (lf 1777861) (lf 3424599) (lf 125351037239348)) (node (node (lf 4228243499) (lf 999917878491463760) (lf 4228243499) (lf 4228243499)) (lf 61029942616103) (lf 9060401192) (lf 17046683724))) (node (node (node (lf 81000834017446539126980612) (lf 5682272796012252938260) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 17114325179) (lf 111830139851395718072385586) (lf 6442876956)) (node (node (lf 85231410240267290920763402) (lf 972865490777276442) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 128107132035269) (lf 3244301) (lf 15435874344)) (node (node (lf 125355869642884) (lf 972891879862042662) (lf 125355869642884) (lf 125355869642884)) (lf 12765696389844703002650) (lf 3408231) (lf 1144016568389910586)) (node (lf 11215841098488869093392) (lf 135805189808295) (lf 1105972) (lf 17046683734))) (node (node (node (lf 1695883) (lf 972865490374623252) (lf 1695883) (lf 1695883)) (lf 106115221553312) (lf 8523800663) (lf 126450683084828)) (node (node (lf 6375596059) (lf 8560036935707285307424) (lf 6375596059) (lf 6375596059)) (lf 5436465227) (lf 3195179) (lf 94564040409132)) (node (node (lf 90067113590792198824411146) (lf 891820490707484740) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 193520556818464) (lf 3219847) (lf 1053947873035288640)) (node (lf 29140480991253) (lf 128108608659657) (lf 105562176667712) (lf 16643981408))))) (node (node (node (node (node (lf 9518817198302440800260) (lf 9371999957110039068772) (lf 9518817198302440800260) (lf 9518817198302440800260)) (lf 12416606375) (lf 136355080093896) (lf 1144019867529101376)) (node (node (lf 1695903) (lf 882806691967041556) (lf 1695903) (lf 1695903)) (lf 13356277955) (lf 17114783975) (lf 15704342556)) (node (node (lf 14966595743) (lf 936849888300892192) (lf 14966595743) (lf 14966595743)) (lf 7449862223) (lf 3211569) (lf 1144008871808516140)) (node (node (lf 129205167038635) (lf 122060287705182) (lf 129205167038635) (lf 129205167038635)) (lf 7181475939) (lf 3473789) (lf 136352327729216))) (node (node (node (lf 106501) (lf 127555697860712) (lf 106501) (lf 106501)) (lf 16711688377) (lf 7315693645) (lf 737291)) (node (node (lf 1812111379) (lf 828750302432985110) (lf 1812111379) (lf 1812111379)) (lf 15369543875) (lf 1040507) (lf 139646432870440)) (node (node (lf 2617548835) (lf 8560289137286418513952) (lf 2617548835) (lf 2617548835)) (lf 114912791167120) (lf 3522881) (lf 12885426228)) (node (node (lf 97318390292645) (lf 8191291226307494019142) (lf 97318390292645) (lf 97318390292645)) (lf 128108474425541) (lf 109960223064092) (lf 128649974726732))) (node (node (node (lf 106507) (lf 6125039685380314759180) (lf 106507) (lf 106507)) (lf 35738356244527) (lf 1144045712428351662) (lf 105557411561500)) (node (node (lf 10000416900) (lf 972886381230080022) (lf 10000416900) (lf 10000416900)) (lf 1035941177416278150) (lf 3195139) (lf 128649974693928)) (node (node (lf 29140078370853) (lf 972891879727824932) (lf 29140078370853) (lf 29140078370853)) (lf 52232641470535) (lf 3539291) (lf 15435874356)) (node (node (lf 11879702699) (lf 8781695136252470034526) (lf 11879702699) (lf 11879702699)) (lf 108203214782563847118798918) (lf 136348502523944) (lf 125351037239382))) (node (node (node (lf 139275) (lf 8191029990041315360788) (lf 139275) (lf 139275)) (lf 1581121) (lf 1859763) (lf 1035933474257109020)) (node (node (lf 18143888236565) (lf 8560226083593100328986) (lf 18143888236565) (lf 18143888236565)) (lf 1663051) (lf 3424537) (lf 864785690750517292)) (node (node (lf 11745419427) (lf 8560289140584953397286) (lf 11745419427) (lf 11745419427)) (lf 69825498701915) (lf 3482023) (lf 9371972912422530613306)) (node (lf 97318457409680) (lf 9076870067985174806694) (lf 864793392096739386) (lf 15301640282)))) (node (node (node (node (lf 1335429) (lf 9371999958209550696550) (lf 1335429) (lf 1335429)) (lf 16577454265) (lf 109412288176133265261609002) (lf 1026930675263766600)) (node (node (lf 5435957261) (lf 7453367392674450538516) (lf 5435957261) (lf 5435957261)) (lf 13624729795) (lf 1693419988264583272) (lf 94563771711528)) (node (node (lf 12819095703) (lf 8191237162221244547104) (lf 12819095703) (lf 12819095703)) (lf 16040730831) (lf 3473717) (lf 1026915279752134700)) (node (node (lf 8633913990596238000266) (lf 972886384317087812) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 15369789635) (lf 3383707) (lf 13422510152))) (node (node (node (lf 10000375941) (lf 7231790286609372577804) (lf 10000375941) (lf 10000375941)) (lf 11585104751532957909034) (lf 69826438324327) (lf 1106016)) (node (node (lf 12013707411) (lf 972865490508840982) (lf 12013707411) (lf 12013707411)) (lf 15369543813) (lf 1007725) (lf 12482723880)) (node (node (lf 11208532131) (lf 8560036937906308562980) (lf 11208532131) (lf 11208532131)) (lf 6107619411) (lf 3211591) (lf 139646433067060)) (node (node (lf 792728653582860428) (lf 1044953874094161990) (lf 792728653582860428) (lf 792728653582860428)) (lf 127558718603460) (lf 126452897726492) (lf 139646433230924))) (node (node (node (lf 1155211) (lf 8560027917512914272268) (lf 1155211) (lf 1155211)) (lf 12953575611) (lf 974931) (lf 327708)) (node (node (lf 2214780949) (lf 999917874599149590) (lf 2214780949) (lf 2214780949)) (lf 5436416071) (lf 3350935) (lf 139646433181736)) (node (node (lf 55528894275589) (lf 8560081975002093977638) (lf 55528894275589) (lf 55528894275589)) (lf 65426780905495) (lf 3440993) (lf 8412580091001303466042)) (node (lf 12819226795) (lf 135805726957799) (lf 105562176487476) (lf 15301640278))) (node (node (node (lf 1187979) (lf 972862191839690772) (lf 1187979) (lf 1187979)) (lf 106115691389105) (lf 958565) (lf 622620)) (node (node (lf 1279039888305635348) (lf 828752502127362080) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 128656686538890) (lf 3391773) (lf 1144008871808237612)) (node (node (lf 3288670247) (lf 882806693846089776) (lf 3288670247) (lf 3288670247)) (lf 69825364451415) (lf 3375481) (lf 136351925076026)) (node (lf 3959857203) (lf 66527500755017) (lf 102260621656075) (lf 16643981402)))) (node (node (node (node (lf 1597575) (lf 136355146301546) (lf 1597575) (lf 1597575)) (lf 12819161239) (lf 129207851638955) (lf 622603)) (node (node (lf 5436088337) (lf 7674755343157132083220) (lf 5436088337) (lf 5436088337)) (lf 15235375299) (lf 136905775456473) (lf 1144008871808172072)) (node (node (lf 6509830173) (lf 8560181050895361425440) (lf 6509830173) (lf 6509830173)) (lf 14966972615) (lf 3391803) (lf 126455380754476)) (node (node (lf 26941055131661) (lf 8560199085085080240196) (lf 26941055131661) (lf 26941055131661)) (lf 15504007331) (lf 3539327) (lf 125357748158536))) (node (node (node (lf 13221666949) (lf 5903633720499123699724) (lf 13221666949) (lf 13221666949)) (lf 105015911211163) (lf 131407411994799) (lf 1144040758250029158)) (node (node (lf 14161207443) (lf 6493992586751244533782) (lf 14161207443) (lf 14161207443)) (lf 56630687883331) (lf 14093884496544902529086) (lf 12885426216)) (node (node (lf 11476983971) (lf 828759099465662500) (lf 11476983971) (lf 11476983971)) (lf 14564352197) (lf 3178833) (lf 139646433148980)) (node (node (lf 3288719403) (lf 8560226109981379395658) (lf 3288719403) (lf 3288719403)) (lf 127558718357668) (lf 9060122664) (lf 15704342604))) (node (node (node (lf 1155085) (lf 8191246158425383026700) (lf 1155085) (lf 1155085)) (lf 140200686117039) (lf 811091) (lf 11543085084)) (node (node (lf 153933775552532) (lf 6051252716781923729434) (lf 153933775552532) (lf 153933775552532)) (lf 7047028805) (lf 3211529) (lf 15301640232)) (node (node (lf 125355869642914) (lf 7674737338654227218470) (lf 125355869642914) (lf 125355869642914)) (lf 16644776136) (lf 3391845) (lf 12482871354)) (node (lf 16040583343) (lf 128108608413863) (lf 5771788299) (lf 15704342614))) (node (node (node (lf 1695889) (lf 828750302298767380) (lf 1695889) (lf 1695889)) (lf 106115624272032) (lf 8121147495) (lf 737308)) (node (node (lf 6375612447) (lf 7674593220167616217120) (lf 6375612447) (lf 6375612447)) (lf 44535388921869) (lf 3162407) (lf 105564659515436)) (node (node (lf 7046766629) (lf 8191237171017337569328) (lf 7046766629) (lf 7046766629)) (lf 139652943691934) (lf 3506553) (lf 12885606464)) (node (lf 1466515) (lf 57731139051561) (lf 1116994971229945914) (lf 15435874400)))) (node (node (node (node (lf 1335443) (lf 792710508485935116) (lf 1335443) (lf 1335443)) (lf 1107989974287270038) (lf 129207784521898) (lf 139646433148939)) (node (node (lf 14026940557) (lf 8781650059574266019860) (lf 14026940557) (lf 14026940557)) (lf 55530505183301) (lf 136905708339416) (lf 6442876968)) (node (node (lf 10805821584) (lf 8191291205416773091360) (lf 10805821584) (lf 10805821584)) (lf 53331750395977) (lf 3375425) (lf 102260621656116)) (node (node (lf 59926672416781) (lf 1044953873959944260) (lf 59926672416781) (lf 59926672416781)) (lf 1876069) (lf 139647037456395) (lf 136352864600136))) (node (node (node (lf 1630343) (lf 6051225687487578062860) (lf 1630343) (lf 1630343)) (lf 104466155389082) (lf 1144045712696983758) (lf 16644137080)) (node (node (lf 3556941843) (lf 972874286601994262) (lf 3556941843) (lf 3556941843)) (lf 127007486189767) (lf 140204243271870) (lf 622632)) (node (node (lf 15235113123) (lf 7674638258362913259556) (lf 15235113123) (lf 15235113123)) (lf 1777813) (lf 3359067) (lf 786484)) (node (node (lf 7449468971) (lf 1044953874765250640) (lf 7449468971) (lf 7449468971)) (lf 57731273252903) (lf 9060483112) (lf 1144050653250650188))) (node (node (node (lf 95117487743109) (lf 6493929535256949604372) (lf 95117487743109) (lf 95117487743109)) (lf 140200551866543) (lf 2023651) (lf 426012)) (node (node (lf 85232590957989897410068490) (lf 6493992588950267789338) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 128107668971721) (lf 3162383) (lf 15704342568)) (node (node (lf 1324083581899038754) (lf 8191291208715307974694) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 12765696389844702937114) (lf 3359083) (lf 1053944574500356154)) (node (lf 106114751783085) (lf 9076870068535266394310) (lf 425995) (lf 1144050653250650198))) (node (node (node (lf 1302663) (lf 8191075026037589147668) (lf 1302663) (lf 1302663)) (lf 1597507) (lf 7986798679) (lf 128649974775836)) (node (node (lf 6375858207) (lf 972874287273082912) (lf 6375858207) (lf 6375858207)) (lf 5436465223) (lf 3244331) (lf 11543347244)) (node (node (lf 90068884478223274941366282) (lf 936856486981271620) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1585320401457250336) (lf 3375485) (lf 12885688384)) (node (lf 1387172460461703204) (lf 136904835915977) (lf 105562176700480) (lf 17046683744))))))
set_option maxRecDepth 524288 in
private def p15233 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x29e601c83ad02b129de01c8024872b0e54207c48b08d507ae207824502f608ea0f2c1eb00ea079253ac9f30a4529ce12781f3047529c63a586a307ea1d02537c5510b2929b6238856894a310845284a6b86d60df2534c1870481299e1c6841894cb13cc2c24a6385520eba530c36706bd297e23a849294bb0e441c7802494b709141354a59830e106a52bc4b10896124a52ac1870475294e0f7823294a301340258a42949f130425f823b03a20c6c2214a4d8ae6124a525c049008e292608c80f0948f289c2a18a458a62124a521c3870825026e027809b01150b6e0068154850f0a1c16d82c08a5f00cc030452d806a0562267c4cf0a5d0c3615c852d0085028e08380a3061929061c9841880bb023c01682fb00b928fe26a8042947b043c066422385be088a518c39b146128ee017806094730b241714293891212f210ac209042a0a46149829108d528de05281e8946b0e341d74a1783e60902222c447088a0e4c20f49e78502131a2c7c3170591162e18b82c68b130e3420f4587862e0b022c1c1ef045d16064fc854b06f515f601182b082b7277c0ad457b803e056a146c20f08d50a2e25881dd8a4e09aa0dbc28d051611aa0bfc1b7032a04a40ee817e89a7134c25a45758b0a15441bd456d81560332182c2cb06ad088e24e84068437086c2318222837306e41824567806a279a2a9c4a7142d104e2548412881f12a4207440d895210321afc4ab06bd0d6e255835a80bb011c02e417f809605fa06fc04901bd016e023805a840311c4100420388e2080a0ffc47103fd12d625384b4845f12b4117436189560d821aec4ab06b908ce2568232846312b4118449588da125225bc4a7096d0e8e23783a2874b11bc1d2453d8aea14f2273c57509cd14a62c185808a03160c28044ef8b0613ba003c56d000d130e2bd84c28a4f14a4293451b8a52146a289c5290a2513d629484f48aa3154c2a844f38aa613ca2b2c5670ac9156e2b3855a88bb163c22e455f8b1e157a263c57d098d12c62c584b08b0b162425845818b0212c22b4c587096113262c284b088bb15a422e40078992001a263c4c7000d130e26180068a0f11c42834a278956289a25cc4a7097128462418a1093e3014c4f849ef80a627ba176c05505d90196027806485e30154178416b807a05aa0c8c0530321062602981888317014c0c5418d80a606320c7c053031d0b0e01f82c280c3013c0304063809e018a066c03b0199272e02889ca81c7014407142c5807e0b12163c03f058d277614789dc94670e3c14c4a3187320092164c03f0591275e05183268ad706cc04e81e889bf052c4ea432180a6275a186c30d011501b6036832109bd14b629684d485df0154177454980ee02240f344cb80ee07a217ec2fd05060b3c15c430581220c141df84ca89b31364021452b80e602140f344cb82f20b44265451d8b0615ac22e40fb8076044406640dd81f6012406e44eb8ada14aa126c1310361040e01d81030199037612680dd0a3a15242754a2f806206a4516c13102a91386270806c9457163413644fd806a13f2514c48d0451289e197836506b928860428a2082fb012c0be453588da14d2512c1db04d9288e12582688a2f160c28b4a2180e607a250dc0a103d106ae04e81ab03c516362988522892312442b9c4b10ae2160c2c04541865a0df229ac475092114ce2c185408a6315d42b9451588e207bc10044b988fa0dac25c450783de07fa282c58f0b1a282227ec12f02a913ee03b844489ef05fc0368a1b09f913662b684d889cb163c28a44db88e207fc29b849083bb13f428381dc899f15f426d44cd8a0a0772262c53500da133c272400389ee13ec26284cd09aa14cc00144e389c601b2265c06d09be138c26284cb09aa14c4001c0030085141e2be85068007000c15c4a1f82961baa50ec57b09ed13a62be84e88a5b15ec2964a1b8afa1382072c05101c90576029815c943316442b0c5830ac105760e7818c82af055c007815c8a0b01b4282857b09bd1c1e23c8706942f11d425b8a1593a2123a509c03f050e0b122bfc01100460552269c58d09a609962bf84b08277021c1324139827204ec2354a1186aa283e1ff849e941b045c1be4a0b81b603ba504c47513fd27de4fb85148a6f15c4285c5830a1513462b984d10a4609a2190c4c50a6e0c82503c47f056a0d42502c485044e128a501c11b04d5280608c826a93ff129c25c450d8a1a09ac268852293fb08044f0c4b113c21432249c46d092514fe29f858f09d927ee24084be93f3163c29f49f78b1e15ba29cc58f0a7127d627889f38aea14321cec01f00420e724f8c13f03a2062a4f7c1cd031527b624789eb86f60cb62b985750a9d0c8e1918077065927a6128823c820b048408f810504e90dd6147837493cf031c00f815893cb01cc03b837293c704441b943d380ee021c08f42c1807e0b021e5c3cb07a611aa2acc4b10ab227862ba858493bf04cc09a846a93bb00fc18882c0824b00fc24f848305910486092807302410dd602a831105d90dc61ba808706e1276e1ad89d9896214fc2c7857e93af07440c644118956108c174841093ab11b424883a50ae2155e2c185568a0712c428185670b0d274e25582e906c127462b789cf8b1e16324e6c46d08f2124a4e5c0b901c50cce1988333004927262558365065e0d6a247c46d091d) (q (ReplayFast.packedGroup 6 0xe2c1d74005859604b416682cf010601c401d8005064e2312002c041110a0012182c49d060904b619e80158b72001401f8015112a226c2dd85bf0b2a269448982d506f204b44c745bb910600f401d8015059a0b3c4cc895d119a16ec1a6894702da16f244dc07f00e2047a44cc48f0a6e080244ac03f112a0b3c44c4885869a16f2441c2cf05a226fa307c5050a691836240849e8bf712244c245e9953614522e1c907059e24122e0c451040104b62dd812d128916fe01f803d12b116564d282d9135d001600285948b730b2c5544595808216fa096c16d0b7d04ae096812b08b90f0e1e1848f08ba15ba2aac38708420e92286c38b0761125e204840707160ed2002c0050b2a0fa424b850d0b720b342ca8555092e0b2c001808300e200f400a832b12ba26642dd894702da171a2ddc3ad0a5916e624b82cb010601c401f85c08b2b155424b82cb010601c401f85950b720b5c2dd85c1865626922ddc08300e200fc1a0832b131916e6165803f00060d5c4d745958596000c16682d10b2a0d5c4cf459585a2155424b82cb010601c41a0832b137d155624b82cb010601c42aa859505a20cac44d45a78a16080a2cac4970596020c038803f0b29155624b82cb010601c401f85550b2b0cac4494555892e0b2c1668aa91122155400184088aab00f444283e900060eb4441816d0b8e14364f5849489770b344bf449780fe01c408f82cb00060d5c2dc43e5807e00ec45580d110f10c3623a84b48387092c50441c18ae2059628581fe8127052c283400585960d5c001c55511761654001849d000a0204038803f007a0b3c4a885c303d22ab2002c8bb0006125c24e859500fe01c401e803b024626cc05e821b044209140f983550bd217ec47b85d30a1a1452001c07f0b2a01c409188bb007a0f9400180d301a20d542fd85d313060d042dd85a70406142c290826d03b205e447e4001800a000418640038aaa024c1f2807f0b2a01c409188bb010600fc01e803b0b8222c445988ab11460ddc0b882ff077e000c0b281c3038222d425d88a88b830d5447b43e580fe16542aa8083007e00f401d88c111a60ddc2e083e307ca119c25d82248b8301fc0388123007e01042de85c112d20ad416c89168b4f050c0a583b70c1d165601d88bb118e127401e821b048a2a9c2aa808300fe0d541bb88f10c1a182c30984b90b2a154450685a691e30b3c49044cf859e0b544be405b899e016a463c485044e1282460c03f059e0b644d848bb940a230424285c3093e01fc03881230102002400a88bb02da05bc4788159080223dc0f488fe91831554502807f00e2048c2dcc03f00760b3c46380d31225143e28781fe8aab01fc555807102462acc46988c10aaa00fc45d85b9123a244c55b8925155e0efc0b885c08b7300ec0698969119a05c455b88d08aab2aac03f807102462acc46988c1001200540ac88bb11e200f401d816d0b7e16e42db896906fe22bc2a6855501a2142c293820104d607b4122822491e300ec45cc8b901a623c245dc03d007622ec06988f89557089c5554ab7810601c455b48d3810601fc4694ab788020caa559caab044e230401d88cf00fe01c409180d312452aae460808300fe261c25188d389020dda460c08300fe23041bb88d2936700ec430c9b301a6035443049b390ee03444534983807e21e44408ab31305234e03f80711556234c113812291a70d54555849d007a00ec4d988d3117926ce01f89b295570d5455549b381a62adc493891513070b442dd48d3807e00ec46988c905a205c42dd49698b7e046c2dc49679306259c4ad83bb12d1260e4c189b1077a26ca4c1c3bf078a271a490c03f1305165e29385969223142c10048f78c1a046c2fd486381a6035443148c1918212741aa8227122223dc490811b00821832490c0410bf523de03f80710246020c19588f6922301fc0388123007e16fc2dd85b902362aa448882d112412ade01e88fb02e2249a55ac25104f12ace01e888102e221ca4c2c03d007609740f9822491ef00f447b81711241230624084a1130a0b7c55388c0930b020c03f807106560dcc4c24ab182de05b449b48c180fe01c4091803b1182034c4834aaf807e00f41c583e2955b00fc0b7897095572614554c08300e20caa553c03d0076095410d416180060582480c1f30479042608480cc802f004400b801d00460ccc1a242c386320b0a47ec90102de23f2552c08700ee048a144c28905d92a8e24484be852f0a5c23545458aca151229fc0cd044903c629f80f09543121c25e483d89120954260435b871620f2156c36706b50a9615282ad0049278623889e0907b0ff41d74839954220f4179883895430bdc17c88c4953f29ec1be4a9d84022a6e289857909252a66027805303612a5e1d2850f8ab6143a415c87101d220aa4f0c9e10a0d2a562b8850b0a0d2a4e174835a9523002c00d815487930f242354a8f8ad2156c1d14a8d836201ec03781e8951712b42944a898a262a224fec1ef13f92a262bc848e909303ac4244a87839a04dc0b54a85839226e20d0c4710a1614a40d08202827f04f409f846a950727241b285330a9a0df24dcc12f02d5130e0398328824f049c261491b93720de448d44b788f612da540c0a1020e022a53fc319058d29f609881888a0b14142b7482f85ee0bcc4174a7b8aa2161226bc4c709ad) (ReplayFast.packedGroup 6 0x2ce60618514887b121c21e84be966f282c4fac9f50a292cd60f78a9d81862a72540c1cb150129d653a8ab0966704641be4b31902e108c3dd4b2f836a06cc0ef8190965b29cc12781a704f113ee03a84fa96570e3c15383ae87c7122c1f14b29884622ea3eac39102a20ec22e3c5c70fa915d61b58574846307bc1184b27895a12a43b6424180a2014c1204231849608c2592c1c70396106a591c039075d04ce233813316110b6e00f82da91bb11b446e4865964621f406988649647034406a88ae9643073c0c84295852a0bb251ec221147a087258fc1d302d52ac6125826a9297122c58b846a9257252c558892a963b088458dc0b708d52c664d882cf13812c5e0fa8b16929705cc4a54b1783ee009258ac1d502d508b64b68989045a23a22ddc4750b752c4e18f83808fcb1ebc17487e4845f092c117494b9562252a058c0af016211aa57aca950a692b2623c87a48b0308a42c04a09891e14d456447d588ee1f524c9c72b063e1ca23eec47508f21f72206c3870819097e12f8af5047516fe23685be917711b445d4545881a15141af48f7895223da287c50f07490d761b785710ade14cc4e78a0906b9025e04b806c8a0b11d428245938972264c2c9415b8072056a3c8c3550f212a5e54b860c9577053455d4b1186ca1f7255dcabb0ddd2c3e3f88a270fb929d653a820085330aec14c4a9783fe0fa454b4a5b86c6296c4664b0d86ca0df2585c291059127ae23789ea96130ebc01c8154948f11e452348c188da23023d3c4ab09521e9a583c363048a233255bc31f156d2c1615283ae96071104580c20b047513fe25a87f682fb129c254881a825312a429440078252001c27f817c95ff0e2c1d94afd86c613023f0c4ab09521f82207c38b081d2b9e2548ae6949b295c28981ff08aa11445264afb86d60d9c3e14581819a086a2b9ca2706ca160211fc46d0ae507e611e823f00a607e257cc05100a608fa0fcc1f903f6009257bc391028127a64f48af094af15e452b418b838e062a57ac1d1097d2bce0448372915308ec454846a95e3094426048f784ca27e44e9442591ee108c21286fe896f0c7c3cd41eb871210bc0f584b695df07b40ff4aed88c20cdc24f453f849e07cc29f488386de220a575c3e307c22ba618c82c08b7b0dac2de4ae188e22b82573c4a709561fb2572c1f304ba08f2571c1f304ba08ea570c52915bf14841364ad382322b4c0794aaf94e6093c5574add86d6283256dc19b040523de3db842b0e31090e47b844b08aa2a7210bc217048505964ea857108b20592287c4510a1d2b664cd82cd134d2b5e2d3849495ab045c0774ad388e213c427a89f3096211541004691829a052c3484ad189160e5c2354acf829a052c34a47cb86de0d9c3e54ac788ca118456348f788da23da566c46d14992b2e18f837a959311dc23c87d4958f05a41f3449188da1242492c11912492b162a084929493016452448f79456132422888f69587051c368425983e6096411d454386ce150c2c98a61141325445044ac183e612142354abf88e214a2553c1f3048528665538a1909691a360a6814b0d1927464e8848e957b144c55e44b5885e11ec25a4abd88a207fa55dc14b0d2d2ae61b584b4956f046c2dc4ab394ea080a557c44111092ab624084bc955700c40324297852a0a5a554c5690aca2a9e1c4842f08192a8e0f9824f04792a6e018806094f70464145409f813e01824f4c46313d1015e02b81b4948b0974521c489098128ae2388a4c942b07cc1ca49fd86d62a7a4fbc1f304b608ea4f8c24113df08ec08580e293d712a41c384210ab315641d249d18ae214cc4e449b38b4e124a4d7c1170cc9264e23a8a44931b11b42378742930b1904317836b0c31125e24b83b6930711b423885e292ff28ac249497d8842290a4b4c4ad08e227f22c1c24b0a6a27dc2c145378a2a14dc29a495d8a8a0d824acc109043d07060e084948b8314a4264857113e617042474951848a036411e4947823203ca193c3fb064d169e2d38570928b29d413644df87ea137a492c26d0b1a123a2a5c37f13f2152a48bc01102b1241e0808278865b0cb424a45058a0a124a47ec4790e6d23e60a983b491ef27cc10048f1877e16f246ec4a70a5215c429a45d3800a174a469c1c703d1073608c80ee826f04dc0e68190919b120426048c582321e1a460c4a708ea29322b9c573092922ee23c8a4c8e4312b425487208b7f12a4526431d863a16fa084c0b3021100561e68014916b04344e548a9882a27c244dc0490096294a44ac31b03a2022a449c9f906c122160f9821c910711f425a484984aa2a8a421c01f001a05620b0c38d076100060008160902b205440284270f6d205621184210f610f961f2884911b9171e23f847908fa20522dfc2cf0259165644185948b7b11d450a84b4888304dc4f7443f887e02242204325830e06b200ac45f08ca04e40e4816a800b00ec1658015000a0c941678aa911990c9600280150596020c0388325067a00ec16682cf1189001606880048b7712d44e8849289a3134424a45b994f60e021f2c0ed01ce210a1bcc16f0b8d0c16122821a802b226c00a412d825a0b5416b89a8825b263416c8992802b001400a80bd07c9005606a80058b7204b416a8005002a00fc19f8892825b00140968015007e25f42dc803f131a0b641828992864f))) (q (q (ReplayFast.packedGroup 6 0xabc47c4347830e0c94189c1b3013b02740304311884e00ea186c69f0e7a052437443058d222b0c38742ff88b207fa0fec42903f90ade0c38a72850b122c112428185020ba4208845712b90a0621182e90a8909ce0a58af484e3041c08089e8847308e445a88a884930e4c21a841a848f098c0664213843a08840878b1d019907f60a6803a801f003c2be41f9805e01920f8c14b007506e621a884883570c6c54041a1886a2ab20b2c16502de05b44a14165925e05cc4a7416386ce0c320afc47906ca27b2095c32f1525049e07680e71081048e21f84430636130208ec1d1032103a618582c6819f033c41640d7906a21bc074887c819f21b40748872816302fc05886e081931b64352814d0d2903160a381490e8502fe05f86d707d61b7205fc3f107ea200a058c80907da2042048c0d3117d020e0b582130271020605880c680ff277c296407186260a22035c48d081101a6069885c80cf19f408d866680870fec1d8403f86220a3c1644015802a2a141da403b80761134287403b82ca123a015c03b03f202cc01240298dbe004e21186be80130354069885e800b0e3420d400180021862001c24515f9000603f808306e6049c41e862f0002045c08d85a48003000c000862f06ca17fa000c00300e201fc091803f00260024000834d01a2031c43c4001800601c403f8123023a049c014803b114e00040b88229093a22ca000c00300e201fc091803f007622ac1a3834b104618bc06781270052000408e8471000a00ac50185230a3e139c09580d7018a02fc033804309aa28740af816300d60adc26b406788e200ec411812b007e22ac040806900ce0244046815f114a20dc27c81ab098e228414281fd08b900ae09380cf048a1302000c36906da001401f803d007616642e785fb02361734256811d0056208445580c906960d1c135826d048a091c0b781b90122233411280010bc607b41e1402b823604742cc836906da001401f834d01a2032443c826b04da0d04123816f01222434271802b09b1047601f803d0076228c1a688f48193174c2918531139a0d542f14029907a18bc1b2807f00e2048c014811b0bfd00a601f803b115e0d344894003824e033c03f80710076000c4c388cf01a6248c09182710981000e0018983000a049c317807f00e200fc01e803b049200a42ce883d0bf6181409183530bee046c05e8341095a068445888fb122a243c28a816f01220d24064834f00560a04284812b09ad00a612489cd08f215c4285862f000a01fc038803f007a20f42fd812306f202f41a085e90bce166c08d811d0402080c4bf88fb122a243c0f88173050200a2124c62f0006260c03f8071007e00f401d85e30b32273423c883d0bf615bc2bb85790b9e048c2e685510a4e046c1bc84ad12fe09ac458837f11f624541a081bb012209241a480c905fe243c270812b0056279a093c5dd06ee033c13981270c320c1431789cd0aee15442b789cf0ae2142c246807f007e00f401d801306ae08a429f83c106d612e42dd8245085a089423383e7141a16ba1e0c5c90bf218dc283814b06b618d21bbc0cf024e1864182862f08f21234041807f06ee00f400982290a7e0f042fc81ef08e50f064e6856f139e15c4285847908da00fc01e803b094e0dac25c85bb048a08940f683c1078a23240688200878300fc01e803b12b622f41e0834908b90c163178479007a00ec182822103da11ce54e85b4860b27342b789cf007a00ec18284b886f300ec1bc887f01a6219a1bcc0d101aa22c21a9c62f00fe01c401d81230c0a046c43f80d11161049e139862f06a6049c1aa860a86a7000c31d427384e6020c03f8377130a00ec44e42738c82033c4c2800304e6175430d8475017a00f401d8505048a08940f985e90bd909ce4c2808300fe0ddc1a9808300fe0ddc0018071007a00ec4c38965119e034c491812304e60de44bd43538076233c069862f08fa2b120e2c5971561033e24480cf038a176c041807f06ee000c1a9862f00e2048c08d822912110d4e317860500061204303836b0bf907162ed81c4823b15e429385770aa204741bf809904d907160e2807f019e123401e80130a0a09142c041c5838a122430e41c5819e01c403f81230c5e11cc041803f007a00ec24584890c6e181c1bb85e50b3e046c00288b111f624544bf80c9077e0adc068816f012200a456b40cf88e618bc30985b70bb612240e2861d0c560cbc4e68a470ae215bc2bb80d90a1614e42a8835306fa033c55185150bf107162ed85b70c5e184c30c85050b76071413384730c4a27342bb8551141a15bc29c85710a160cbc523837d06a60324067851501b923c61738418913b233c068889c8bb712244c245b7891218bc2ea808300fe00fc01e803b06ee17941b585db1192256c49080d3122a16dc139816f12f1176e31785d50bca0dac30988f10bb614d42bb85510c5e17542f2836b007a00ec041807f06ee22f4069837c8bb717542f2836b0b76122c1dd85da91e323c424585da91e30f144784645859a2672305c0050c15184e242863a8c17182c1b58612824f19141b5861a805300a40938a3e89af135c021435b85520d6a206c421081926362538b26928b11c44c6419f833e2b6a0d0c9450a29067e257819f03422b7a56dc529099214844f98adb04d929be1bd8a6f13fd022e0f081df0115) (ReplayFast.packedGroup 6 0x7cc12e8ae5021201122b5c56b035911a623284690b91174e54f8b0714f5000600085d2874b00041d2428d80020a320fbc00103ed023e000808e878300041e0461d8002252a30dc00114b9022e000808a8c33000458b42a580020a9204dc0010135028e00080a2804b0004012433380020cca309c18715c5183e17f86b88a830d942a0460b884e1e22303c4210f3518164ee83e68bff17dc11f41cf832204740e784be8bfb26844cb835911c917ee20383b08bf3000451845f789561e3a2fac4ab13b5028605088d2816b02d406645ed895612422c0c4ab09910e961288af907490c7618e864513510f0e0e78580861b1d4418f8756860b10041aa849e82ef05dc10140ed860a0c32075c3c301d603b4073883e8bd3076c38d405b9072016c41d82fb1195179e34384230cdd10de1c6843709850c56222831514b1179601881588b3713543b787870e96166c40e45e3894e12b43b845e18fea1f3c1b5880a8bbb1dcc33681190f25176e1cd8185083517560c381b08ba7014c44a4197926621340cb893e81f703ec112432b95761a9c0a4814b0ddd0a3658b828c814b029419540f781ee20722e7ca65039910a621484270dfd17360a185068b930a441f3437d8a160df206bc0c301ad171e25584ad0e3d035e4fa80d68b8b2a2428a45c188da17022ddc26d12fe148422889108b7311dc1f8848e8a1b0ff4286458d849616321bec54d0a42046c1be8a028a3b0e0c28e437d80060df22c6c26b0b1a14d22dbc4230e5516d63b584230ead16ce3ab84270ec910de21b8a408b5f030c2cd45a5895a08fa2cfc88101a222ca2cec4670271166e08a80f883ef119c0fb8b048a8b15143be81150cfd16663fe88c50d1116160738ab08b03118c23483ce86a30cbc1b7835089cf07dc27343db88fa2ae2139c3f504e50f261ed83c88ab712342ad457d88e229322b4c46d14ad156e23a85c6875307d4568437786ee0ea44c7454f899e26022a5c45f08ce14f22a2c117023619a2196c32d141915062a089cc828305a40a0450388fa092c511859713fd0ea616a89a4826b04d41d4852c81ef2044217881681eb03dc07a860e834b016428181a4848f10d4520422189120874123822089ef0e4c1cb81908987107c20c83eb83a2111a0e9c04b09ed04e610f822103a604e2047c08f09810e96128808f15e10bfe0a582fd88e215a4258855b0a260bfc1d24277952a297a13ac24b097106ae1f5847709b5023e13b8275035612fa02dc8391185009e047802700b60bf2148c2910581114e18482ec8747021c261437f8992114c1d1434f830e0d3c4f8409f805e027a14fc57d06fe1f7c14f837f0f4a108c3458ae706aa1f343c68117063e152c39b437f8afa1a2c19f837106fe1eac3df87af06ca1ebc08b872f018621fc090822711150dfe14f857d0d160dfc2a782e90b021514400458186aa15143ca454f8f221fca2a5c4710b7114f614882c486ff0a7c34587ff063e045c1bf80410d9d0dfe17483650a96272214fc57d0d160cf43fd87b90fda206c1aa879d06e21f6418f811706ca0cbc1bf854d0a9e14cc29e8a27140e036406d880f0eda0c9c551880702420a7c487457d90321a2c2be85811592124c3f28581022e1eac2b8857709de1544506835901de030c397458185d2108c00e873a8afb2b9c345857d08462ca400e87368afb1eac3d787a50a8b045c5414289883e0c54144453f92e60b544b745398a7205cc0b688f28a7323b40b788ea8a4712b4566450f830e06ca27cc1ef09b5139e5518a73049e02cc543822489c7114c4ea44d9889608fa26bc441050906660108011018d06560cc8855109e065442944d58d12030c3a544c78f52109c3f344c58fc62bec3f84473962a106a22ec8d501a2227a1f6c48512b100f601e83ec88af117c531435d865e0d72222c187083d1076233845f0439066620e896b0332250a20ec19b032e24d2208c43f088e0c5420f43ed825e0f0209cc13902d50f761c683b487b30f641ee846a87cb07d45638ad0879f04fc0c843c983aa0c6422140b5816a2c6a1e0c1b714ed0de61e783c886ef0b341678998860712a418143698852109c3804303895612b43af42f9905e2242179c2f3112e0be441942f385f60bcc418417f812a05fa15cc31905910a0e141811b022e191a141c6b3022a192a0b2c37702c9090e34c868d0d69068e21581a284170b444d341e3884623da06bc119141501e625684a90be1006600c85e080d304542c284f301dd01461f280d6803b030c121401983c6007410585110a2613cc2bc8a5f0c860da42fa862900f200640058051018e16cc06d8a0b019a01a2105c51506a617d20f1c0c30b650116114821e803b18fc022807d003a0b2403e801d008a284416041558906127a096c445083903e60f78a74811b0fa4168812c808b01ec037863f06f201140f48a98808b17141bc806f00f6078c0bb817900aa013c022800b00a6006c0288155078224dc49e88df1276212c498816b0422082c181828305a202341dc88b712720ae407c81bd09890f0e415886a81d7211446b80eb10e10f0603d806f0016006c0f1815506ed0de61f488c686ef05c40bc817712510db6075884686d3014c028825d154d0d4e0298051142d06be0f481ae83e30fd40f8434f871a00840c38a590b120d3618a82ec8697014c02a85888693)) (q (ReplayFast.packedGroup 6 0x6540b28692876712342038643084a007419185ff0766174c322c42501f5174e0f9824f154615a42e943b388be0ecc1ab8a130b2917ee322845f0bf50fbe20384970faa0fba322ca730306093c0f981c90c09190e1ee82a706960abc1c6854f0672187225bc4b70ff1190625486ca8c77108c40c46378dd610ac395463587fa2bfa317c73101b6196a04dc25104f20f4c138809a8c571a1c59a876a825304a42b8462988da14a446e84a90f71183e24888dd0956115433c8a9d0e7508860c382208a9f05841ee848d0a9d059e54381670ad518162e9823c87df2cbc1f781908ad32a1c58043b3880e0eca0c5c18b04de08ea0d7c5690de1044e04682e3011d01be08986e0809f014c027806f00f606ba042c489010a098c30545e9865228da1efc3930c09044e2f4878681bf121c55084bf07be044c06f456988561d5a21ec5690dad095e12b843c8bcb1ed421388028b6f0b9c2c4459f884e1d5a2c2c1190a8115a621386be8ab305841ee854f8552101a274c4e90e35148e40b84211011015e0ec805682bb0c840ae84be82170394085810d098113a621587ba8013002443a80d111490da63fa84270f59086e10d823c82db0da40b644e38236138a214c44d0851138e08a865482db1ecc215871480b705b4068805a89c3242c06a888c897712ec48144d3961e1ffa266c4cd1011133e03a8077088d0aee25384d284170b64105428f851e0aec26144cd884e1eea189c313035912ee1668904885311bc2ac41898312104217cc4ad0ecd0bce214871108561ec2069c59f01aa034c434416d85e60be444740ab871602aa075c4bb05aa0b5c4df40bb841a02ea067c0eb02da033a10dc1090435131601c82b08823104420d43d193ba0f4453344bb933e0b644cc417382e605b40b7894082e725340b9892c863b25c4166896e823f01d4042811e811b023418e440d8a9e133c25d440188021032231c58b14fe2ab222bc31f0f7510363e487ff06de1312200cafb162213120b4c16904250fe623c849087db08c42c285148787109c46e41dd891e15c4298855703b90e06029804f15190dfe029804f0365001e1748a51081a25f40df8006823b118c08e8235097d0db6211823e86bb0dac5654351818605cc1014301822e1bca17bc11504ed0afe0ed8704854b1a3412181490dcd03fe08a80fe851303640e642778cd6046c3404127824e04544d7877a84b7096c307426b88fa0d420ddc44b037509862008456846b08d41e1423988e22a2a11bc2370471067e238819e84430a2420d41f7844e0fb20eec46f06fd06ee25784e2804f0bdc013402b95f200aa099c4ad13c1049e332811b0cf503fe08d865c81f7263411f40f38f46108c3eb40cf819e049c1b688d881bf0afc1b940cb81b2078a033c0df035900761f4801d01e612240338a3505520c02033c0f3003a00641f48381055203ec3ea835b076e0ebc0fb81530c36032c122825504ee06ec03340cb89120d7430584c101962bca07dc01d01e60e04154848d07f20a9407d825504c226e407f406780ce077207fc2db04520884233826a81f70fe416d82a909120fa409984c101fe03ea1fcc2a907f10e0600e80f309120c061c0838b00320fa45958300897b11e423b873289270ae42c784bc83932a1c0e44473891203ec41e43f18b6e1d22088c111044907760ee856880cf0a0c1f8806686bb122430584bf03aa089213bc6b707e21e0a0ddc16b07e200a20b5c80d08461ed209cc2a70375043e0f981ea81e70a9407981430ab6124c08783f104ee1fa440987d303e60d72087c2a5003a0fa41c082a9146a1b7c0098ae70ab62b3207fc3e9025e03fc239816a81e700741f482a507020aa41db40ab88be119c232813901560334042810f01e511ce044832914710fe61f483b681ff008400880fe87df01d429741c982d607240d6427787e21da43a3827710250ca603a808906510e061c086b907e21e621c0c3f907de1b72152c01d06b600741c5801907d20a943ea83af165606ea180caeb02d206ec1d742a5803a0e2c24583e9054a15fc575816916110a9600e838b07d20ec2135c3e9075d06ee1c582af061506c6543847281ff00641f482a50c360eba079c39102d61072033c11500cd037e54d81b0814f0dac599409988460ba455440039666000c500406d892615e429385770aa215c42778531023611b4506838112fe09ac180809901fe06ec266806d09c210ac02c8a4909d2148c2c080f3014e037a278c4270a51135e0f9824f154629cc08484d68743036c0f1430b866618720d2c1f312b208f20bbc1ad0bca06c20bac30b052102fe41e831b1091007605f83f5091a05d4364847914e2030c00e83a1136505d605f83f50c9d03be21581a4817f1fd436b86830c521d0405f8a2915460364061811701de13c44f98176817f02fc245862903e605d41278959154505d634187410dae1e0408c8121018621dc2dd856702ea23ba314c6830eca1d040f787cf08f22a72312c61908d518163028a40831f04fc0c7460f83e6043411e45d3821208922e4c46f151d171606185c481e303c41b0408f8b92174c2408611044e0954047460b824612fa2eec487074917262e485f70ba618341f487970c16183c39445d38f3e1e5c3c585f70c1622ea2e4c7730f2e0d5c305846f0bee19b42ee85d30f2502d605a821a808b) (ReplayFast.packedGroup 6 0x4ee213801d03e211b42488265089e27e436389d30d85032e213801d03e209740f9846d0fc2124411e844f08f21f8c06586c6820f109c00e80c103fa07c40e481670cae041c09d81190e161504347413b8e061c2423c85ec820f01d437b40c1884e007406087490952124423c87348183109c00e815d0392059c0b640078392007409d801d084e2374115846d03fa00ec09e81bb029e0a74083816715ce124413284790abe19d43ec87c50182001a083c1fd11ba041c0e8413b884e237409d84ab0e7507260eb81c9084e007423681f10606124422784790d8e1aa432483a10d85075e0e487490e42109c00e846d0922113c23c871d0e6218bc0f141c9884e072400e85a5003a07c411f84ab0d5507561c9861c839300740e4842708da075425684910962114423c851b097a09240bd862f046507562e3801d092211e438e41c9884e072425688dd027507460fe88dd0e0e12420e4c8dd0e4506ee23681dd089a112c54741ad83fa17b437e418b83161d020d5c6850b8a1d9a09ec5c10896115444c411d827a047205ac397016906961308304813312a404c419584aa11ca0b0c089086d01d600e8075002a05840d2843d0136065424884790d91069603a884902c200540d2809b035607c403a883d06c61cfc196865e835720540c585b3086a052c0f781ab0bc9069603a8161002a026c0d284d9092212b43b241a586d220f41b1832d0d05026e05f883d06a629cc12d808b0302026c0da4195895a1aba0c5c4270e55058600a816105e6062c0f8819183fa1a4a0c5c6a305e6062a0b6c1910d3611e40b6419182921baa0c5c6eb029205720b6c5ed0d39058603a801502721b5c00a82f30e821d9409981470e2104e641e8849091229cc11b8aa280eb00740b08075027205b40f886e282db109c3de416180ea005440540758272005403a816d11ba109c0b0843c82db237423a85b3166a1a0a0b3c187068e0034008816908ce27bc534407580ea00540b388dc82d3111418a82ec82cf0adc40a416184e61d5a09cc1390e9904ee47e8490827300542468a7102720f0c3954139802a1d0203ac015027201d409d816d003a07f40f8869682bb06ec2148490827701d43a64139802a202c03ac01d002a0bcc46e404f83ae09e200ac015000601d4027838b076a12341a482a70c32122c1c5822902d204e207dc38b076a0a9c1a4815d01f501d6001838b076a000c286813b003a00542458161091a08a403a825d03490586286816106960f7421a813907a20f9209dc003091a0054114813b084a0074573823e8277122c1c5834b07ba04e40fa816882530ea409c4123828e24da000c9e5000103ce12281d909a102ae0f98604814f059c0e4406d885a23c2001c01d092a000c2a7846d0a6204a42c087ea8007153c0538489002a007424a83f102d611dc00184950aee15442b8850b0846048c2f387f90f0a18e4165892506a201b2001c5790a4e15dc2a885e70eea000c3d640a78a9e007424a85710276029c31482a9002a123421283b508ca119c22f8391045202ac1a281c9053e087412284010a09029e00a854f003a12542bb85510ab6062c211863b0f0a03cc2f380a70ff104ee2a7801d092a15c409d86290f7a05ac24a856f139e1edc21787ad02c61ea209dc54f003a12542bb85510ab604ec0c5c8c10b7e206209dc4230c7603cc3cd835d0ff1048e211879b0ff21514589410789561c32031c0890275007e1c783b4802b018c28680630552007c12782530c86041c137818b076a0edc00a846508ce117c1e781228317190c00f824f04aa00740c541078c86018c154801f049e095400e818b020e06b20c6c4650b39062e0c885711411007e03182a90c6a190c00f8085907a02fc0428372803f007403182a90c6a12542b88195031a190c031801d055218d424a8571032a007c1da81e1076e0054232846708be0e443028b2f14760d142ad829f0c1e156c24a856f139e0fc40b58401096a18aa00fc01d092a15c40ca86430a5619140f98aa30316007c071419580c60aa431a81d103aa06520e8c0630552190c0c881ad076a119422f81d1079d06464c6846d03210756154863503e62a8c2b48109044a117c1da41d1823e09e20cac1f314e62a1c10d4191884a14a2091ca3d001a0c4a083c3b507222c8207dc0b50271018e031864301f60e2c08381e1076a14bc0d9805307160ed42458349054e05745978339027d041e07d8063020e20f405f825703ce01cc1b941078c86041c07dc0630c86123407d81e103be125c203852f055e0ec43ea81b308be064402984e70c3503ee03186430246190c212801d076603ec0f9824f14e6110410d418d876a0edc00a841c8247095424488490396048a0a0c4890c1501d603a8425031901d61c5813900ea02d2031c0630716190c0a081ad036a0ed454c852f00660a9c0ae8137032a279441e4195891601dc27d82c107cd05760c1830a8283018c1c581410916190c26b815d016a109400e848d031a04e424b418d80f208fa0a0c0630c86041e26b8194816b07d40a04075891611040c68321031e022423440638c86123403181ad0bf60fba031c64300c601d441e825504f6041c42484890c16075420e80b4832b007432240758c86109400e88dd0f42010437140638c86007424684070766095424488490c1601d40ea81d100c6)))) (q (q (ReplayFast.packedGroup 6 0x5202bc479091e15dc2a88a6b0b7a0dac07a84330862025c1bd401380ae06740ee86b70c9e004c351419d8d9a1abc32786a305d61b4a0cdc3310391063622f818c82bf046c557413d88ee057a08ac0cd0e9503e62cd86888027030c009402985ce224c28440138c9e1b4c08a8057090a03e435781f30026080c288850b09e614840e689511405004e0f98471002609b429084ef0a1607344a3820101b211540cf85290d2629a401440138286076409e80130d2503e6327811501f214541be86e2802711c40f983250dbe12a4009828b12a2173a09ec19b033a2b4a02bc64f0dc21a8c061801d05ea1adc08a86d3092a04f456b85bb0af206740a180570d250bd6370864f0d46030c00e82f50dc6297c29b85710d5e13bc55180d90da60bde0618ad485eb1b84327801d107a0d8c19686d281f711b407d42b79086038a0d5c481035509461288487097e10d42ee81f3051f2c0c05542898b320a243c38ae10e950a2625384ad095220743b78613102d09d6069820d09c102360468042808b1224022415d823608a40ae415587f605520c8cb230761057e23d847f0fbd053e03d807d0891053621584c882470cac36d8715028e1d12079c531092903360038143003a03340798740819b1ce435180cd00860d6c3a385b90ae211dc00e872b0e7e11b4255873502be274417a8528819b1ce439f872b003a12542bb855115960d9439a40b784960922047c56d019a02dc1a2403b82ae00ec38887410452048a01dc14f011e05240a686eb05e600ea0a6c08f029e06440a4815703ca0a24393814d04e90a26047814f03f906460c886a2829f0074047412383ca053c09186d6811f07940378157011e09d611489368437115454b416582ca086c495424192c227141e289a8844f258c1df89aa84430c7c021421f85b2010a10dc49d02e5015e08c852709ea09b402b894680cf2c94033421782f616dc1b040c992260b3c48e408f811e0322062c24f03e6086a047c08f018a2b3c37641e386ee010a08dc24f15460adc08d81f3048204e407189cb001a00840ea84e708be085c2a481e2842f093c55182b70236038c0f982411396003401081d509ce117c09c827907a6078e17684c2823714ac483408f8db2031438940438cda1ca4021879f000e050c04780c315ad03ee2588abd0921023e021801d0f3d010e3c9878900861e5c04787a1023617dc0f1859101f5076e25184830809046e12282f70ea207743b9872912020364021879708de17dc08d81ad0c0e19b406185cf0f25046e0ee87730e5219b40618115023507161c6822107b9010e394808f0f4209d43a8879303ba1dcc02182451406147c4e780fb89721e2a021c2750ea2010c24281f3043e22140ed8a87042d010e394804304ea1d42021c0fb07162b041fd82270ee61ca4308866d0186045408d80430faa054c199411b8d721be41478147156503ee1138773090a023c3d0878b0f26046c0e28751059a091450185970971023e39482f70ea203ec047877281f7120411383a4811f1e4c04780c30cd9023e24082f70ea21ae404782030a2213cc57282890cd9023e0f9825d011e18440a181470df2184c07d8a4e85ef1ca413ac7930cda045c0618b370f1d07160e2827485d7030c08b8b36859b07cc2b480aa829f053c3c0428f851e1ae215fc46107f6127a15ec5270a26146c1f642b982a6054401242ad890a08a2121c36b0a05058e076811b02c6090c39281470de909de13b811705ee1dfa152c01d08ea12420b0c58902c229f214ec2a907b9003e0078a7880db15c42b78533139e01b214cc6c9057e1dda147ca250df109ee04484ca82e3254c0b8898a84df2a944eb417986660d12004c00902f2034a068c87b01a222b2130c4850945097e44482cd110d085e0f98109042d094e1878446820b041413e4249803a154a0edc3fb0941053e36b81db0e2102d60c180b4807f0ff401f814f0572299a11fc355140908ee58f8b1513f508de5438b1f047508ce56c82cf05aa2642115c39102a20ed2112c46506920cca10ec199002d04fe4ef813e84170e3420841f784162c620fac54b14260eba0d8c12f0361079e23886a083c711bc27841e1829627aa0a6c1db0dd505260a48a1f0d2505260a4814d0d45077e25389fc83bb07cc12781f71545075e05f8373107907461ab89bc83930bac15182988377129c2ba41ad83e629520d5c1f30c26097c12e860a82bb12240ae416d8ffa115c3cf413f827e0c4a073c0e7144d058e1cf82a4826f13dc09b83e282bb0974442414f857a0a3a083c023122d01d60ab807481bf10d41c980de80db058c03682ac81e7062c0ae40c7806a15ec0634007802a001c00e80f30e821a0c061813c81e7001c03a8015020e1e0440a81f3003a0054179832501e62952083c015000e00740838683029e11e424785710a162ce43b2414f800e00543e7413b8fa211e40d540cb8ae215e428585170a4e0fb2060c4a705f1001e003813b02da03040f887a7029d030600e800702da07f409d80cb02ce03020b6c0070e55032e003813b0195053e00e849108f21aea065c01d0b4a032a09dc0070cde001c03a80150eea0da426385850f45041e00a818a819708fc255875281831bec23c81ac800f0724003825d03e6109c06081f1020e032c11e80d9027622ec5238640827704ec25584a90f81) (q (ReplayFast.packedGroup 6 0x6940218371080209dc06481f6823f076400a8b310511047612c856a814f07cc053411982322012053c15103062bdc53980a6823302d408c81ab034a206440687d700860ad40f984850a7a1edc23f87f9064612dc1b5898114de09141664119902e045400a81430232030c34341198b4e0bd205ac35303e602d420741138b020372085c3cd07aa11aa083c01303ca05ca07ec121121103b62a68add0d1102460ab81e51172024409180ed02c6077c14c4085810a10fa078c1f3069d02de15382af0c31025629a85790a4e15bc4e785710a2e08c42c1858d0386288c05b80fd037e025418381d281bf15e429385710a2e2ac4511817f045d03760e0804301be1fbc0e2867701ba04843bc87e3023210041b883551245037e07887f101ba19dc3f182f50aee15443bc811914d61f0a06ec7e301ba02fc3f7800b0801037605f87ef003a047a05fc23f0083010c0208012815309cc00940a593261cfa045c529095e12a42be874880af0bd42b8850b003a00540a181af00ad01d61f885070b6901ae55a827103ad006e408816d0646101c0f882408017002c00d803d0109006e00581b9071a00540d8814305ea15c4285848d0036075a027c4c1063612fa024c815019a08e43b2400b85ea15c400084b300160b2c06f84ab000e050c285846d004614a40c585070b3d008e00381430a1611b4294818b0a0e1d9200dc1ed0221002e42480a900d6002c003801b020e0b0c262811280370c3c4eb400b8152012400580bf0885002e21c80750036002c045825504f1006e00d8075009202a40358087088629fc003802304260562024c1cb009d006e1878075014a2a6441e8255009209e2005c01b00160a2a054c48700d612341338255107a21240dc8363042e04dc08580dd07920a1408e80a881bb01ac09b8217107a06e412a825704ce037209bc83d04a2096c051809a81bb0d8c243848d021604dc054c357003a262446888e9045a25b40548763037a0cb406e4217907a02fc4f142138072044a0d7c6370a0e06ba0f6c1ed0549034e069804283e3089c1de83bb12ad04462448263022213020a7c34b029d079e00e83f31021064622881ff09790356153801e81a7034416c80d280f30cc4519403d80f20e2c24581f308d600f41a980b5816a089201ec0cd002a050c00e80d506b6122c03c815f0716005424681f308d60cc40f38a2d032208a401e40d5884a015a01ec48d007a03520afc1f102bd02d60a880b480f3033400a807905ea15c428581430a0e00740d7805680f3033417a85710a160e2c00a81430a0e01e42458151044a2bbc2354079803a0d2c03c85f106da17aa0f8c1f30236093c1474175829a1ef207dc157000d015e07d844b08aa136a023c04700ad04be186876281ab122c1c581f3042500f6021803d08120054097403d87ae122c0af81f305b62a4427e803d04be103406a826f097504be021871b03e6122c0af811500de079431f8013028e07c449b881105b604bc24583c102e907c61dc83f3080e25d2048c09111fd078627289f901b6085c52941c589660712064c5c3093a03220e2c0df0383010436640df8fe203c43f7804301be06943f340df8e72037c3f583550c1a0fa40f086cc81bf1ce406f87e9070a0d5430683e90d9a052c0e0819d0f510706257821a81bf0ffc06f40f181e220f400e83630fc6047e196867681e303c43b08739023e131c00a81430a0e144c2bc89cd0f85047e0998143002a1f9c079c1f1002503c6246804481470adc551404d86ee0b840214049823e028a023c0f1008e15c417a40478bbe145c44d85f30a66142c2808049009a03cc0e0814303fe116c0e2804706c218520e2c049009a0d842e541c1800e03c2079c0f101e6068e0a1800681e703cc285804b0a6607fc22d81a30c2e03c400e83108347012402683610c45012e0e2814303fe07b41a74047808e012c0d140f3838203c400e863901e629420e0c63901e200740e080f381e6158a0e0c0f1003a013402586330c2e00542118143082611640e085de85eb007424a41fd8186080a078c04d05ea03c42d585ad0b4216a417b89c881e30bd40fe80f105f218843008a4b09da139444d80010bdd0be60fe860305ea18f43188049009a292c08c84ed09e627e42928a5b06bd03c6024804d008e17642e8873f0bae046419780f085ef151c28d889b0002168a17ac6310b6207f4024804d008e0bd43168609023203c4197861e85eb012402682f5149613b44fc8a610c4d0bd60fe8602859b1214166424d90a2216c1e2885683fb18c431e81fd0bbe0134024824d06be0d8c4e48a61107a187a126c0490a8e13d428d82f7113607742d141fd8bb201240ee85ef1136146427982f70b5501f61cf848d007501ee1fa801280ab123400e81fd0229014e029805500f601f409640d190c603420c2c24d0369008e011839b030a079a152c1ff02290a2e0ac837e83cf106c1a6841e822f003407140ff8e7e03fc08b865882df25540b7897681d703ac02141e38646078a092c587062e163c1ff812481d7165450980ea821b11bc0f3400189122b9412e8ae3148a043400084be82eb0c740ba853e8417138c180865280cf0e3420d820b099e019a136c483141d080624f82ad0949039e0738b0c839b137c00941c98296004a0cfc4210549067621382fe81eb0abc20240978286) (ReplayFast.packedGroup 6 0xd40304003815600c42ea818704b2143c0d681f314d227dc0018053041e07a44e589df00e5014e05580310baa061c12c811500a6286c4304053815600c4287814303e606b400180070432037c03e8393080602c441382fc806302ac018805f011500c6055803103e629a40c3825900a6018405c80b300b60634208406183e629a40c3825913ee014c2fc84111396016a018c0ab030e09640298031001a00840308077025900c60f98187035a083c03e85f900620472039c073022e0562055c00301560314003846f00da14a42a680a9012e2b7403a400381e2000a093c8e713820d644db4123825e25a405240ff8242048c105828301fe051c0cb4123923e24641ac88da814706dc10e4099847a1724049c121024e14e404c405980b20794037881f01dd000e04a839f0816000c06640858912189201ec0930109007600e80a3007a048c099412d85da04b20a6ca1900d904de4fc89cf072601d4054813705ce1064123842d07b601b20a4c4ab08de0ba44ec8136825310fc1f58066821b07842844019803204a419b82be8123043404841458ce6198433d86850486199209dc9f9026f01d44e480a88247001c0a5811481830aa41914055821e004a024c0c100920d9402a411f85960a82021c2cf0085046616a804282270b44021410f87e6010a080c3f7008503f6169804281f70b5c02140f9856a010a007c3ad001d00fe1c6803e80f30a9c03c40f78732066a04cc64d0d421b4417586ac81172a6c0b340238116008c1758098800f001c40440ed800e03b2079c0071021039e003816c81c3001c27440df800e133206ac0070bc501be003806e819b001c07c40cb800e1352064c00701ed0316003817c8183001c3e540ab800e148a054c0070fb5029e00387868147001c39640a1800e1eea04cc0070ca1025e0038688812b001c40b408b800e1b52042c0070dc901d600387fc80db001c40e4057800e1efa02ac0070fbd01260038800807b001c3ac402b800e1dba011c0070d61007600386c0802b001c598400b8e36001e00e80cd0016005417a85710a16012c066800702860bd42b8850b0a0e15dc2a88533003a0374101802b0eb6039c3b1401d85ea15c4285800b003a005430980cd000e1734024401d803a002c02a82f50236008c2b8401d85ea15c4285801d00aa033401e805700da1d3c0d1850680db0bd402a80cd00da032c3b2406d85ea15c4285801d019a00540c9800b0816004c02a86610a0e051404a4057819a015409d403d80aa202c0058015035a09140c382f50af2149c02a8249085a176c0bb81d904d21e0200ac0cd01f6015c00580750026051c17a85710a1600540ff845b08aa14c41c6846d01ba05d40a6806d0f590056005838d007a00540d8848d02b901d60038143007a004c38b86570b7215c428581fc80470304011403d80ea07cc17a8571007a01543b284ad004501d601e807501f501f62358315052a111203ac00b007a0e4c245846b05ea15c402a833101ba05a425580228017002c03a800b091a045417a85710a1601f404285b500aa000a03ac2f50ae211b400a8143011500ae066807d0cc5002e03a802b00aa1a0c005801d0a6a15dc2a885e1141901d600580551015012602a8764805701543fa400b8056123400582f50ae2011402a8048805700ac0038143091a045401e82f50ae2142c0c880dd09561094515402b807a00540a1802b05ea15c428580750a6211b4089402b82a207cc11b802a810b0bd4298846d084a044a03ec0970a0d015602a842701e6033203dcaa3165a0404051405b872a075202ac05500b6001c00e82f5028615c42ab85550eea046c3db405b80b61d5c3de80a90199016e02a800b0ee9015602d875705ea15c4299805515ca03643d187ad144e037202dc0cd00f61e8c23c81c909f101563de807b00b6102c02a80cd0a6a09cc0f780df15e9015602a875680b70154259805b094e067a02ac475073e015440a87b7070e0734066405580aa06b412287a30b261eb202dc7550e921ee413986bc80ab015403e82f50ae2142c2ab801d0292155438c811b0de2141c0664047923626d200dc47104c9000e08c8003008e010c3a084a9102a1ec400d87f508e2077455b8780808f20540238a110037202400e801b0f9d011e3d88803008e06ac3a0880b08e2026406e40479006205440482f50ae215bc2b089cf008e043c40540478016011200dc4a907f1000e08c84a90006006c0f980b5014e08dc015804303e602d4053823706a608941b88401008e1214560853d07560c8c119404788020dc421f80430026045420381e703ea271c4b380f702d61f74515401b83e602d40538237034a006c0158371080208a413b80fc8057122412e80aa803706940f980b5014e000c11b8a73154605ec06c801b0042065406e840100561eec07b82808057100406e81f305ea15c42b785310a66273c269802b096a0ba43da402b81ba1004269854309fd006e53981a91546093c1548353034a0b2c0f980b5014e08dc0a982b90056139c05680e1018a075c178845f02f20ebc14f822307d2016c3d187bb0f6a011c3d64003816a0284539824f150e000c15483b508be02aa001c0b514e62a1c0ee80d5058a000c042801a814302d405381f3002608dc0508165045224aa050c11d0302035405a80a1146e09ec164811f0356))) (q (q (ReplayFast.packedGroup 6 0x134194808300390046001800f0932001c13680110412023c0438b0a8023000c00381a500160cec00082f3140a079424c807f001e0484136821d0592124c044808302e60242005c003001e2814090800704da005c00580150591002e001800f140a048402683a30015003e0018499140a048400381a507d20374255829b06720d0c00081e502b60bcc011846b07062194084820d04220262003c003000e0554008800d0932006c19c83a7001e0004011846a80370874162804c800f000c0ed8003003e2814090821d000e006c012400780060cec00380c703f202f4502801f043a126406e82f306460794202804d06ea2ba4160812507960f5c1ef8087015e07cc0c780e3024603fa012c1e3003f001c006800f003e008e103801c803f0ce40078007080a042c00ec003140a041a006c2610005001e003800d03c6000c19d8331140a048400dc2c1002b021c005c08f10c9001e001826106720006001800d140a0e0400081a50182005415683a7016e11aa000c00300160034000801b041a0824084823d000e0a8c1368a0501ba0dc4090838106860a6c2428211027e127c2358159004a0fa416e8383073a0c4c20b801d0dae024c0ec809d019e051200ec4ab0b92062c1b4843d0296007a00dc003140a04841a18864800f000c50281210686001c43240018006002c0068a0507020d0c240860d027e00040ac8313039e006c0d08071048d006e0018481039e08ec20282a30c3200940428111082a039405d84be801b000c1a28a05001a027c00885e9030a14b40da401180060694191400d868a0034008801b000606942b3401b8006006c2514011800600341a2800b0022005424c8135010100460018345034a0b9424c807e801b000c006849f09060b94075400d800600341a280110037120c026819905890046006804d00220f2c29e4011868a002c2338080801b000c1a2826d002228ec03b800c8023000c1368345140a06d413d800d809a0664164400b80062814008800b04da0aac1a28035005e06d40d981c7146e09ec164804c8017000c0088a05001a0d1401a802f001606d40d982c1038e132a006c323000600e401981b3036a071c1a182af01ba00340088a05002a0fa400d83b9144209ec50d80e305820dcc176805100461a2c00e865e8047000c46681a1154208d41bc401f808e25241ac88e0803b12ac00e83690c960bfc33d401d86ce011c4de89ad004e216200dc0f5002b000c24f848301d5002e01b81e2800f000c15884850146082425140058ec61cfc33885af0f99000e002800301ba038408a80a90016001c1b7806c800f0cbc2558471003627e44e7800b0bea001c441806c800f0b9c003842d14ce025409580a08007002c00180cc800f001400580150006037c00e8115012e00ac003846f0016035425884c913e60af401e401d800a029a00ac03b000b002c002848b002a00c40af4015802a037c06e801d000e007c0a48094803f005406f80dd128a0354002813704c90056002835b01ce0c8c06e804906e20742002c0290016007c02282a904560054002832904a6008c1c6834b146a299c1a482df02f20664229402380160054002832904a603cc09e80c9007e0054002802900f20c2417740158052002c02282a901e6008c064804b16560aa401180950712005406282b3027a0fa41e3802d0ab9012e0058029008a0aa401180c9087e03cc09e803f80960372016cabf0229008e01f8a34800b0014014801f001610fc1c68349008a0a74154822b029e089426780670252069c07b810507a60a3413c40058052002c00f8115008a0aa41158193073e03cc029838d06960a740d88a59000a299c1a48225145e069c06e804906e2093402a802302de00b402b83d305da008413f8103023e117427584dd00ba257c1e289a680af09f413c8205051a083c14b405580520114154833f0099014e014800b01e6032406e8015012a04f4024804b00f20b9c0a6404b802a014a022c0f3080e01540fa8044803f00a4020800b003e10b4064838d053a0014533857f02620bb4044811b0311007e00f8041001600a421f829d0afe0d3408d8160803f0104079800b027a00a400f804b053a28bc002404b81c2015c0088064803f010407080290552002c0258559003e0164079404b8082002c014804b01e6002c2bf80e100b304f402bc0dd00a70254178804906e226ec41482bb05d2015a025c57f0552299c06e804906e2114c4e189a310b60bec05040458646039c4d480f9015100a6005806d094e02c408a800700260674050400b8016045401480cb12d1002e022802b014204e402581e500160454009809708e2051c077805915562092025c1d900d601ba022c02b00620112014c0dd002a037c07081150052012c01580db012d012e1c6844500960b9c09d8508805302a4197801501be0e34070811500a61114014804a80a700ac054832f002a037c08a8097021a045401581ef0152005406f82a502860a7403a80e70ae5013e1b9804f06e100c60ee8053013600c2029c053016a01ea029ca7301ba0774127818102360504064809502f62a8c06c804905020282018c1f300060454238806d094e046c04a80750062001c00a8a6d157e15942c881eb01e6143405480e7037500c605484a7022a02542108abf01d9000e05581f314d200c42878003015a) (ReplayFast.packedGroup 4 0x40402280150f8d003639f84710ec607bc1b887ff00860a1c509800d001e004400d86c5049605c2021c0430226087c4d34045821e1fda021c9c1008626c2007c32f08fa12ac01782b3050e284c006826b06320f8428e853a800f001c0078119134101060138001004a03741b880410646011c00f8044808f00741b3801b0eba1cdc06b8674808b247c49380fd121d010619e8000807b0094000400d807a003201dc275001900c6104800c805700c40064025804a0032009c20d0019002617180448007000419e802b064600340098025067e00340228003008e0b040178291040a0854020802700760022023c43b062e0a4a022c00d009a00940464041809e290a006c00d00560102014c221005100fe34082210cdd00f610383d880230044031403b80222882001c463000500e65768002806f0c9c00140359422000a019c49f000500c624d8002805f1214001402d8906000a015c355000500a60088774804f00440904025893a000a011c0110efd007e0088276803b0dbc1b287fe803700443bb401980060d540004017862e0dca00ac0190005004605f80028017002c007821f01f626541ac88e2801f087c07d899a801717f408c8126800f266c07d89c08003000c502820100060984001800f0932001c0d2826d00160cec03f80010022)) (q (ReplayFast.packedGroup 3 0x401a89dd095600f40168033067a00dc0078007004e004c0058a4101b2042440a80d1007e029400280c308e201a2009c001006a00f4007802d00660cf400489dd01ba2ba418c802106e6038c0054001807a000c06e8019000200ac008853d01d22774509858b058e07ec005808701c500460008019004e00f4001800f00120d0406980130062042411e400f80320c8a006c03d08c20cd401940058052008a001c00300320c8c0024007805e00f419f8032800b03740138041000e0074002801a800f0dc4006803d000d003600f8371001a0094491400d80821ffc3b1802f006600e41a0800d003a006c362824b0076) (ReplayFast.packedGroup 1 0x28001006a021c00882c10006003450a4005801e00f4000802d00660cf400480dd002e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15233 : (runProg 6 (evenMask 217) (s15233,get4 s15233 0) p15233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h44 h56 h64 h68 h76 h84 h90 h91 h106 h107 h110 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u109 := (R u126 (R u110 (R u106 Z2380 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2386 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2391 106) 110) 126)
  have u78 := (R u126 (R u110 (R u106 Z2393 106) 110) 126)
  have good : Claims4 f s15233 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5852 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1311 u28 28) u30 30),Z2706,(R Z4439 u109 109)⟩,⟨⟨(R u71 Z328 71),Z7080,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u1 Z1663 1),(R u121 Z3045 121),(R (R (R (R Z5039 u56 56) u78 78) u112 112) u120 120)⟩,⟨⟨(R u71 Z733 71),Z7442,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u7 Z1986 7),Z3528,(R Z5267 u102 102)⟩,⟨⟨Z1051,(R Z7749 u28 28),Z1051,Z1051⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3874,(R (R Z5640 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6173,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z1391 91),(R u62 Z2777 62),(R (R Z4623 u109 109) u112 112)⟩,⟨⟨(R u71 Z368 71),Z7188,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1736 u42 42),(R (R Z3119 u122 122) u128 128),(R (R Z5082 u84 84) u90 90)⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),Z7481,(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,(R Z2053 u56 56),Z3615,(R Z5336 u90 90)⟩,⟨⟨Z1095,Z7815,Z1095,Z1095⟩,Z2573,(R (R Z4059 u78 78) u90 90),(R (R Z5706 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),Z6919,(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,(R (R Z1498 u94 94) u125 125),(R Z2873 u120 120),(R (R Z4726 u56 56) u120 120)⟩,⟨⟨Z446,(R Z7252 u28 28),Z446,Z446⟩,(R Z1813 u107 107),(R (R Z3260 u125 125) u128 128),(R (R Z5146 u84 84) u102 102)⟩,⟨⟨Z859,(R Z7518 u44 44),Z859,Z859⟩,(R u106 Z2177 106),Z3735,(R (R (R Z5405 u56 56) u90 90) u120 120)⟩,⟨⟨(R u7 Z1146 7),Z7846,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2625,(R Z4170 u84 84),(R (R Z5792 u107 107) u109 109)⟩⟩,⟨⟨⟨(R (R Z295 u78 78) u102 102),(R Z7043 u28 28),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,(R u91 Z1597 91),(R u121 Z2956 121),(R Z4973 u78 78)⟩,⟨⟨Z637,(R Z7316 u44 44),Z637,Z637⟩,(R Z1866 u68 68),Z3384,(R (R (R Z5190 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z940 u3 3),Z7625,(R Z940 u3 3),(R Z940 u3 3)⟩,(R Z2320 u46 46),Z3803,(R (R (R Z5563 u56 56) u109 109) u120 120)⟩,⟨Z1222,Z2661,(R (R (R Z4304 u56 56) u90 90) u120 120),(R (R Z5819 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5860 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z1370 91),(R (R Z2718 u84 84) u120 120),Z4467⟩,⟨⟨(R u71 Z332 71),(R Z7130 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u65 Z1692 65),(R u121 (R u91 Z3057 91) 121),(R (R (R Z5054 u56 56) u78 78) u120 120)⟩,⟨⟨(R u71 Z742 71),(R Z7450 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2007 71),Z3563,(R (R Z5285 u109 109) u112 112)⟩,⟨⟨Z1070,(R Z7792 u44 44),Z1070,Z1070⟩,(R u57 Z2518 57),Z3878,(R (R (R Z5660 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z6705,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),(R u62 Z2790 62),(R (R (R Z4640 u56 56) u109 109) u120 120)⟩,⟨⟨(R u1 Z398 1),Z7193,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u106 Z1752 106),(R u62 (R u57 Z3129 57) 62),(R (R Z5106 u84 84) u107 107)⟩,⟨⟨(R u1 Z817 1),Z7490,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R (R Z2080 u102 102) u112 112) u120 120),Z3620,(R (R (R Z5360 u56 56) u90 90) u120 120)⟩,⟨⟨Z1108,Z7825,Z1108,Z1108⟩,Z2590,(R (R Z4087 u78 78) u107 107),(R (R (R (R Z5729 u56 56) u102 102) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6942 u44 44),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1556,Z2877,(R (R (R Z4912 u78 78) u84 84) u107 107)⟩,⟨⟨(R u12 Z497 12),Z7275,(R u12 Z497 12),(R u12 Z497 12)⟩,(R Z1817 u107 107),Z3321,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120)⟩,⟨⟨Z877,(R Z7561 u44 44),Z877,Z877⟩,Z2204,Z3756,(R (R (R Z5412 u56 56) u90 90) u120 120)⟩,⟨(R u71 Z1161 71),Z2640,(R Z4186 u84 84),(R (R (R (R Z5799 u56 56) u107 107) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z7051,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2963 121),(R Z4987 u78 78)⟩,⟨⟨Z654,(R Z7393 u44 44),Z654,Z654⟩,Z1879,Z3443,(R (R Z5201 u90 90) u112 112)⟩,⟨⟨(R u91 Z958 91),Z7631,(R u91 Z958 91),(R u91 Z958 91)⟩,Z2406,Z3833,(R (R Z5578 u56 56) u120 120)⟩,⟨(R (R Z1233 u84 84) u120 120),Z2666,Z4374,(R (R (R Z5829 u56 56) u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5866 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z1375 91),Z2743,(R (R Z4504 u56 56) u120 120)⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z7147,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,(R u65 Z1700 65),(R (R Z3093 u28 28) u64 64),(R (R Z5066 u84 84) u112 112)⟩,⟨⟨(R u71 Z749 71),Z7469,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u71 Z2016 71),Z3569,(R (R Z5300 u56 56) u120 120)⟩,⟨⟨Z1075,Z7800,Z1075,Z1075⟩,(R u121 Z2542 121),Z3882,(R Z5686 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6895,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1470 u30 30),Z2842,(R (R (R Z4663 u56 56) u112 112) u120 120)⟩,⟨⟨(R u65 Z422 65),Z7199,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1761 u102 102),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z5113 u84 84)⟩,⟨⟨(R u65 Z843 65),Z7501,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 (R u106 Z2117 106) 121),Z3645,(R (R (R Z5382 u90 90) u107 107) u109 109)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),Z7830,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R (R Z2608 u118 118) u122 122),(R (R (R Z4111 u56 56) u78 78) u120 120),(R (R (R Z5740 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6968,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1583,(R u57 Z2941 57),(R (R Z4919 u78 78) u84 84)⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R Z7288 u44 44),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,(R u4 Z1828 4),Z3333,(R (R Z5172 u84 84) u112 112)⟩,⟨⟨Z897,(R Z7590 u28 28),Z897,Z897⟩,(R Z2210 u44 44),Z3762,(R (R Z5529 u56 56) u120 120)⟩,⟨(R u71 Z1171 71),Z2645,(R Z4263 u90 90),(R Z5806 u107 107)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z7068,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1638,(R u62 (R u57 Z2972 57) 62),(R (R (R Z5022 u78 78) u107 107) u112 112)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z7407 u44 44),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R (R Z1922 u102 102) u109 109),Z3454,(R (R Z5232 u56 56) u120 120)⟩,⟨⟨(R u4 Z980 4),(R Z7690 u28 28),(R u4 Z980 4),(R u4 Z980 4)⟩,(R (R (R Z2448 u107 107) u109 109) u112 112),Z3859,Z5586⟩,⟨(R u57 Z1245 57),Z2675,Z4408,(R (R (R Z5836 u56 56) u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5870 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u91 Z1386 91),(R (R Z2766 u118 118) u125 125),(R (R (R Z4610 u56 56) u107 107) u120 120)⟩,⟨⟨(R u7 Z344 7),(R Z7163 u44 44),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1706,Z3106,(R (R Z5075 u84 84) u90 90)⟩,⟨⟨Z774,Z7474,Z774,Z774⟩,(R u71 Z2022 71),Z3595,(R (R Z5307 u56 56) u120 120)⟩,⟨⟨Z1082,(R Z7808 u44 44),Z1082,Z1082⟩,(R u121 Z2550 121),(R Z3911 u90 90),(R (R Z5699 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6909,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1490,Z2865,(R (R Z4711 u56 56) u120 120)⟩,⟨⟨(R u65 Z431 65),(R Z7211 u44 44),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1788 u3 3),(R Z3234 u64 64),(R (R (R Z5135 u56 56) u84 84) u120 120)⟩,⟨⟨(R u65 Z851 65),Z7513,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u110 (R u106 Z2167 106) 110),Z3716,(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120)⟩,⟨⟨(R u7 Z1135 7),(R Z7837 u44 44),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2613,(R Z4138 u84 84),(R Z5749 u102 102)⟩⟩,⟨⟨⟨Z267,(R Z7031 u44 44),Z267,Z267⟩,(R u91 Z1590 91),(R u57 Z2946 57),(R (R Z4939 u78 78) u90 90)⟩,⟨⟨Z599,Z7294,Z599,Z599⟩,(R u4 Z1837 4),Z3353,(R Z5181 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7614 u44 44),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2310,Z3778,(R Z5540 u102 102)⟩,⟨Z1182,Z2655,(R (R Z4283 u90 90) u109 109),(R Z5813 u107 107)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z7075,(R u71 Z324 71),(R u71 Z324 71)⟩,(R (R Z1656 u94 94) u128 128),(R u57 Z3021 57),(R (R Z5035 u78 78) u109 109)⟩,⟨⟨(R u7 Z716 7),(R Z7419 u44 44),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1931,Z3500,(R (R Z5255 u56 56) u120 120)⟩,⟨⟨(R u4 Z989 4),Z7715,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2463,Z3864,(R (R (R Z5629 u56 56) u109 109) u120 120)⟩,⟨(R u121 Z1279 121),Z2686,Z4418,(R (R (R Z5847 u56 56) u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5854 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1314 u28 28) u30 30),(R (R Z2714 u84 84) u120 120),(R (R Z4459 u56 56) u120 120)⟩,⟨⟨(R u71 Z329 71),Z7090,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u1 Z1672 1),(R u121 Z3046 121),(R (R (R Z5044 u56 56) u78 78) u120 120)⟩,⟨⟨(R u71 Z736 71),(R Z7445 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u7 Z1990 7),Z3531,(R (R Z5278 u107 107) u112 112)⟩,⟨⟨Z1054,(R Z7751 u28 28),Z1054,Z1054⟩,Z2507,Z3875,(R (R Z5644 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6175,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u91 Z1392 91),(R u62 Z2780 62),(R Z4627 u109 109)⟩,⟨⟨(R u71 Z369 71),Z7189,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u106 Z1740 106),(R (R Z3120 u122 122) u128 128),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120)⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z7483 u44 44),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,(R (R (R Z2077 u102 102) u112 112) u120 120),Z3616,(R Z5339 u90 90)⟩,⟨⟨(R Z1101 u30 30),Z7816,(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2581,(R Z4067 u78 78),(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z6928 u44 44),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,(R Z1499 u125 125),(R Z2874 u120 120),(R (R Z4728 u56 56) u120 120)⟩,⟨⟨(R u12 Z452 12),Z7266,(R u12 Z452 12),(R u12 Z452 12)⟩,Z1814,Z3317,(R (R (R Z5157 u84 84) u107 107) u109 109)⟩,⟨⟨Z864,Z7520,Z864,Z864⟩,(R u110 (R u106 Z2180 106) 110),Z3737,(R Z5406 u90 90)⟩,⟨⟨(R u7 Z1148 7),Z7847,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2629,(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120)⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u102 102),Z7048,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,(R u91 Z1598 91),(R u121 Z2957 121),(R (R (R Z4976 u56 56) u78 78) u120 120)⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z7372,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,(R Z1867 u68 68),Z3385,(R (R (R Z5191 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z941 u3 3) u27 27),Z7626,(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,Z2401,Z3805,(R (R (R Z5569 u56 56) u112 112) u120 120)⟩,⟨(R Z1229 u84 84),Z2663,(R Z4306 u90 90),(R (R (R (R Z5820 u56 56) u109 109) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5861 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u91 Z1372 91),Z2719,(R Z4478 u107 107)⟩,⟨⟨(R u71 Z333 71),(R Z7134 u28 28),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u65 Z1694 65),(R u121 (R u91 Z3059 91) 121),(R (R (R Z5055 u56 56) u78 78) u120 120)⟩,⟨⟨(R u71 Z745 71),Z7459,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u71 Z2010 71),Z3564,(R (R (R Z5289 u56 56) u109 109) u120 120)⟩,⟨⟨Z1072,Z7794,Z1072,Z1072⟩,(R u121 Z2535 121),Z3879,(R (R (R Z5677 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z6887,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1447,(R u62 Z2792 62),(R Z4646 u109 109)⟩,⟨⟨(R u65 Z415 65),Z7195,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u106 Z1753 106),(R u62 (R u57 Z3130 57) 62),(R (R Z5107 u84 84) u109 109)⟩,⟨⟨(R u1 Z825 1),(R Z7491 u28 28),(R u1 Z825 1),(R u1 Z825 1)⟩,(R (R Z2081 u112 112) u120 120),Z3635,(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120)⟩,⟨⟨Z1114,Z7826,Z1114,Z1114⟩,Z2596,(R (R Z4091 u78 78) u109 109),(R (R Z5731 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6948,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1557,(R u57 Z2938 57),(R (R (R Z4914 u78 78) u84 84) u112 112)⟩,⟨⟨(R u91 Z531 91),Z7278,(R u91 Z531 91),(R u91 Z531 91)⟩,Z1818,Z3322,(R (R Z5168 u84 84) u109 109)⟩,⟨⟨Z879,(R Z7578 u28 28),Z879,Z879⟩,Z2206,Z3758,(R (R (R Z5415 u56 56) u90 90) u120 120)⟩,⟨(R u71 Z1165 71),Z2642,(R Z4223 u109 109),(R (R Z5800 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z7054,(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z4988 u56 56) u78 78) u120 120)⟩,⟨⟨Z657,Z7398,Z657,Z657⟩,Z1909,Z3447,(R (R (R Z5205 u56 56) u90 90) u120 120)⟩,⟨⟨(R Z966 u84 84),Z7641,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2407,Z3835,(R (R Z5581 u56 56) u120 120)⟩,⟨(R (R Z1234 u84 84) u120 120),Z2668,(R Z4380 u102 102),(R (R (R Z5832 u56 56) u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5867 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z1376 91),Z2744,Z4510⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z7153,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,(R u65 Z1701 65),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z5070 u56 56) u84 84) u120 120)⟩,⟨⟨(R u71 Z751 71),(R Z7470 u44 44),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2018 71),Z3570,Z5301⟩,⟨⟨Z1076,Z7801,Z1076,Z1076⟩,(R u121 Z2544 121),Z3883,(R (R (R Z5690 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6896,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1472 u30 30),Z2843,(R (R Z4683 u56 56) u120 120)⟩,⟨⟨(R u65 Z424 65),Z7200,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1765,Z3211,(R (R Z5120 u84 84) u112 112)⟩,⟨⟨(R u65 Z845 65),Z7507,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 (R u106 Z2119 106) 121),Z3649,(R (R Z5385 u90 90) u107 107)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),Z7831,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R Z2610 u122 122),(R (R (R Z4112 u56 56) u78 78) u120 120),(R Z5742 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6980,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u91 Z1584 91),(R u57 Z2942 57),(R Z4924 u78 78)⟩,⟨⟨(R u12 (R u4 Z551 4) 12),Z7290,(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,Z1830,Z3341,(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120)⟩,⟨⟨Z909,Z7602,Z909,Z909⟩,(R Z2212 u44 44),Z3763,(R (R Z5534 u102 102) u109 109)⟩,⟨(R u71 Z1172 71),Z2647,(R Z4266 u90 90),(R (R (R Z5808 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z7069,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1649,Z3018,(R (R Z5023 u78 78) u107 107)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z7412,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1925,Z3456,(R Z5240 u112 112)⟩,⟨⟨(R u4 Z982 4),(R Z7692 u28 28),(R u4 Z982 4),(R u4 Z982 4)⟩,(R (R (R Z2449 u107 107) u109 109) u112 112),Z3860,(R (R Z5595 u56 56) u120 120)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2676,(R (R Z4411 u56 56) u120 120),(R Z5837 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5871,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u91 Z1388 91),(R (R Z2767 u118 118) u125 125),(R Z4614 u107 107)⟩,⟨⟨(R u71 Z362 71),Z7165,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1712,Z3107,(R (R (R Z5079 u84 84) u90 90) u107 107)⟩,⟨⟨(R u12 Z777 12),(R Z7475 u44 44),(R u12 Z777 12),(R u12 Z777 12)⟩,(R u71 Z2023 71),Z3596,(R (R Z5310 u56 56) u120 120)⟩,⟨⟨Z1088,Z7809,Z1088,Z1088⟩,(R u121 Z2551 121),Z3919,(R (R Z5702 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6911,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1495 u94 94) u125 125),Z2868,(R (R Z4722 u56 56) u120 120)⟩,⟨⟨Z436,(R Z7223 u44 44),Z436,Z436⟩,Z1792,Z3257,(R (R (R Z5139 u84 84) u102 102) u107 107)⟩,⟨⟨(R u65 Z853 65),Z7515,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u110 (R u106 Z2169 106) 110),Z3718,(R (R Z5396 u90 90) u109 109)⟩,⟨⟨(R u7 Z1137 7),Z7841,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2619,(R Z4142 u84 84),(R (R (R Z5750 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨Z269,Z7035,Z269,Z269⟩,(R u91 Z1591 91),(R u57 Z2947 57),(R (R (R Z4943 u78 78) u90 90) u107 107)⟩,⟨⟨Z609,Z7302,Z609,Z609⟩,Z1846,Z3373,(R Z5182 u84 84)⟩,⟨⟨(R Z915 u90 90),Z7615,(R Z915 u90 90),(R Z915 u90 90)⟩,(R Z2316 u46 46),Z3780,(R (R (R Z5556 u56 56) u107 107) u120 120)⟩,⟨Z1193,Z2658,(R Z4294 u90 90),(R (R (R Z5814 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z7077,(R u71 Z325 71),(R u71 Z325 71)⟩,(R Z1657 u128 128),(R u57 Z3029 57),(R (R Z5036 u78 78) u112 112)⟩,⟨⟨(R u7 Z719 7),Z7420,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1937,Z3505,(R (R Z5259 u102 102) u107 107)⟩,⟨⟨Z1023,(R Z7727 u44 44),Z1023,Z1023⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3866,(R Z5632 u112 112)⟩,⟨(R u121 Z1280 121),Z2694,Z4422,(R Z5849 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5857 u56 56) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u91 Z1368 91),(R (R Z2715 u84 84) u120 120),Z4462⟩,⟨⟨(R u71 Z330 71),Z7102,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u1 Z1675 1),(R u121 (R u91 Z3048 91) 121),(R Z5046 u78 78)⟩,⟨⟨(R u71 Z739 71),(R Z7446 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1995 7),Z3545,(R (R (R Z5282 u56 56) u107 107) u120 120)⟩,⟨⟨Z1056,(R Z7760 u28 28),Z1056,Z1056⟩,(R u57 Z2509 57),Z3876,(R (R Z5647 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6359,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u91 Z1393 91),(R u62 Z2781 62),(R (R (R Z4638 u56 56) u109 109) u120 120)⟩,⟨⟨(R u71 Z370 71),Z7191,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1741,(R (R Z3123 u122 122) u128 128),(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R Z7484 u44 44),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,(R (R Z2078 u102 102) u112 112),Z3618,(R Z5346 u90 90)⟩,⟨⟨(R Z1102 u30 30),(R Z7823 u44 44),(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2582,(R Z4070 u78 78),(R (R Z5724 u102 102) u107 107)⟩⟩,⟨⟨⟨Z194,Z6932,Z194,Z194⟩,Z1553,(R Z2875 u120 120),Z4730⟩,⟨⟨(R u12 Z454 12),Z7267,(R u12 Z454 12),(R u12 Z454 12)⟩,(R Z1815 u107 107),Z3318,(R (R (R Z5158 u84 84) u107 107) u112 112)⟩,⟨⟨Z866,(R Z7548 u44 44),Z866,Z866⟩,(R (R u106 Z2186 106) u122 122),Z3738,(R Z5407 u90 90)⟩,⟨⟨(R u7 Z1149 7),Z7848,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2632,(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R Z5795 u107 107) u109 109)⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u102 102),(R Z7049 u44 44),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,Z1603,(R u121 Z2961 121),(R Z4985 u78 78)⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z7375,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,(R Z1870 u68 68),Z3390,(R Z5192 u84 84)⟩,⟨⟨(R (R Z942 u3 3) u27 27),(R Z7627 u44 44),(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,Z2402,Z3806,(R (R Z5574 u56 56) u120 120)⟩,⟨(R (R Z1230 u84 84) u120 120),Z2664,(R Z4310 u90 90),(R (R Z5822 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5863 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z1373 91),Z2740,(R Z4486 u112 112)⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z7143,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,(R u65 Z1695 65),Z3071,(R Z5060 u84 84)⟩,⟨⟨(R u71 Z746 71),Z7461,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u71 Z2012 71),Z3566,(R Z5291 u109 109)⟩,⟨⟨Z1073,Z7798,Z1073,Z1073⟩,(R u121 Z2538 121),Z3880,(R Z5679 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6888,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1461,Z2825,(R Z4647 u109 109)⟩,⟨⟨(R u65 Z418 65),Z7197,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1754,(R u62 (R u57 Z3131 57) 62),(R Z5109 u84 84)⟩,⟨⟨(R u1 Z827 1),(R Z7497 u44 44),(R u1 Z827 1),(R u1 Z827 1)⟩,(R (R (R Z2082 u102 102) u112 112) u120 120),Z3642,(R (R Z5371 u90 90) u102 102)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),(R Z7827 u44 44),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2602,(R (R Z4095 u78 78) u112 112),(R (R (R (R Z5735 u56 56) u102 102) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6954,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1574 u27 27),(R u57 Z2939 57),(R (R Z4915 u78 78) u84 84)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z7283 u44 44),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,(R u4 Z1822 4),Z3326,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120)⟩,⟨⟨Z882,(R Z7584 u44 44),Z882,Z882⟩,Z2207,Z3759,(R (R (R Z5416 u56 56) u90 90) u120 120)⟩,⟨(R u71 Z1167 71),Z2643,(R Z4258 u90 90),(R (R Z5801 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u7 (R Z317 u3 3) 7),Z7055,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u62 (R u57 Z2966 57) 62),(R (R (R Z4999 u56 56) u78 78) u120 120)⟩,⟨⟨Z663,Z7400,Z663,Z663⟩,(R (R Z1919 u102 102) u109 109),Z3451,(R Z5206 u90 90)⟩,⟨⟨(R u4 Z973 4),(R Z7683 u44 44),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2408,Z3854,Z5583⟩,⟨Z1235,Z2670,(R Z4386 u107 107),(R Z5834 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5868,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z1377 91),Z2758,(R (R Z4523 u102 102) u109 109)⟩,⟨⟨(R u7 Z342 7),(R Z7154 u44 44),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u65 Z1703 65),(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z5071 u84 84)⟩,⟨⟨(R u12 Z770 12),Z7471,(R u12 Z770 12),(R u12 Z770 12)⟩,(R u71 Z2019 71),Z3589,Z5302⟩,⟨⟨Z1077,Z7803,Z1077,Z1077⟩,(R u121 Z2547 121),Z3885,(R Z5692 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6897 u44 44),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1484,Z2862,Z4690⟩,⟨⟨(R u65 Z427 65),Z7201,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1773,(R Z3232 u64 64),(R Z5121 u84 84)⟩,⟨⟨(R u65 Z847 65),Z7510,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u110 (R u106 Z2163 106) 110),Z3651,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),(R Z7833 u44 44),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R Z2611 u118 118) u122 122),(R Z4118 u78 78),(R (R (R Z5744 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6990,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u91 Z1586 91),(R u57 Z2944 57),(R (R Z4930 u78 78) u112 112)⟩,⟨⟨(R u12 (R u4 Z557 4) 12),Z7291,(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,(R u4 Z1831 4),Z3351,(R (R Z5176 u84 84) u112 112)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7609,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u106 Z2282 106),Z3764,(R Z5538 u102 102)⟩,⟨(R u71 Z1174 71),Z2648,(R (R Z4278 u90 90) u107 107),(R Z5810 u107 107)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z7071,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1654 u94 94) u128 128),(R u57 Z3019 57),(R (R Z5028 u78 78) u107 107)⟩,⟨⟨(R u7 Z713 7),Z7416,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1927,Z3458,Z5241⟩,⟨⟨Z983,(R Z7695 u28 28),Z983,Z983⟩,(R (R (R Z2450 u107 107) u109 109) u112 112),Z3861,(R (R (R Z5605 u56 56) u102 102) u120 120)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z2681,(R (R Z4412 u56 56) u120 120),(R (R (R Z5840 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5872 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u91 Z1389 91),(R (R Z2769 u118 118) u125 125),(R Z4618 u107 107)⟩,⟨⟨(R u71 Z363 71),(R Z7167 u44 44),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1718,Z3117,(R (R (R Z5080 u84 84) u90 90) u109 109)⟩,⟨⟨Z778,(R Z7479 u44 44),Z778,Z778⟩,Z2030,Z3611,(R (R Z5331 u90 90) u107 107)⟩,⟨⟨Z1089,Z7810,Z1089,Z1089⟩,Z2556,Z3967,Z5704⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6912,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1496 u94 94) u125 125),Z2869,(R (R Z4723 u56 56) u120 120)⟩,⟨⟨Z440,Z7224,Z440,Z440⟩,Z1794,(R (R Z3258 u125 125) u128 128),(R (R Z5144 u84 84) u102 102)⟩,⟨⟨(R u65 Z854 65),Z7516,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u110 (R u106 Z2173 106) 110),Z3719,(R (R Z5397 u90 90) u112 112)⟩,⟨⟨(R u7 Z1143 7),(R Z7843 u44 44),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2620,(R (R Z4154 u84 84) u107 107),(R (R (R Z5751 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨Z270,Z7037,Z270,Z270⟩,(R u91 Z1592 91),(R u57 Z2948 57),(R (R (R Z4945 u78 78) u90 90) u112 112)⟩,⟨⟨Z620,(R Z7303 u44 44),Z620,Z620⟩,Z1856,Z3375,(R (R (R Z5184 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7623 u44 44),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R Z2318 u46 46),Z3786,(R Z5558 u107 107)⟩,⟨(R Z1205 u56 56),Z2659,(R (R (R Z4302 u56 56) u90 90) u120 120),(R (R (R Z5815 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z7078 u44 44),(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R Z1658 u94 94) u128 128),(R u57 Z3030 57),(R (R Z5037 u78 78) u112 112)⟩,⟨⟨(R u7 Z720 7),Z7421,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1981 7),Z3519,(R (R Z5260 u102 102) u109 109)⟩,⟨⟨Z1044,(R Z7741 u28 28),Z1044,Z1044⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3868,(R Z5634 u112 112)⟩,⟨Z1296,Z2695,(R Z4434 u107 107),(R (R (R Z5850 u56 56) u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z5859,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,(R u91 Z1369 91),(R (R Z2717 u84 84) u120 120),Z4466⟩,⟨⟨(R u71 Z331 71),(R Z7129 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u65 Z1689 65),(R u121 Z3055 121),(R (R (R Z5051 u56 56) u78 78) u120 120)⟩,⟨⟨(R u71 Z740 71),(R Z7448 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u7 Z1997 7),Z3546,(R Z5284 u107 107)⟩,⟨⟨Z1058,(R (R Z7763 u28 28) u44 44),Z1058,Z1058⟩,(R u57 Z2512 57),Z3877,(R (R Z5650 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z6563 u28 28),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u91 Z1427 91),(R u62 Z2789 62),(R (R (R Z4639 u56 56) u109 109) u120 120)⟩,⟨⟨(R u1 Z392 1),(R Z7192 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u106 Z1746 106),(R u62 (R u57 Z3125 57) 62),(R (R Z5087 u84 84) u90 90)⟩,⟨⟨(R u1 Z814 1),Z7486,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z2079 u102 102) u120 120),Z3619,(R (R (R Z5349 u56 56) u90 90) u120 120)⟩,⟨⟨Z1103,Z7824,Z1103,Z1103⟩,Z2589,(R Z4074 u78 78),(R (R Z5728 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6933,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1555,(R Z2876 u120 120),(R (R Z4908 u78 78) u84 84)⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z7274 u44 44),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,(R Z1816 u107 107),Z3319,(R (R Z5161 u84 84) u107 107)⟩,⟨⟨Z875,(R Z7557 u44 44),Z875,Z875⟩,Z2200,Z3741,(R (R (R Z5409 u56 56) u90 90) u120 120)⟩,⟨⟨(R u71 Z1158 71),Z7852,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2634,(R Z4182 u84 84),(R (R Z5796 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z7050,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1606,(R u121 Z2962 121),(R Z4986 u78 78)⟩,⟨⟨Z653,Z7390,Z653,Z653⟩,Z1871,Z3434,(R Z5195 u90 90)⟩,⟨⟨(R u91 Z954 91),Z7630,(R u91 Z954 91),(R u91 Z954 91)⟩,Z2404,Z3830,Z5576⟩,⟨(R (R Z1231 u84 84) u120 120),Z2665,Z4370,(R (R (R Z5825 u56 56) u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5865,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z1374 91),Z2741,Z4490⟩,⟨⟨(R u7 Z338 7),Z7146,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u65 Z1698 65),(R (R Z3092 u44 44) u64 64),(R (R Z5064 u84 84) u107 107)⟩,⟨⟨(R u71 Z748 71),Z7465,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u71 Z2013 71),Z3568,(R Z5292 u112 112)⟩,⟨⟨Z1074,(R Z7799 u44 44),Z1074,Z1074⟩,(R u121 Z2541 121),Z3881,(R (R (R Z5684 u56 56) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6893,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1469 u30 30),Z2836,(R (R (R Z4662 u56 56) u112 112) u120 120)⟩,⟨⟨(R u65 Z421 65),(R Z7198 u44 44),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u106 Z1758 106),(R u62 Z3181 62),(R (R (R Z5112 u56 56) u84 84) u120 120)⟩,⟨⟨(R u65 Z840 65),Z7499,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u57 Z2095 57),Z3644,(R (R Z5372 u90 90) u102 102)⟩,⟨⟨(R Z1125 u118 118),(R Z7828 u44 44),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R (R Z2607 u118 118) u122 122),(R Z4102 u78 78),(R (R Z5737 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6957,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u91 Z1580 91),(R u57 Z2940 57),(R (R (R (R Z4918 u56 56) u78 78) u84 84) u120 120)⟩,⟨⟨(R u12 Z547 12),(R Z7287 u44 44),(R u12 Z547 12),(R u12 Z547 12)⟩,(R u4 Z1825 4),Z3328,(R (R Z5171 u84 84) u109 109)⟩,⟨⟨Z884,Z7586,Z884,Z884⟩,Z2209,Z3760,Z5515⟩,⟨(R u71 Z1169 71),Z2644,(R Z4262 u90 90),(R (R (R Z5804 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z7064 u44 44),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1637,(R u62 (R u57 Z2970 57) 62),(R (R (R (R Z5009 u56 56) u78 78) u102 102) u120 120)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z7401 u28 28),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R (R Z1921 u102 102) u109 109),Z3452,(R Z5207 u90 90)⟩,⟨⟨(R u4 Z976 4),(R Z7689 u28 28),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2413,Z3858,(R (R Z5584 u56 56) u120 120)⟩,⟨(R u57 Z1242 57),Z2674,(R Z4391 u109 109),(R (R (R Z5835 u56 56) u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5869 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u91 Z1384 91),Z2764,(R (R (R Z4543 u56 56) u102 102) u120 120)⟩,⟨⟨(R u7 Z343 7),Z7158,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u65 Z1704 65),Z3105,(R Z5072 u84 84)⟩,⟨⟨(R u12 Z771 12),Z7472,(R u12 Z771 12),(R u12 Z771 12)⟩,(R u71 Z2021 71),Z3591,(R (R Z5304 u56 56) u120 120)⟩,⟨⟨Z1079,Z7806,Z1079,Z1079⟩,(R u121 Z2548 121),Z3886,(R (R Z5695 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6902,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1487,Z2864,Z4706⟩,⟨⟨(R u65 Z428 65),Z7204,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1779,(R Z3233 u64 64),(R (R (R Z5124 u56 56) u84 84) u120 120)⟩,⟨⟨(R u65 Z849 65),(R Z7512 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u106 Z2164 106),Z3689,(R (R Z5389 u90 90) u107 107)⟩,⟨⟨(R u7 Z1132 7),Z7835,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2612 u118 118) u122 122),(R (R Z4126 u84 84) u90 90),(R (R (R Z5747 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨Z247,Z7019,Z247,Z247⟩,Z1588,(R u57 Z2945 57),(R (R (R Z4934 u56 56) u78 78) u120 120)⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z7293,(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,(R u4 Z1834 4),Z3352,(R (R (R Z5180 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z7613,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R (R (R Z2293 u76 76) u107 107) u112 112),Z3776,(R (R (R Z5539 u56 56) u102 102) u120 120)⟩,⟨(R u71 Z1175 71),Z2649,(R (R Z4279 u90 90) u107 107),(R (R (R Z5811 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7072 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1655 u94 94) u128 128),(R u57 Z3020 57),(R (R (R (R Z5033 u56 56) u78 78) u109 109) u120 120)⟩,⟨⟨(R u7 Z714 7),Z7418,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1928,Z3498,(R (R Z5244 u56 56) u120 120)⟩,⟨⟨(R u4 Z986 4),Z7709,(R u4 Z986 4),(R u4 Z986 4)⟩,(R (R Z2452 u107 107) u112 112),Z3863,(R (R (R Z5622 u56 56) u107 107) u120 120)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2682,Z4414,(R (R (R Z5844 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6059,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1390 91),(R (R Z2770 u118 118) u125 125),(R Z4619 u107 107)⟩,⟨⟨(R u71 Z364 71),Z7171,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1724,(R (R Z3118 u122 122) u128 128),(R (R (R Z5081 u84 84) u90 90) u112 112)⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),Z7480,(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,Z2041,Z3614,(R (R Z5332 u90 90) u109 109)⟩,⟨⟨Z1092,(R Z7813 u44 44),Z1092,Z1092⟩,Z2560,Z3971,(R (R Z5705 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6918,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1497 u94 94) u125 125),(R Z2872 u120 120),(R (R Z4724 u56 56) u120 120)⟩,⟨⟨(R u12 Z443 12),(R Z7244 u44 44),(R u12 Z443 12),(R u12 Z443 12)⟩,Z1797,(R (R Z3259 u125 125) u128 128),(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120)⟩,⟨⟨(R u65 Z856 65),Z7517,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u110 (R u106 Z2175 106) 110),Z3733,(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120)⟩,⟨⟨(R u7 Z1145 7),(R Z7844 u44 44),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2623,(R (R Z4162 u84 84) u112 112),(R Z5752 u102 102)⟩⟩,⟨⟨⟨Z285,Z7042,Z285,Z285⟩,Z1594,(R u121 Z2955 121),(R (R (R (R Z4949 u56 56) u78 78) u90 90) u120 120)⟩,⟨⟨Z625,Z7309,Z625,Z625⟩,Z1861,Z3382,(R (R (R Z5187 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z938 u3 3) u27 27),Z7624,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,(R Z2319 u46 46),Z3801,(R Z5562 u109 109)⟩,⟨Z1210,Z2660,(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z5816 u107 107)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z7079,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1659,(R u57 Z3032 57),(R (R Z5038 u78 78) u112 112)⟩,⟨⟨(R u7 Z725 7),(R Z7440 u44 44),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u7 Z1984 7),Z3521,(R (R (R Z5265 u56 56) u102 102) u120 120)⟩,⟨⟨Z1046,(R Z7743 u28 28),Z1046,Z1046⟩,(R (R Z2479 u44 44) u64 64),Z3873,(R (R (R Z5635 u56 56) u112 112) u120 120)⟩,⟨(R (R Z1310 u28 28) u30 30),Z2700,(R Z4438 u109 109),(R (R (R Z5851 u56 56) u112 112) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15233 ok15233)
