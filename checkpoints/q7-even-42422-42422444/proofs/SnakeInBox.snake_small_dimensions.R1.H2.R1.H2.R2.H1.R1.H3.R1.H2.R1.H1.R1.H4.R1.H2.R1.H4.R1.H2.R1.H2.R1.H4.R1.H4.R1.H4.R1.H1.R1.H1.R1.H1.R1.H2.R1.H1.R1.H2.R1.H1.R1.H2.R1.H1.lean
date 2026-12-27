import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s26849 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136348770959400) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 8412580083304722071596) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793849485) (lf 134701986283568) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007251) (lf 828759099599880230) (lf 2007251) (lf 2007251))) (node (node (lf 1138699) (lf 125358553784420) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 16643981364) (lf 12819243183) (lf 12819243183)) (node (lf 14899888326) (lf 909815094786473992) (lf 14899888326) (lf 14899888326)) (lf 3260675)) (node (node (lf 1812111379) (lf 139648178307096) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 8412724216084984234060) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 6272586616372495335436) (lf 17114587295) (lf 17114587295)) (lf 3522869)) (node (node (lf 6375596055) (lf 837764092583575592) (lf 6375596055) (lf 6375596055)) (node (lf 12027736546106405347334) (lf 666609718516678668) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1908841) (lf 87971265544218) (lf 1908841) (lf 1908841)) (lf 3482023))) (node (node (node (lf 1335431) (lf 102263909990452) (lf 1335431) (lf 1335431)) (node (lf 12550774955) (lf 8486511174787770613804) (lf 12550774955) (lf 12550774955)) (node (lf 7449731147) (lf 134703462678598) (lf 7449731147) (lf 7449731147)) (node (lf 13872496543863466164312) (lf 936849889374634032) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 774698310208405636) (lf 15301640203) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 864788446912544912) (lf 1117009268303659066) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825608357357961290) (lf 747672310840082440) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162383)) (node (node (lf 83572884127876) (lf 981879282806915100) (lf 83572884127876) (lf 83572884127876)) (node (lf 140200686117023) (lf 1035951073825439840) (lf 140200686117023) (lf 140200686117023)) (node (lf 1153045214564942032) (lf 909828289194442764) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195205)) (node (node (lf 1008894837821472912) (lf 136347495333928) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 48933703852103) (lf 1103492969312894996) (lf 48933703852103) (lf 48933703852103)) (node (lf 136355080093924) (lf 891802896910827556) (lf 136355080093924) (lf 136355080093924)) (lf 3473789))) (node (node (node (lf 4630683653) (lf 900822189384204346) (lf 4630683653) (lf 4630683653)) (node (lf 11068532857727317475340) (lf 116561117970484) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 101553310987325458780586000) (lf 630578719186059272) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105565) (lf 1044946176573243466) (lf 2105565) (lf 2105565))) (node (node (lf 1433745) (lf 83566373699608) (lf 1433745) (lf 1433745)) (node (lf 1387172460461588500) (lf 1117009268706312256) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1810525) (lf 936823494653018120) (lf 1810525) (lf 1810525)) (lf 3391773)) (node (node (lf 88520954912905) (lf 116560715268124) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115557105825) (lf 126458467762266) (lf 106115557105825) (lf 106115557105825)) (node (lf 1859747) (lf 6125057704176870785044) (lf 1859747) (lf 1859747)) (lf 3342673)) (node (node (lf 12013887651) (lf 13690830888) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035271) (lf 16442982488) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 127555698163816) (lf 1941613) (lf 1941613)) (lf 10200743947))) (node (node (node (lf 1122313) (lf 1035933476740448320) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486540) (lf 123159530176564) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 747672307484508168) (lf 1728595) (lf 1728595)) (node (lf 140754603065566) (lf 936857580050448454) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 3288473609) (lf 954873082366459928) (lf 3288473609) (lf 3288473609)) (node (lf 11585104751532957909034) (lf 8486511190180933402696) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825498701915) (lf 720657313635139596) (lf 69825498701915) (lf 69825498701915)) (lf 3195179)) (node (node (lf 837756402512576650) (lf 136353669906460) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14161600707) (lf 139654620758136) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 91270202834966) (lf 57731273252903) (lf 57731273252903)) (lf 3490145)) (node (node (lf 1026915284114751620) (lf 1117018059967332392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980291) (lf 134702523793446) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 1044957170078908510) (lf 16040911023) (lf 16040911023)) (lf 9060122664)))) (node (node (node (node (lf 286731) (lf 900814488306286603) (lf 286731) (lf 286731)) (node (lf 57727649128457) (lf 112161729380396) (lf 57727649128457) (lf 57727649128457)) (node (lf 990906280989769868) (lf 134703463465030) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1728691) (lf 891813892429758502) (lf 1728691) (lf 1728691))) (node (node (lf 614411) (lf 136353670029432) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 8486367067296275890234) (lf 16040452267) (lf 16040452267)) (node (lf 14899888326) (lf 6125057697579801018376) (lf 14899888326) (lf 14899888326)) (lf 3383707)) (node (node (lf 14161191059) (lf 105557411561500) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956063) (lf 9150611993433217990732) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517712) (lf 747685508469276684) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506491)) (node (node (lf 14966595743) (lf 981879282806915112) (lf 14966595743) (lf 14966595743)) (node (lf 127007083520195) (lf 1103473177566429196) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500755017) (lf 6493992588950267789338) (lf 66527500755017) (lf 66527500755017)) (lf 3408249))) (node (node (node (lf 1335443) (lf 14227505163) (lf 1335443) (lf 1335443)) (node (lf 6862972516324592599178) (lf 126455380754476) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448523) (lf 1103509465611436106) (lf 14027448523) (lf 14027448523)) (node (lf 140754200461544) (lf 909823887658270768) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 918828891447050372) (lf 1144039659006836836) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105564995944592) (lf 9150566947541339553850) (lf 105564995944592) (lf 105564995944592)) (node (lf 104576584825607806998102042) (lf 7305676339897124077576) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326223)) (node (node (lf 116558232961156) (lf 102258474123292) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200551866543) (lf 1035953272848695396) (lf 140200551866543) (lf 140200551866543)) (node (lf 1153045214564843680) (lf 8191264172823892541452) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3162439)) (node (node (lf 1008911880453030032) (lf 1008908577555300392) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 48933166964745) (lf 1103509461987557396) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355080077512) (lf 1044925284241702948) (lf 136355080077512) (lf 136355080077512)) (lf 3383707))) (node (node (node (lf 11074084997) (lf 116560715268107) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577771) (lf 1144019866924613684) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085573325) (lf 630578720528236552) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007229) (lf 130854232637528) (lf 2007229) (lf 2007229))) (node (node (lf 1695883) (lf 10200875032) (lf 1695883) (lf 1695883)) (node (lf 12819259559) (lf 126456722931776) (lf 12819259559) (lf 12819259559)) (node (lf 6510321741) (lf 7674737322161552801800) (lf 6510321741) (lf 6510321741)) (lf 3178789)) (node (node (lf 87971199090824) (lf 116561654906908) (lf 87971199090824) (lf 87971199090824)) (node (lf 141300197630113) (lf 125359358771296) (lf 141300197630113) (lf 141300197630113)) (node (lf 107598678076773038304280612) (lf 1044936278552674324) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359067)) (node (node (lf 55528894275619) (lf 125358553464872) (lf 55528894275619) (lf 55528894275619)) (node (lf 127557309112518) (lf 1103478676735262756) (lf 127557309112518) (lf 127557309112518)) (node (lf 1941733) (lf 999903581619077182) (lf 1941733) (lf 1941733)) (lf 105557411463179))) (node (node (node (lf 79791760533807327459983364) (lf 1117002668079775816) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 139652204838964) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 74772696449032) (lf 14698586323) (lf 14698586323)) (node (lf 17249067257) (lf 8781587038866296668234) (lf 17249067257) (lf 17249067257))) (node (node (lf 10805715085) (lf 112160387203096) (lf 10805715085) (lf 10805715085)) (node (lf 105015911276699) (lf 9150611991234194735176) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913288357382577569822) (lf 6493920523659648335884) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3440941)) (node (node (lf 8043618172539877081226) (lf 1035947767908483100) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 42336097181763) (lf 134700912934920) (lf 42336097181763) (lf 42336097181763)) (node (lf 128108608643271) (lf 122056528871446) (lf 128108608643271) (lf 128108608643271)) (lf 3424613)) (node (node (lf 88859811084653856798556166) (lf 864785690750517292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8043708269824413548682) (lf 1103496269055787046) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203773452463) (lf 747687704002871332) (lf 140203773452463) (lf 140203773452463)) (lf 105562444922920)))) (node (node (node (node (lf 548899) (lf 981879282806915083) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 1008922876307046444) (lf 1400875) (lf 1400875)) (node (lf 1062970472298815628) (lf 134706147819630) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 958517) (lf 999900283486847014) (lf 958517) (lf 958517))) (node (node (lf 1663115) (lf 14630469643) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 8265060181606887161914) (lf 1450033) (lf 1450033)) (node (lf 66526426767385) (lf 7010501413119470108680) (lf 66526426767385) (lf 66526426767385)) (lf 3260681)) (node (node (lf 1220629) (lf 123151745089564) (lf 1220629) (lf 1220629)) (node (lf 12953575611) (lf 139651667968076) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401323098192) (lf 6493992581253686394892) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3350935)) (node (node (lf 999903581619609754) (lf 1116987273641295912) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 15503777987) (lf 87970863341588) (lf 15503777987) (lf 15503777987)) (node (lf 57731139051561) (lf 1044936278955327514) (lf 57731139051561) (lf 57731139051561)) (lf 3506553))) (node (node (node (lf 1089541) (lf 126453166161972) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 918836583665713204) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 134705744511064) (lf 13893198023) (lf 13893198023)) (node (lf 1040507) (lf 114361557975108) (lf 1040507) (lf 1040507))) (node (node (lf 647185) (lf 1117019160754192486) (lf 647185) (lf 647185)) (node (lf 1532083) (lf 126456320278586) (lf 1532083) (lf 1532083)) (node (lf 122610245066907) (lf 792708307113869320) (lf 122610245066907) (lf 122610245066907)) (lf 3162391)) (node (node (lf 1252013892092182534) (lf 119852807651356) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1581121) (lf 15436775526) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 909808493555531796) (lf 15504023779) (lf 15504023779)) (lf 3293511)) (node (node (lf 2886000675) (lf 116561117970472) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 134701985955862) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040878251) (lf 891803996422455334) (lf 16040878251) (lf 16040878251)) (lf 9060024331))) (node (node (node (lf 1105927) (lf 12482723851) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 116561923375156) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085556881) (lf 6493920521460625080328) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153055660864929980) (lf 936857579513495620) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1433759) (lf 8412490000317058220056) (lf 1433759) (lf 1433759)) (node (lf 12752142502) (lf 112163608428616) (lf 12752142502) (lf 12752142502)) (node (lf 14832853205) (lf 909801897425715208) (lf 14832853205) (lf 14832853205)) (lf 3227943)) (node (node (lf 1269787) (lf 1008918473160097820) (lf 1269787) (lf 1269787)) (node (lf 9445602264933595480224) (lf 136354475212896) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1099008067021611234) (lf 891794095985967124) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3539291)) (node (node (lf 55528894341157) (lf 139652204838952) (lf 55528894341157) (lf 55528894341157)) (node (lf 1044949476249747592) (lf 1103490771363348516) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906676909) (lf 122056528871492) (lf 15906676909) (lf 15906676909)) (lf 14228217884))) (node (node (node (lf 84122371432581) (lf 1008918473160097803) (lf 84122371432581) (lf 84122371432581)) (node (lf 3154468903) (lf 1117012562409111604) (lf 3154468903) (lf 3154468903)) (node (lf 1728707) (lf 7305604282303086018568) (lf 1728707) (lf 1728707)) (node (lf 17249018049) (lf 1044949469739286608) (lf 17249018049) (lf 17249018049))) (node (node (lf 11879456905) (lf 14228324376) (lf 11879456905) (lf 11879456905)) (node (lf 855787295844221082) (lf 139651399532616) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101321423) (lf 7305577262904345001996) (lf 15101321423) (lf 15101321423)) (lf 3211569)) (node (node (lf 1279072873654468620) (lf 1026943867054456860) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 97926681079912863791333380) (lf 134702523547656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 12348751894) (lf 128108608413863) (lf 128108608413863)) (lf 3457383)) (node (node (lf 15503515811) (lf 11543150636) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921869) (lf 134701583466538) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 7010555471708161441828) (lf 974931) (lf 974931)) (lf 14228217896)))) (node (node (node (node (lf 1204357) (lf 1035922481624170540) (lf 1204357) (lf 1204357)) (node (lf 102816082665643) (lf 1144030865128407084) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376005711) (lf 134703462531140) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 909818390100131878) (lf 8523817079) (lf 8523817079))) (node (node (lf 81000833945388945089052676) (lf 1026943869671735392) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11215841098488869093392) (lf 981901279482298426) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691900407449987383320) (lf 828753600028393480) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3195149)) (node (node (lf 10182728842672787832836) (lf 139646432772124) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953575599) (lf 14631469146) (lf 12953575599) (lf 12953575599)) (node (lf 123710025113761) (lf 8560054939110678544396) (lf 123710025113761) (lf 123710025113761)) (lf 3506497)) (node (node (lf 123705863905425) (lf 14227505192) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535120453701) (lf 1103478675661520916) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608659657) (lf 747687708834709540) (lf 128108608659657) (lf 128108608659657)) (lf 3375485))) (node (node (node (lf 4630585349) (lf 136348770959412) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416781) (lf 1035930175722176564) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040714439) (lf 5460866824533992112136) (lf 16040714439) (lf 16040714439)) (node (lf 893021) (lf 108863999901766) (lf 893021) (lf 893021))) (node (node (lf 81605370723245044590002182) (lf 17046683659) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824083) (lf 9150503900445091135552) (lf 12550824083) (lf 12550824083)) (node (lf 999920078253867162) (lf 101164197281800) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293463)) (node (node (lf 13745439023113) (lf 426012) (lf 13745439023113) (lf 13745439023113)) (node (lf 21475369008) (lf 1144050659022061688) (lf 21475369008) (lf 21475369008)) (node (lf 1892579) (lf 87970862891028) (lf 1892579) (lf 1892579)) (lf 3244363)) (node (node (lf 15235063971) (lf 13422362664) (lf 15235063971) (lf 15235063971)) (node (lf 57730333810761) (lf 134701181567012) (lf 57730333810761) (lf 57730333810761)) (node (lf 130857723248810) (lf 891809493980594224) (lf 130857723248810) (lf 130857723248810)) (lf 116558433288203))) (node (node (node (lf 581639) (lf 116561117970443) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 1035940071326974004) (lf 130303739076749) (lf 130303739076749)) (node (lf 941365585509941392) (lf 7674512142180183867400) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 14093884496544902529086) (lf 114355115524164) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1187857) (lf 10200973336) (lf 1187857) (lf 1187857)) (node (lf 136902151184537) (lf 8265123239698251857992) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832804045) (lf 8560226073697495678984) (lf 14832804045) (lf 14832804045)) (lf 3408169)) (node (node (lf 85231410240267290920763402) (lf 119860995244060) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 136354743648356) (lf 4765294659) (lf 4765294659)) (node (lf 1099008067021611172) (lf 936830092259754004) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3318163)) (node (node (lf 94569074278532) (lf 15033172008) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175202411205714526218) (lf 1103509463061299236) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1648386740299874350) (lf 1044949473497514064) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 229387))) (node (node (node (lf 7379382255801213173892) (lf 119860995244043) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449468967) (lf 15301640244) (lf 7449468967) (lf 7449468967)) (node (lf 134154714497172) (lf 792721504474628104) (lf 134154714497172) (lf 134154714497172)) (lf 3187075)) (node (node (lf 14027202705) (lf 123155503644696) (lf 14027202705) (lf 14027202705)) (node (lf 12953559227) (lf 1144030867275890764) (lf 12953559227) (lf 12953559227)) (node (lf 140202833862815) (lf 8191020978444014092300) (lf 140202833862815) (lf 140202833862815)) (lf 3391797)) (node (node (lf 2080595991) (lf 1144039658134208540) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 1103496267042521096) (lf 1630279) (lf 1630279)) (node (lf 1071984270166999206) (lf 999913472794427414) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3260783)) (node (node (lf 22542605918217) (lf 8043618180232095678508) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162573) (lf 1103486374122078256) (lf 59928820162573) (lf 59928820162573)) (node (lf 811059) (lf 8560081973902582349860) (lf 811059) (lf 811059)) (lf 126452897726504))))) (node (node (node (node (node (lf 286725) (lf 139646432772107) (lf 286725) (lf 286725)) (node (lf 26940786647049) (lf 109962706092076) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886871693) (lf 1103509463866605616) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007219) (lf 792724799788285990) (lf 2007219) (lf 2007219))) (node (node (lf 106507) (lf 1736711) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 17046683700) (lf 16040468655) (lf 16040468655)) (node (lf 1818834) (lf 936836692550746120) (lf 1818834) (lf 1818834)) (lf 3318163)) (node (node (lf 1812127763) (lf 94560953106460) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244527) (lf 123158993305676) (lf 35738356244527) (lf 35738356244527)) (node (lf 9371954918371161129118) (lf 693631312992616460) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3359035)) (node (node (lf 6375858207) (lf 864785690750451752) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106338197510) (lf 1103463281961631756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500755045) (lf 891800697484918810) (lf 66527500755045) (lf 66527500755045)) (lf 3359091))) (node (node (node (lf 1204363) (lf 105557411659787) (lf 1204363) (lf 1204363)) (node (lf 11745452195) (lf 125355869110316) (lf 11745452195) (lf 11745452195)) (node (lf 6375989319) (lf 1103503967784779846) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583272) (lf 101166881636400) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 918813498284261508) (lf 15301959780) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105564995961004) (lf 1144030866067931194) (lf 105564995961004) (lf 105564995961004)) (node (lf 104576584825608357357961242) (lf 8191102041038283653128) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244303)) (node (node (lf 954846693886673028) (lf 1008900880973791260) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819325103) (lf 15034122336) (lf 12819325103) (lf 12819325103)) (node (lf 1013431976714698912) (lf 936849886958714892) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3227973)) (node (node (lf 1008911880453079192) (lf 139646432870440) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57729796874311) (lf 1103496267847827476) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108541542600) (lf 909817295420342308) (lf 128108541542600) (lf 128108541542600)) (lf 3506557))) (node (node (node (lf 4630814725) (lf 918836583665713159) (lf 4630814725) (lf 4630814725)) (node (lf 11068532859376786243596) (lf 1026926274868150324) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396576851988690042896) (lf 7305541231908302716936) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2105533) (lf 114361558040656) (lf 2105533) (lf 2105533))) (node (node (lf 1695889) (lf 837753097467265048) (lf 1695889) (lf 1695889)) (node (lf 12819308723) (lf 1144030866470584384) (lf 12819308723) (lf 12819308723)) (node (lf 6510321755) (lf 74772696825864) (lf 6510321755) (lf 6510321755)) (lf 3440925)) (node (node (lf 101715631349909) (lf 981886979388424220) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288670369) (lf 136354072559706) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876069) (lf 6493992585651732906004) (lf 1876069) (lf 1876069)) (lf 3178841)) (node (node (lf 15235113123) (lf 1117004865827602472) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614601) (lf 134705744969832) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693645) (lf 891817190561988670) (lf 7315693645) (lf 7315693645)) (lf 94560953008139))) (node (node (node (lf 40134926016521) (lf 12885426187) (lf 40134926016521) (lf 40134926016521)) (node (lf 8707709974640019669132) (lf 125358553464884) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107586627) (lf 792708304429301768) (lf 6107586627) (lf 6107586627)) (node (lf 140754603065534) (lf 8560226107782356140102) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 5435957257) (lf 109961363914776) (lf 5435957257) (lf 5435957257)) (node (lf 11585104751532957909018) (lf 123158724870216) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701855) (lf 6051198665889813790732) (lf 69825498701855) (lf 69825498701855)) (lf 3244331)) (node (node (lf 981871590588432522) (lf 139652204838940) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235342531) (lf 1103458883646619656) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 108862389141526) (lf 61029808136231) (lf 61029808136231)) (lf 3514795)) (node (node (lf 125355869642884) (lf 15435874344) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698520779) (lf 101166210834470) (lf 14698520779) (lf 14698520779)) (node (lf 17114718415) (lf 1071984265401319528) (lf 17114718415) (lf 17114718415)) (lf 9328558120)))) (node (node (node (node (lf 548875) (lf 900814492802809900) (lf 548875) (lf 548875)) (node (lf 10920940892388331929636) (lf 9150503889449974857772) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1062963875027697804) (lf 134704134553680) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 134155586912434) (lf 909828290939273254) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1155211) (lf 139652204838919) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 9150449853951027707962) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769417) (lf 6272631650169745866760) (lf 66526963769417) (lf 66526963769417)) (lf 3178761)) (node (node (lf 12013756563) (lf 112155286634524) (lf 12013756563) (lf 12013756563)) (node (lf 11732417495893935505438) (lf 9371972922318135263308) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1585320401457348696) (lf 87970326020108) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522875)) (node (node (lf 12819095707) (lf 1008900880973791272) (lf 12819095707) (lf 12819095707)) (node (lf 13893181639) (lf 1103475376589717516) (lf 13893181639) (lf 13893181639)) (node (lf 66527500754985) (lf 828753601236353050) (lf 66527500754985) (lf 66527500754985)) (lf 3424633))) (node (node (node (lf 1597587) (lf 14228217908) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 9371981911925203976236) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 134704133767248) (lf 14027448519) (lf 14027448519)) (node (lf 140754200461496) (lf 1044931877553242160) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 139275) (lf 15436144742) (lf 139275) (lf 139275)) (node (lf 1466419) (lf 123157785346106) (lf 1466419) (lf 1466419)) (node (lf 122610379350171) (lf 828759097586614280) (lf 122610379350171) (lf 122610379350171)) (lf 3178773)) (node (node (lf 116558434312324) (lf 105557411659804) (lf 116558434312324) (lf 116558434312324)) (node (lf 17114325167) (lf 15302557796) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214430625952) (lf 8191291194421656813580) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3211591)) (node (node (lf 1335331) (lf 12482723880) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 1103512760522489876) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960171) (lf 792724804620124198) (lf 16040960171) (lf 16040960171)) (lf 3408255))) (node (node (node (lf 10000375941) (lf 981886979388424203) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 918844280247222324) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573321) (lf 720657313366704136) (lf 123709085573321) (lf 123709085573321)) (node (lf 1941725) (lf 1044957171689521246) (lf 1941725) (lf 1941725))) (node (node (lf 1302663) (lf 774702702281457688) (lf 1302663) (lf 1302663)) (node (lf 12752191666) (lf 136352327729216) (lf 12752191666) (lf 12752191666)) (node (lf 6510321693) (lf 891787498916200456) (lf 6510321693) (lf 6510321693)) (lf 3227941)) (node (node (lf 101165808427156) (lf 13422362652) (lf 101165808427156) (lf 101165808427156)) (node (lf 7121298999747529801888) (lf 9150612004428334268512) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128108474425509) (lf 891794094777991188) (lf 128108474425509) (lf 128108474425509)) (lf 3391835)) (node (node (lf 29140078370853) (lf 126458065109032) (lf 29140078370853) (lf 29140078370853)) (node (lf 114362699792520) (lf 792723702625468452) (lf 114362699792520) (lf 114362699792520)) (node (lf 1941709) (lf 1044939577892864062) (lf 1941709) (lf 1941709)) (lf 112155286536203))) (node (node (node (lf 79791760605864921497911300) (lf 116561923375115) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719399) (lf 1008926169741606964) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 720660611901636616) (lf 14295916739) (lf 14295916739)) (node (lf 17249067233) (lf 999910174259609674) (lf 17249067233) (lf 17249067233))) (node (node (lf 11879456909) (lf 1008922874964869144) (lf 11879456909) (lf 11879456909)) (node (lf 105015911211163) (lf 126457259802696) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321435) (lf 828743704692031500) (lf 15101321435) (lf 15101321435)) (lf 3457325)) (node (node (lf 15944730714125) (lf 14630469660) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530236715075) (lf 1103472077786349576) (lf 55530236715075) (lf 55530236715075)) (node (lf 128108608643239) (lf 127554087092246) (lf 128108608643239) (lf 128108608643239)) (lf 3457381)) (node (node (lf 10847144907794660253702) (lf 918828887084269612) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1679437) (lf 134701315194918) (lf 1679437) (lf 1679437)) (node (lf 1144045712428351662) (lf 6494019616045590200356) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 109960491499560)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900880973791243) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 1026937274816561196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 1103490773108179006) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 1044936279760633894) (lf 2040053) (lf 2040053))) (node (node (lf 1155085) (lf 14630871130) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 8412634134196832010298) (lf 35737416605737) (lf 35737416605737)) (node (lf 1549291054346862616) (lf 7305649318299359805448) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3293449)) (node (node (lf 29139004465171) (lf 125351036780572) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115691405487) (lf 1008926177526284378) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025212113) (lf 828752500785184780) (lf 123710025212113) (lf 123710025212113)) (lf 3375425)) (node (node (lf 106113677910169) (lf 1144008871808172072) (lf 106113677910169) (lf 106113677910169)) (node (lf 15503843527) (lf 1103472078591655956) (lf 15503843527) (lf 15503843527)) (node (lf 66527500509225) (lf 8191264180520473935898) (lf 66527500509225) (lf 66527500509225)) (lf 3539321))) (node (node (node (lf 872488965) (lf 425991) (lf 872488965) (lf 872488965)) (node (lf 59926403964965) (lf 116560715268148) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966972619) (lf 134706147213400) (lf 14966972619) (lf 14966972619)) (node (lf 1007707) (lf 12348751940) (lf 1007707) (lf 1007707))) (node (node (lf 253963) (lf 1144040758518464614) (lf 253963) (lf 253963)) (node (lf 1466531) (lf 136351925076026) (lf 1466531) (lf 1466531)) (node (lf 122610245001371) (lf 101164197117960) (lf 122610245001371) (lf 122610245001371)) (lf 3211543)) (node (node (lf 1252017190694215686) (lf 123151745187868) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 175926223028272) (lf 1144040763417411686) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876195) (lf 936830091722407956) (lf 1876195) (lf 1876195)) (lf 3342663)) (node (node (lf 11208532131) (lf 1026926274868150312) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745221) (lf 16442392598) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040681643) (lf 909818394931970086) (lf 16040681643) (lf 16040681643)) (lf 83571943735320))) (node (node (node (lf 73735) (lf 1116994971498381370) (lf 73735) (lf 73735)) (node (lf 103915728511117) (lf 981896874993221684) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085524113) (lf 666607516205088776) (lf 123709085524113) (lf 123709085524113)) (node (lf 2089087) (lf 108857557303364) (lf 2089087) (lf 2089087))) (node (node (lf 1695903) (lf 837753097467363352) (lf 1695903) (lf 1695903)) (node (lf 12953526425) (lf 1008922878186094664) (lf 12953526425) (lf 12953526425)) (node (lf 14832853197) (lf 8191264170624869285896) (lf 14832853197) (lf 14832853197)) (lf 3260711)) (node (node (lf 50029725442067) (lf 1026932871938015260) (lf 50029725442067) (lf 50029725442067)) (node (lf 9445602264933327044768) (lf 139653010145376) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9003074085041039229092) (lf 7674755343157132083220) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244383)) (node (node (lf 88255274378863047984037892) (lf 1026940568519524392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127557309112456) (lf 1103496268921569316) (lf 127557309112456) (lf 127557309112456)) (node (lf 15906480301) (lf 936857584882286662) (lf 15906480301) (lf 15906480301)) (lf 119852807454731))) (node (node (node (lf 110511187370117) (lf 13690830859) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228243499) (lf 1144034160575987764) (lf 4228243499) (lf 4228243499)) (node (lf 1728659) (lf 7453178234893030866952) (lf 1728659) (lf 1728659)) (node (lf 17248821441) (lf 1044957166320730200) (lf 17248821441) (lf 17248821441))) (node (node (lf 14026940553) (lf 1117009266021957656) (lf 14026940553) (lf 14026940553)) (node (lf 855787295844155546) (lf 1008922878454530124) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 17114603743) (lf 7453151215494289850380) (lf 17114603743) (lf 17114603743)) (lf 3244337)) (node (node (lf 10478164980977407000588) (lf 15033171996) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953940559313576148996) (lf 1103486371437723656) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 127008828350631) (lf 127555697704982) (lf 127008828350631) (lf 127008828350631)) (lf 3309929)) (node (node (lf 15503581351) (lf 1116987273641361452) (lf 15503581351) (lf 15503581351)) (node (lf 42336231399437) (lf 1103490771766001706) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 7305703376888051138596) (lf 974899) (lf 974899)) (lf 119852807553035)))) (node (node (node (node (lf 1335429) (lf 11543085067) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 8412697176895033917484) (lf 11745468587) (lf 11745468587)) (node (lf 7449747535) (lf 16442392644) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 1044926379995103270) (lf 8121147495) (lf 8121147495))) (node (node (lf 81000834017446539126980612) (lf 15033171979) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215908654132681310224) (lf 1008922877246570554) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1794139) (lf 7010510420318724866056) (lf 1794139) (lf 1794139)) (lf 3244301)) (node (node (lf 10182836929063844724740) (lf 94561490010140) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953575583) (lf 1117012568583372890) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490593) (lf 828759097855049740) (lf 141302345490593) (lf 141302345490593)) (lf 3522881)) (node (node (lf 123708011454617) (lf 119852807651368) (lf 123708011454617) (lf 123708011454617)) (node (lf 48933166964805) (lf 134702523645972) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835915977) (lf 792723705108496420) (lf 136904835915977) (lf 136904835915977)) (lf 3391869))) (node (node (node (lf 1409392645) (lf 139646432870411) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 1116994970222805044) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845519) (lf 720652915320127496) (lf 16040845519) (lf 16040845519)) (node (lf 1711434936395595868) (lf 1044943977549987910) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1187979) (lf 116558433320984) (lf 1187979) (lf 1187979)) (node (lf 1387172460461703204) (lf 1008922877649223744) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 999920078253801626) (lf 1044936277747367944) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326231)) (node (node (lf 48929945346069) (lf 136347495333916) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691389105) (lf 123159932829786) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007363) (lf 891800697082265620) (lf 15504007363) (lf 15504007363)) (lf 3178833)) (node (node (lf 11476983971) (lf 116561923375144) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 96767761621040) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857723052202) (lf 96767761383472) (lf 130857723052202) (lf 130857723052202)) (lf 116558434230296))) (node (node (node (lf 1122439) (lf 981890277923356683) (lf 1122439) (lf 1122439)) (node (lf 6936768500368374268044) (lf 13690830900) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229322190992) (lf 666607517547266056) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 14093884496544902398014) (lf 999913472794427460) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1140957193) (lf 954865385784950808) (lf 1140957193) (lf 1140957193)) (node (lf 136352328261784) (lf 8412697192288196706376) (lf 136352328261784) (lf 136352328261784)) (node (lf 1008927827197329612) (lf 1044909887320686600) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3424553)) (node (node (lf 85232590831888008332066826) (lf 123159530176540) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033730115) (lf 139653278580836) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 8191291198819703324692) (lf 1892455) (lf 1892455)) (lf 3342687)) (node (node (lf 125355869642914) (lf 1117015860944044072) (lf 125355869642914) (lf 125355869642914)) (node (lf 12175256455500821782538) (lf 1103512761596231716) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 13503584176538181550126) (lf 1071971071261786192) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 136348770959388))) (node (node (node (lf 900799099506311300) (lf 119860995645530) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449600047) (lf 1117018059967332404) (lf 7449600047) (lf 7449600047)) (node (lf 1098999269653364884) (lf 101165808287752) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3195139)) (node (node (lf 7674638256168252833928) (lf 125354526933016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107373) (lf 8265123241897275113548) (lf 12685107373) (lf 12685107373)) (node (lf 17114587355) (lf 8559955859918876213260) (lf 17114587355) (lf 17114587355)) (lf 3424565)) (node (node (lf 4228112411) (lf 15435874332) (lf 4228112411) (lf 4228112411)) (node (lf 12027628456416746422278) (lf 134699301928968) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1044962122311188646) (lf 127550328864790) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3285391)) (node (node (lf 57727112241189) (lf 8412553061706957799468) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 134701986119728) (lf 59928551661581) (lf 59928551661581)) (node (lf 679987) (lf 1044936279626416164) (lf 679987) (lf 679987)) (lf 126453166161960))))) (node (node (node (node (node (lf 548869) (lf 139647305891880) (lf 548869) (lf 548869)) (node (lf 57727649128485) (lf 954875282731925548) (lf 57727649128485) (lf 57727649128485)) (node (lf 121510062301325) (lf 1103512762401538096) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859795) (lf 855785095410728998) (lf 1859795) (lf 1859795))) (node (node (lf 221195) (lf 1736839) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 7527136375461634375738) (lf 11745452199) (lf 11745452199)) (node (lf 1720518) (lf 87970057748488) (lf 1720518) (lf 1720518)) (lf 3350935)) (node (node (lf 10403094675) (lf 3489988636) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244511) (lf 9150593979034708475980) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843297) (lf 7453178237092054122508) (lf 1843297) (lf 1843297)) (lf 3391803)) (node (node (lf 10805829787) (lf 918828887084204072) (lf 10805829787) (lf 10805829787)) (node (lf 113812943986883) (lf 666609718919331852) (lf 113812943986883) (lf 113812943986883)) (node (lf 57731273498697) (lf 909815095994433562) (lf 57731273498697) (lf 57731273498697)) (lf 3252619))) (node (node (node (lf 1335435) (lf 105562444922932) (lf 1335435) (lf 1335435)) (node (lf 12550791339) (lf 9150611975841031946284) (lf 12550791339) (lf 12550791339)) (node (lf 7449731143) (lf 1103509465343000646) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583256) (lf 1044936280431722544) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7527046280383705464964) (lf 1117018061242564708) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318457409680) (lf 8412697184591615311930) (lf 97318457409680) (lf 97318457409680)) (node (lf 104576584825608357357895706) (lf 8781397851398063046664) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260687)) (node (node (lf 116558434312338) (lf 1026915279751708700) (lf 116558434312338) (lf 116558434312338)) (node (lf 12819325087) (lf 1117015867118256224) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214564941984) (lf 1044936278015803404) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3260741)) (node (node (lf 1008911880453079184) (lf 864793387331960872) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535120453641) (lf 134700107235348) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020816129425608) (lf 936838893184614436) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539325))) (node (node (node (lf 9463472261) (lf 918836583665713163) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 1035933474257109044) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502259728) (lf 7453115184498247565320) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007277) (lf 1044949475108126800) (lf 2007277) (lf 2007277))) (node (node (lf 1302667) (lf 116558433419288) (lf 1302667) (lf 1302667)) (node (lf 12416606375) (lf 119859653066816) (lf 12416606375) (lf 12416606375)) (node (lf 6241869901) (lf 999873890375729160) (lf 6241869901) (lf 6241869901)) (lf 3490077)) (node (node (lf 101715094446217) (lf 12482723868) (lf 101715094446217) (lf 101715094446217)) (node (lf 141300197695665) (lf 139652607492186) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731139018789) (lf 6494001592850987663380) (lf 57731139018789) (lf 57731139018789)) (lf 3277145)) (node (node (lf 8338730055520019054755) (lf 119860995244072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128106595147913) (lf 1103473179177041956) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693613) (lf 936853186835775550) (lf 7315693613) (lf 7315693613)) (lf 3489890315))) (node (node (node (lf 40134926082057) (lf 116561655423048) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707709976289488437388) (lf 1736756) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107586579) (lf 74771354271752) (lf 6107586579) (lf 6107586579)) (node (lf 140754602934462) (lf 1044943972181147718) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 5436219409) (lf 8265060162915189489688) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751532957843482) (lf 8486529204579442917448) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12913153249393756454942) (lf 6124985642184786214924) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309867)) (node (node (lf 981886983952621706) (lf 1008926169741606940) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 14161633475) (lf 1103463281693196296) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 114359947362326) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539297)) (node (node (lf 1368103) (lf 16643981352) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 134701315031078) (lf 14698537163) (lf 14698537163)) (node (lf 17114718383) (lf 6494001601647080685604) (lf 17114718383) (lf 17114718383)) (lf 102263909990440)))) (node (node (node (node (lf 286739) (lf 918828887084204043) (lf 286739) (lf 286739)) (node (lf 10920940888539839889416) (lf 9371864818334892130348) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 8707854109071898132620) (lf 16443179096) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 991349) (lf 936849888703545382) (lf 991349) (lf 991349))) (node (node (lf 1269899) (lf 139652204838923) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 109963645616186) (lf 16040452263) (lf 16040452263)) (node (lf 53332287234073) (lf 6493992579054663139336) (lf 53332287234073) (lf 53332287234073)) (lf 3211529)) (node (node (lf 14161240211) (lf 14227406876) (lf 14161240211) (lf 14161240211)) (node (lf 11732696719620923834398) (lf 126457528238156) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1585320401457348688) (lf 891800696545394700) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3211583)) (node (node (lf 14966579355) (lf 1026915279751708712) (lf 14966579355) (lf 14966579355)) (node (lf 127007486189767) (lf 1103478675124649996) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500738633) (lf 7453250302382673575962) (lf 66527500738633) (lf 66527500738633)) (lf 3449251))) (node (node (node (lf 1597603) (lf 119852807651339) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 136350985551916) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 1103509466014089296) (lf 14966989007) (lf 14966989007)) (node (lf 136905574121656) (lf 108863999754308) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 139271) (lf 15435874315) (lf 139271) (lf 139271)) (node (lf 3959857203) (lf 125356808634426) (lf 3959857203) (lf 3959857203)) (node (lf 121510733439131) (lf 7010555456314998652936) (lf 121510733439131) (lf 121510733439131)) (lf 3195157)) (node (node (lf 10256524826167014998022) (lf 112155286732828) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 17114325151) (lf 1117018066141511780) (lf 17114325151) (lf 17114325151)) (node (lf 1859683) (lf 1044912086343942156) (lf 1859683) (lf 1859683)) (lf 3227975)) (node (node (lf 2617548835) (lf 1116994970222805032) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 16442982422) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906463915) (lf 101166211137574) (lf 15906463915) (lf 15906463915)) (lf 3441023))) (node (node (node (lf 11074117765) (lf 1026922978950807610) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059277) (lf 116561654906932) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085556937) (lf 6051198663690790535176) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941693) (lf 1071984267011932264) (lf 1941693) (lf 1941693))) (node (node (lf 1433735) (lf 7527046284777389129752) (lf 1433735) (lf 1433735)) (node (lf 12349489318) (lf 954875284610973768) (lf 12349489318) (lf 12349489318)) (node (lf 6241755165) (lf 8560181037701221892104) (lf 6241755165) (lf 6241755165)) (lf 3162407)) (node (node (lf 101165338624136) (lf 116561923375132) (lf 101165338624136) (lf 101165338624136)) (node (lf 9445602264933595545776) (lf 9371972933313251541088) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307497681061) (lf 81369766592532) (lf 130307497681061) (lf 130307497681061)) (lf 3440987)) (node (node (lf 55528357437477) (lf 1736744) (lf 55528357437477) (lf 55528357437477)) (node (lf 1044949476249747592) (lf 1103486373316771876) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1941677) (lf 108862389141572) (lf 1941677) (lf 1941677)) (lf 14228185116))) (node (node (node (lf 79791760605869319544422404) (lf 116561923891276) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228259887) (lf 1035947767908483124) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 6051225685288554807304) (lf 14295916691) (lf 14295916691)) (node (lf 17249067201) (lf 1044946171204403274) (lf 17249067201) (lf 17249067201))) (node (node (lf 14026940557) (lf 1026937273474383896) (lf 14026940557) (lf 14026940557)) (node (lf 102816351084699) (lf 9371981927318366765128) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195727) (lf 7010429357724455305228) (lf 123710025195727) (lf 123710025195727)) (lf 3506477)) (node (node (lf 1279038238836817932) (lf 1117012562409111580) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55530505183301) (lf 1103473177297993736) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777095) (lf 792723697592205334) (lf 131407277777095) (lf 131407277777095)) (lf 3539301)) (node (node (lf 10847144907794593103878) (lf 116559775694892) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921925) (lf 1103509463195516966) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007735) (lf 8560054952304818077732) (lf 1007735) (lf 1007735)) (lf 14228185128)))) (node (node (node (node (lf 1106053) (lf 1008900883859898412) (lf 1106053) (lf 1106053)) (node (lf 10994466657705893576714) (lf 14228488236) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465227) (lf 134702925807678) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 1071957877524906022) (lf 2007269) (lf 2007269))) (node (node (lf 42334217805837) (lf 1144034160575987723) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416572945) (lf 112162668904506) (lf 35737416572945) (lf 35737416572945)) (node (lf 1549304248956297240) (lf 738665111585325064) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3326217)) (node (node (lf 29139004497941) (lf 327708) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115691405471) (lf 1026940576035799130) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025212065) (lf 8560027917512914272268) (lf 123710025212065) (lf 123710025212065)) (lf 3408193)) (node (node (lf 123705863954585) (lf 102258474123304) (lf 123705863954585) (lf 123705863954585)) (node (lf 8486430125394151096454) (lf 1103473178103300116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282128667113555558440) (lf 8191291202118238208026) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 425995) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 981886979388424244) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 1103509466953613406) (lf 16040714443) (lf 16040714443)) (node (lf 1007675) (lf 127555697705028) (lf 1007675) (lf 1007675))) (node (node (lf 647199) (lf 16643981323) (lf 647199) (lf 647199)) (node (lf 1466515) (lf 139650460008506) (lf 1466515) (lf 1466515)) (node (lf 120410684874907) (lf 891813890416492552) (lf 120410684874907) (lf 120410684874907)) (lf 3227927)) (node (node (lf 1252017190627065862) (lf 125351036878876) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 21475369022) (lf 16644735096) (lf 21475369022) (lf 21475369022)) (node (lf 15369789635) (lf 747685509006147604) (lf 15369789635) (lf 15369789635)) (lf 3162443)) (node (node (lf 11476967587) (lf 12885426216) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 134705744510998) (lf 48933166948361) (lf 48933166948361)) (node (lf 15235375275) (lf 91270203244582) (lf 15235375275) (lf 15235375275)) (lf 774702708119928856))) (node (node (node (lf 188423) (lf 1144016569262653498) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 1008918473160097844) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322191048) (lf 7305577260705321746440) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 69826438225983) (lf 1044943972181000260) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695919) (lf 864774695634239512) (lf 1695919) (lf 1695919)) (node (lf 16711688377) (lf 14228717640) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 936823495189987336) (lf 15101305045) (lf 15101305045)) (lf 3309863)) (node (node (lf 50031738724379) (lf 13690830876) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445602263833815416992) (lf 126459138850916) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1099005867797004452) (lf 909808494495481876) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3277151)) (node (node (lf 125905692565667) (lf 14630469672) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 134701180977188) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 108862389289030) (lf 1957999) (lf 1957999)) (lf 123151744991243))) (node (node (node (lf 110511187435657) (lf 1117004867103031372) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449468971) (lf 1026943867054456884) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 738678308946083848) (lf 14698569923) (lf 14698569923)) (node (lf 1157564758855778496) (lf 1071984262045827160) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 11879587985) (lf 1144030863786229784) (lf 11879587985) (lf 11879587985)) (node (lf 846779546229620890) (lf 1026937276964044876) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101321375) (lf 7674512144379207122956) (lf 15101321375) (lf 15101321375)) (lf 3309873)) (node (node (lf 1279072873654419468) (lf 1117015860944044060) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 11953940561512599404548) (lf 134699301765128) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407143297191) (lf 5906137110) (lf 131407143297191) (lf 131407143297191)) (lf 3342697)) (node (node (lf 1035923583015338118) (lf 1144008871808237612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551710733) (lf 1103509463463952426) (lf 59928551710733) (lf 59928551710733)) (node (lf 1007715) (lf 7453277329477995986980) (lf 1007715) (lf 1007715)) (lf 123154362794024)))) (node (node (node (node (lf 1597573) (lf 1116987274916986924) (lf 1597573) (lf 1597573)) (node (lf 102815948431523) (lf 119858310889516) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 134705744511044) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 8560081977201117233194) (lf 8523800679) (lf 8523800679))) (node (node (lf 112711552868493) (lf 1035953267949748324) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783085) (lf 1026937275756085306) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909905947) (lf 747672309497905160) (lf 52232909905947) (lf 52232909905947)) (lf 3293453)) (node (node (lf 117108257235091) (lf 918828887084204060) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114341567) (lf 1144034166347645018) (lf 17114341567) (lf 17114341567)) (node (lf 123709890896033) (lf 8560081960708442816524) (lf 123709890896033) (lf 123709890896033)) (lf 3547567)) (node (node (lf 123708011454609) (lf 123151745187880) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729259987013) (lf 1103486372243030036) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899593) (lf 855774099891798052) (lf 136904835899593) (lf 136904835899593)) (lf 3416479))) (node (node (node (lf 2483134469) (lf 139647305891892) (lf 2483134469) (lf 2483134469)) (node (lf 11068262641749675245580) (lf 1144016568389681204) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1712209) (lf 6124949611188743929864) (lf 1712209) (lf 1712209)) (node (lf 2105589) (lf 1071965575314260038) (lf 2105589) (lf 2105589))) (node (node (lf 1187975) (lf 1026904284635299864) (lf 1187975) (lf 1187975)) (node (lf 1387172460461703188) (lf 1026937276158738496) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 990912328639266970) (lf 891787497708224520) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244315)) (node (node (lf 48929945346057) (lf 139646432870428) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691323553) (lf 9150593986731289870426) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 87970863054868) (lf 15504007331) (lf 15504007331)) (lf 3211601)) (node (node (lf 12013854883) (lf 1008918473160097832) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 134701986873392) (lf 57729796874249) (lf 57729796874249)) (node (lf 129757540335786) (lf 12349341764) (lf 129757540335786) (lf 129757540335786)) (lf 981868287690473483))) (node (node (node (lf 1368199) (lf 1008911876090232843) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486564) (lf 1117004865827602484) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322158224) (lf 87970057207816) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141304358756543) (lf 1044949469739221060) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 3288473613) (lf 102264782405656) (lf 3288473613) (lf 3288473613)) (node (lf 1531963) (lf 119860189937736) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 666609712141336588) (lf 1826911) (lf 1826911)) (lf 3457321)) (node (node (lf 120409073901723) (lf 125358553464860) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033746499) (lf 136354877866086) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 1044916484390453268) (lf 61029942616135) (lf 61029942616135)) (lf 3408225)) (node (node (lf 1026915284114751620) (lf 1035953265466703912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893214411) (lf 1103478676869480486) (lf 13893214411) (lf 13893214411)) (node (lf 17114718439) (lf 122056528871512) (lf 17114718439) (lf 17114718439)) (lf 139646432673803))) (node (node (node (lf 900803497552822404) (lf 123159530496096) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879702699) (lf 1144039658134208564) (lf 11879702699) (lf 11879702699)) (node (lf 134155184283796) (lf 87970057584648) (lf 134155184283796) (lf 134155184283796)) (lf 3227907)) (node (node (lf 1204243) (lf 9371981900930087698456) (lf 1204243) (lf 1204243)) (node (lf 12953559213) (lf 8412697194487219961932) (lf 12953559213) (lf 12953559213)) (node (lf 14967070879) (lf 8781316788803793485836) (lf 14967070879) (lf 14967070879)) (lf 3473717)) (node (node (lf 6375596059) (lf 16643981340) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 1103509461182251016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071984270166769830) (lf 738678310154043418) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3309935)) (node (node (lf 26940786663433) (lf 102266124582956) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323595) (lf 1103490772168654896) (lf 130306155323595) (lf 130306155323595)) (node (lf 111830139851395718072385586) (lf 1044925280483475492) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1105960))))) (node (node (node (node (node (lf 155659) (lf 94561490010123) (lf 155659) (lf 155659)) (node (lf 57727112224777) (lf 8043699245025388494892) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472298815690) (lf 16443179076) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1859763) (lf 101166210383910) (lf 1859763) (lf 1859763))) (node (node (lf 352267) (lf 1736715) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 954868686601584698) (lf 12819226795) (lf 12819226795)) (node (lf 1818822) (lf 1044923083607834632) (lf 1818822) (lf 1818822)) (lf 3449251)) (node (node (lf 12013707411) (lf 102258474024988) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956091) (lf 125358016593996) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690018385) (lf 738678309214519308) (lf 53332690018385) (lf 53332690018385)) (lf 3440955)) (node (node (lf 12819112095) (lf 116559775629352) (lf 12819112095) (lf 12819112095)) (node (lf 13490512067) (lf 1103472078054785036) (lf 13490512067) (lf 13490512067)) (node (lf 57731273498665) (lf 87971265708058) (lf 57731273498665) (lf 57731273498665)) (lf 3375481))) (node (node (node (lf 1597579) (lf 14228185140) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 9371972904725949218860) (lf 12550758563) (lf 12550758563)) (node (lf 7449862223) (lf 1103512763877933126) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988130267224) (lf 999895880608284720) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 918828891648401546) (lf 1144039658134208523) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105564995960976) (lf 119859250413626) (lf 105564995960976) (lf 105564995960976)) (node (lf 104576584816600607743361050) (lf 7010528434717234380808) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293455)) (node (node (lf 954846693886673028) (lf 1116987273641295900) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17114325179) (lf 1144037464882528352) (lf 17114325179) (lf 17114325179)) (node (lf 9445746397716005126304) (lf 909804096448970764) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3342661)) (node (node (lf 8265006124671624741008) (lf 116560715268136) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 57730333745223) (lf 1103503964429336596) (lf 57730333745223) (lf 57730333745223)) (node (lf 136355080093896) (lf 90170691616804) (lf 136355080093896) (lf 136355080093896)) (lf 3359103))) (node (node (node (lf 10000343173) (lf 116560715898938) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 12885426228) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858317001) (lf 7674476113383164837896) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007261) (lf 127555697705048) (lf 2007261) (lf 2007261))) (node (node (lf 1433739) (lf 1026904284635398168) (lf 1433739) (lf 1433739)) (node (lf 12819308711) (lf 125357211287616) (lf 12819308711) (lf 12819308711)) (node (lf 6241869853) (lf 1044909887320522760) (lf 6241869853) (lf 6241869853)) (lf 3522845)) (node (node (lf 101715631349897) (lf 116561117970460) (lf 101715631349897) (lf 101715631349897)) (node (lf 141300197695649) (lf 8486529217773582450784) (lf 141300197695649) (lf 141300197695649)) (node (lf 107598678076773038304280644) (lf 828753600833699860) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342681)) (node (node (lf 1351717) (lf 123159530176552) (lf 1351717) (lf 1351717)) (node (lf 128107132035209) (lf 1103475378200330276) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315497005) (lf 104464342777918) (lf 7315497005) (lf 7315497005)) (lf 102258473926667))) (node (node (node (lf 79790579942186610048679940) (lf 13422911560) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1433647) (lf 136353669906484) (lf 1433647) (lf 1433647)) (node (lf 1745107) (lf 891787497707847688) (lf 1745107) (lf 1745107)) (node (lf 140203706269886) (lf 8191291228506517274698) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 9731940489) (lf 8412634115505134338072) (lf 9731940489) (lf 9731940489)) (node (lf 11585104749883086422042) (lf 125357748158536) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12913288357932668928030) (lf 6272559594774731063308) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3391789)) (node (node (lf 981886983751221386) (lf 1026940568519524380) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1017928978064261315) (lf 134699301388296) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 108203214782563847118798886) (lf 10738139158) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391845)) (node (node (lf 10846892702916925472774) (lf 17046683688) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14698504387) (lf 1103490771497566246) (lf 14698504387) (lf 14698504387)) (node (lf 140203773452495) (lf 828753601907441700) (lf 140203773452495) (lf 140203773452495)) (lf 105562176487464)))) (node (node (node (node (lf 548883) (lf 116559775629323) (lf 548883) (lf 548883)) (node (lf 10920940892388331913224) (lf 981901278542774316) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1062970472097464460) (lf 134705745166440) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 958565) (lf 101166210547750) (lf 958565) (lf 958565))) (node (node (lf 1400971) (lf 1026940568519524363) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 8043699252721969889338) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769369) (lf 828752500516749320) (lf 66526963769369) (lf 66526963769369)) (lf 3227913)) (node (node (lf 945853788618653843) (lf 119852807553052) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 11732696719070832476190) (lf 136353133035596) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1585320401457315920) (lf 87970326183948) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309887)) (node (node (lf 14966841503) (lf 11543085096) (lf 14966841503) (lf 14966841503)) (node (lf 15503794375) (lf 1103509461450686476) (lf 15503794375) (lf 15503794375)) (node (lf 66527500738601) (lf 101165405241370) (lf 66527500738601) (lf 66527500738601)) (lf 3473785))) (node (node (node (lf 7158066364012550996100) (lf 125353654517812) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 864793387331960884) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 122054045843544) (lf 16040730831) (lf 16040730831)) (node (lf 1153058410180968632) (lf 111063023042628) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 253969) (lf 15436177510) (lf 253969) (lf 253969)) (node (lf 3557187619) (lf 9371972912422530613306) (lf 3557187619) (lf 3557187619)) (node (lf 121510733373595) (lf 7305703361494888349704) (lf 121510733373595) (lf 121510733373595)) (lf 3227925)) (node (node (lf 10256524826167014998022) (lf 14227505180) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9371810785588751483038) (lf 1144039663905783908) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6913040483) (lf 747678904554274836) (lf 6913040483) (lf 6913040483)) (lf 3260743)) (node (node (lf 2885984291) (lf 918839882200645672) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 134701180551190) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040878283) (lf 91270203080742) (lf 16040878283) (lf 16040878283)) (lf 3539327))) (node (node (node (lf 11074183301) (lf 1035930178205564986) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 13422362676) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724066449) (lf 6124985639985762959368) (lf 114912724066449) (lf 114912724066449)) (node (lf 1810621) (lf 1044939574134636606) (lf 1810621) (lf 1810621))) (node (node (lf 1695879) (lf 954857689203441688) (lf 1695879) (lf 1695879)) (node (lf 12752191654) (lf 8412634141893413404744) (lf 12752191654) (lf 12752191654)) (node (lf 15101305051) (lf 7674755336560062316552) (lf 15101305051) (lf 15101305051)) (lf 3211559)) (node (node (lf 101165808427144) (lf 981896874993221660) (lf 101165808427144) (lf 101165808427144)) (node (lf 9445602264933595545760) (lf 9371981940512506298464) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 130307766132901) (lf 999880487445495828) (lf 130307766132901) (lf 130307766132901)) (lf 3490139)) (node (node (lf 55528894308389) (lf 136353669906472) (lf 55528894308389) (lf 55528894308389)) (node (lf 127556839325832) (lf 134701180813348) (lf 127556839325832) (lf 127556839325832)) (node (lf 15906676941) (lf 10738139204) (lf 15906676941) (lf 15906676941)) (lf 14227308555))) (node (node (node (lf 79791760605869320014209030) (lf 981896874993221643) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7449485359) (lf 14630469684) (lf 7449485359) (lf 7449485359)) (node (lf 1794259) (lf 6125012661583527231496) (lf 1794259) (lf 1794259)) (node (lf 17249018081) (lf 999913472794493008) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805715081) (lf 1035944472729141272) (lf 10805715081) (lf 10805715081)) (node (lf 855787295844221098) (lf 136352864600136) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 140202833862875) (lf 666609715228344332) (lf 140202833862875) (lf 140202833862875)) (lf 3522861)) (node (node (lf 1279072873654468628) (lf 1144034160575987740) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 11953832472922519257092) (lf 1103478674856214536) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407277777063) (lf 101166210138134) (lf 131407277777063) (lf 131407277777063)) (lf 3359079)) (node (node (lf 11745419427) (lf 1008900880973856812) (lf 11745419427) (lf 11745419427)) (node (lf 59928820162635) (lf 1103478677137915946) (lf 59928820162635) (lf 59928820162635)) (node (lf 974947) (lf 828759099465662500) (lf 974947) (lf 974947)) (lf 14227406859)))) (node (node (node (node (lf 1138821) (lf 1026915282369413164) (lf 1138821) (lf 1138821)) (node (lf 10994520702000933650442) (lf 1117009267364134956) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465223) (lf 1103509464806129726) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 999890383050145830) (lf 2007253) (lf 2007253))) (node (node (lf 80999653353768227677749252) (lf 1026943867054456843) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91880723694654925561987088) (lf 9150503897146556252218) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1549304248486395928) (lf 6272640657369000624136) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3178765)) (node (node (lf 29139004465157) (lf 136347495235612) (lf 29139004465157) (lf 29139004465157)) (node (lf 140200686117051) (lf 1035947775290556506) (lf 140200686117051) (lf 140200686117051)) (node (lf 141302345490641) (lf 828753600296828940) (lf 141302345490641) (lf 141302345490641)) (lf 3440961)) (node (node (lf 106113677861009) (lf 105557411659816) (lf 106113677861009) (lf 106113677861009)) (node (lf 1646665) (lf 1103475377126588436) (lf 1646665) (lf 1646665)) (node (lf 136904835916005) (lf 1044919782925336602) (lf 136904835916005) (lf 136904835916005)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 1138740) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416805) (lf 1026922976333217844) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972615) (lf 1103512766159634536) (lf 14966972615) (lf 14966972615)) (node (lf 1007725) (lf 936857586492899398) (lf 1007725) (lf 1007725))) (node (node (lf 647215) (lf 16644137080) (lf 647215) (lf 647215)) (node (lf 12550824099) (lf 109964048269376) (lf 12550824099) (lf 12550824099)) (node (lf 999920078253867210) (lf 936849886690279432) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277079)) (node (node (lf 1253401) (lf 126450682724380) (lf 1253401) (lf 1253401)) (node (lf 175926223028272) (lf 17047388286) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 765699907515662356) (lf 15369789603) (lf 15369789603)) (lf 3195211)) (node (node (lf 12013838499) (lf 116561654906920) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 1103509462390210586) (lf 57729259970569) (lf 57729259970569)) (node (lf 130857723248842) (lf 891806195445710890) (lf 130857723248842) (lf 130857723248842)) (lf 116558434197528))) (node (node (node (lf 319495) (lf 918839882200645643) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 1026932871938015284) (lf 103915460010125) (lf 103915460010125)) (node (lf 8265082710607389065360) (lf 7453151213295266594824) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 14093884496544902529118) (lf 111056580591684) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7600842271574581133446) (lf 1026904284635496472) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16711622809) (lf 1144030867007455304) (lf 16711622809) (lf 16711622809)) (node (lf 15101305037) (lf 8191291192222633558024) (lf 15101305037) (lf 15101305037)) (lf 3326247)) (node (node (lf 50031738740763) (lf 1117004865827602460) (lf 50031738740763) (lf 50031738740763)) (node (lf 1597507) (lf 9371981942711529554020) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260004) (lf 8191264177221939052564) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3293535)) (node (node (lf 125905692565637) (lf 1026943867054456872) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 1103503965503078436) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1648378493358686254) (lf 114359947427920) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 125351036682251))) (node (node (node (lf 684626317392527492) (lf 119860995612762) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228243495) (lf 15033172020) (lf 4228243495) (lf 4228243495)) (node (lf 134155184283858) (lf 747685508200841224) (lf 134155184283858) (lf 134155184283858)) (lf 3162371)) (node (node (lf 14027071633) (lf 119856968712216) (lf 14027071633) (lf 14027071633)) (node (lf 855786745484361882) (lf 14228750412) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202833862863) (lf 666609716570521612) (lf 140202833862863) (lf 140202833862863)) (lf 3375413)) (node (node (lf 1302559) (lf 15301640220) (lf 1302559) (lf 1302559)) (node (lf 11953940561512800755716) (lf 1103490769484300296) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1071984270166999238) (lf 111056580591638) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3244399)) (node (node (lf 26940786663461) (lf 7527109346167288709164) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 134702523875376) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007667) (lf 792723700276658212) (lf 1007667) (lf 1007667)) (lf 125353654517800)))) (node (node (node (node (lf 1204359) (lf 1144008871808172043) (lf 1204359) (lf 1204359)) (node (lf 11611234467) (lf 8412724198492798189612) (lf 11611234467) (lf 11611234467)) (node (lf 6375989323) (lf 134706147213380) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 1044928579018358826) (lf 2039929) (lf 2039929))) (node (node (lf 112711552835717) (lf 15301927012) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751766673) (lf 14228602938) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909840411) (lf 7453232278088559411208) (lf 52232909840411) (lf 52232909840411)) (lf 3326221)) (node (node (lf 117108257235077) (lf 116559775629340) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200686117039) (lf 1026943874570682464) (lf 140200686117039) (lf 140200686117039)) (node (lf 141302345375905) (lf 101164465553420) (lf 141302345375905) (lf 141302345375905)) (lf 3178821)) (node (node (lf 864779649745617040) (lf 426024) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 40136939708425) (lf 134700107071508) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 90170691452964) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3441021))) (node (node (node (lf 4630618117) (lf 864793387331960843) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786292772) (lf 918839882200645684) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53331750395977) (lf 7010393326728413020168) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105581) (lf 936859785516154954) (lf 2105581) (lf 2105581))) (node (node (lf 1302673) (lf 774702701744554008) (lf 1302673) (lf 1302673)) (node (lf 11363716796102272647188) (lf 14228652096) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 999919527894007962) (lf 909801896486141960) (lf 999919527894007962) (lf 999919527894007962)) (lf 3375389)) (node (node (lf 48929945329673) (lf 918836583665713180) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115557171377) (lf 125358956118106) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859779) (lf 1044923084413141012) (lf 1859779) (lf 1859779)) (lf 3244369)) (node (node (lf 15235080355) (lf 1026932871938015272) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745161) (lf 134703463268422) (lf 57730333745161) (lf 57730333745161)) (node (lf 130857051963562) (lf 108864000491590) (lf 130857051963562) (lf 130857051963562)) (lf 10201653272))) (node (node (node (lf 1630343) (lf 1026926277485690944) (lf 1630343) (lf 1630343)) (node (lf 8707655931444491223180) (lf 119860995244084) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229187940496) (lf 738665108095549448) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140203773386943) (lf 127550328864836) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5435957261) (lf 954868684319883288) (lf 5435957261) (lf 5435957261)) (node (lf 34638576050203) (lf 9150566955237920948296) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034767) (lf 5682263784414951669772) (lf 53332690034767) (lf 53332690034767)) (lf 3162411)) (node (node (lf 120409073868947) (lf 1736732) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624729795) (lf 139653412798566) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616103) (lf 90170691190806) (lf 61029942616103) (lf 61029942616103)) (lf 3440993)) (node (node (lf 125355399856260) (lf 15301640232) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410282221763) (lf 101166210785318) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911055) (lf 127554087092312) (lf 16040911055) (lf 16040911055)) (lf 94567328481320))) (node (node (node (lf 900803498022609030) (lf 125358553464843) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11879702695) (lf 1144040757645852724) (lf 11879702695) (lf 11879702695)) (node (lf 14967005383) (lf 891800696276959240) (lf 14967005383) (lf 14967005383)) (lf 3252619)) (node (node (lf 1543675923) (lf 136349643374616) (lf 1543675923) (lf 1543675923)) (node (lf 105565801365676) (lf 119860458373196) (lf 105565801365676) (lf 105565801365676)) (node (lf 17114587343) (lf 6051225687487578062860) (lf 17114587343) (lf 17114587343)) (lf 3506485)) (node (node (lf 4228112407) (lf 17046683676) (lf 4228112407) (lf 4228112407)) (node (lf 12027736542807803314182) (lf 1103512759717183496) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1071983720075411622) (lf 765699907918315546) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3342703)) (node (node (lf 57727649128487) (lf 9150422824656682041388) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724082829) (lf 1103496269726875696) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007267) (lf 828755801064947750) (lf 2007267) (lf 2007267)) (lf 1138728))))))
set_option maxRecDepth 524288 in
private def p26849 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16c03c407f80b601fa051c08b0145028604580a0814f022c05345518c2a15422acc6150ab1155630a85548aaf18542ab447d8c2e11f223cc61708f111de30b847688f7185c23d407b80b601ea316c6130c5939e60468e7882c702340b14161811a05820b3c08d02cd3f0e0248e969e5f03cc7974fc18cd619427dfc53f005d1a3e34787850de60a6a375c6fd0f021baa79cc0e11e713ef62e9825c9f77140c7dcc46f09791c3e07b845886a71d64387434b86a6190c1a54ecd80923b327dbc2631f6b03ac1534fb3828e0b2a7d8c27f05493ebe0d981de8d4b0e3c24240b981721a943bd875509c93eb602d804900f53e7e0778f9e9f5701147524fa980923a927d3c3c500f53e9607c842b01ad3e8e07c8fa1885a035a34bc69701353e7e0a3819e9f3b0a0c1534f0d80a602e40298f0c9f371ca43454f9987d61162780c2711e013e5e39587378f2e1cda7cac08f04fa035a350c05301721a843ca868b00d6000c0f14f938e7611127c8c05d04fe035a7c7c3b108813e3606180d505493e2e019809a9f13030c1534f8181c210747c046a38d4602e27c3c73b08853e1621c84888d471a8c79d806a8d531aa405c4f83817e03441524f8184120eac33fc0530cfd3dfe35080b89efb08ac14c430f85be0c3a0f1c1e303d13dee18082d09ef3014c0fc803700cd3c2679d86f28dab014c01c83b700d10c360bb80bf01a219541868331054d04b60f282d0801b014c09687590daa079c00680031e1104b602986930d7204b27bbc0bf01a20a9a7bac22b05413dce35a86bc8dcb1d6437247238f0a1c8a7b8c1b504c11cce38887329edf0cec15346978d2e02e27b6c04d04963dae0da81d89ed33d3c19c4f6786760b427b2cf3b0d35084e16f82129ec70a041974f61810e084a7afc18b05a13d163068f448db70a4c19c46878d0e1b6a7aec0f506863d4a7adc30706653d663d587058f3a1c127abc0f5054d3d563a087110d3d3d4e13f82a69e17022c075824f1e153d460cd852a9e9f1e2c38b4f4d8a0610dc2424f4b8c463d2631d87890f3a1e6a36ec7810db93d1e2ea857e9e8b1864311474b8f3a1d2a3c5c78d0f151a9e35380b89e87184415682bc9e830ab415d4f3f81d23c823d3c7a90f4e3bc2356c6ad0f2e1a3279ec42f01ad1a1607386849dff02fc0628efe8dbf1e5436f46d18f0a1b4279dc7850d1d3ce602b81fd1e7104be02a812e9e4f015479347038f521c0a378c61105763bbc31146998de21a62370c6e10de31bc414c4f39806a019a344c7970d31196e344865a9e6318343448ef09e471e5c3704f1f80ae3cc234bc6a10f2a1a5a366c0dd046a0a62342c08b1e3d1a0e39980b90d0a1aa233cc6cd0daa19e4341868b0e623c8a396c6a3017119fe05c86a10d4619e433f868b0e5a3c8e791806a9e6f02e41be86a31e6b1e143964f338daa1d643984f31836207a2096c067000204b2797c0491d413cb634c86f18f2e1bc2795c0911e5310a406b46b58f0a1ad2793c0b90d4619fc35a81349e4b10b424446f58d061bd2791c00506f93c860458efe8d631e543584f1f808a028278ec1cf13e13c4602a8f109e370f142424f1982f204b278bc59903bd3c563ca86cc80ef016c03b47298f2a1ca2789c0b90d4619fc396837a9e23040c787c0b91e1b1a8c33f86b5025d3c2e02680a08d6f1adc3bd86d29e1304b403386b10f2a1a2a783c7970d593c161e184809e071a0c36a41e38daa02e434186a683b7076c00d81e282cb02340b24f018362079a77fc04b014101f602d807c9dfb007401681d88d131e9c34487998f3218ea0b4c08d02d139f630c8e7c9df70b4c15982ca9df3185c26c84769dc73b8c381462b8c2e18aa77bc1bd037e182a2cdc6130b3618a277ac4cb0a153bce0aa816e9de318647724edb9db61c0a777c7890df31e7437c4eed85220cca773c63b0a1a3b9c3cd4eeb8c2619c416a862a9dd33acc0174ee78f3a1d72772c6310cb51bee37d83350d0f1a1c38b4ee38f521bda770c2bd1d6b18ec75a86fa8c4b183431247498e921ea435f41dd809e077276fc74f0ec61c2276ec7a90e913b6e3d487869db31b0c76bc78d0df53b5614382289da713642e7840688cb1194768c36f00261c7c3ca86768ebf172c26983e3080d117e3c5878d0ebd115622a80c308bd3b3e0db81b505e93b3602d80f100ed3b2e08381209d1f0d7c7474ec99d9233541d18cca8c5f19bc3174ec99d8233641d38cc89d8f0bec17a4ec58cda3b0e17e86509d830ee41d08ccc9d7f1cbc75ec77b0d6d3aee1ca85690c153ae606480cf005d3ade31d87691d6b1e343cf4eb3836e06e43054eb182860482757c43b01ad3ab626b840c9d5718142414ea98ce218ba753c4e10a193a96077805b028e01da751c4d7082106a605e80cb0349068e0d480bf03453a8602d83c700f53a7e309862e9d3b184c3154e9b8a3210b422e4e9981a2069274bc05b01e201ea74ac0f51d270d0c1534e91850617aa747c09108620fa228fc51f0a3a194228bc5170a261942746c42d08ba02fc2814e8b8312146421685029d13016c21583c307293a1e0dd82289d0b183431185490f121d9e3ce87669d0718ec37587810f413a0626b86509cff130c251444b8896114c06b4e7d8c4619643c38e7b8f521e9a73cc10d02c539de30685930916189a236c46b08da00ba310c60d0c41) (q (ReplayFast.packedGroup 6 0x33dc09e8cdca15f16fc2e583e8a15b1d1c34a50ab80be121a854c4390cc1429e07b80e919e940ee81d8380a14b013c093415982f2040c0ac50a380820462143c08f050e035a850ce8f213f172c2dc46ad876a1ab4034509d81fe040c66f46ad8d5a0462787c0551e1d426e11781b11ec142660d782311ec1425e3358660a12b0a7c17e85d3013a0982849c269035e08b410a5091884a15741be46998d32026a83dc0d5018607d400d807a855310c483d40a581d60292151c2a901820a8a38bced70e2d423e18882b105dd4236540899f0b1e29e2845c52f0a9142263388650a10f135423b412b820a0582092c12b00320492842c59d0c51420e8388476a10311a477c507f88d211da83ec0ed08b50b6633882d91d3941ee1af8394a0f31384261850aa0ef1344234847aa0eb0c1c172507388ce11e2838c6050aa141be26a847ca05f0f8c817506d8e0e3b5c7a1506b84423b1a834c5330b6d419e26983e3096d4196362879ea0c7138425250618c32189282fc287065d4136265904ca0bb11bc25c505b85f6194282ccf4f0669415e11085b8a0ab1e64156870305cd414e7a48620a0a30884177504f855a0b9a826c085010605c2825c78b0c49412602b87311e6a3c0c396800903d1411e04580e901ad411600c81d8a08719343278406a083134c25e503f809e077a805c0f7201540f61be903b9f3601aa7d0c18901ee3e8281cc61503bd40de01c80e104120edc03550358a7216da819c039073e0df47cd80689d53011405145298ba6103a258c4b11cf1148e29486410a4518be754862f034940c60bf812ea05f11bc26784eb096d40b6082902b830a0582814c0df007e0fdc04d4ff38b923fca086c16102ca043425b46e1845a1b82813c0f90549409601b806a9f7f15047df502381a2067a810c4f30a410d861b183610c15407e399837a86930a0419d901886830d241a08650a03b10ac1ca501b88ce11da80cc0f9054d0cfe19f8650a02f19ac2798664a02b3d9404c50138b9616f27edc0f11fb5404629985509fb7011c7ed500f85060a92806cfff0b75402e28c81a4a01319b4331500789b21942802c2b105e9400e19d8281054d0c5618a80d6a0030a040c78fa29d5f063c75746cb835e085436581d29fff17ac7fec5390b793fee2338ef89ff30d641bd4ff78b9a098a7f8c43b1fe13fd6135855f0bad3abe1478eae9fe714cc2de4ff18cbe3f7a7f7c2ad05c13fb61fb80989d4303cc7504feb89b211ea7f4c71506653f9e78a8f00802704bc75e801284b310ac22b425784b2095c3284fe381da101405146a98e6a1aa434587331fc53f961dd806e9fc701ac002837a9fc307a436b873306fd3e1e39a8f869fbf0a3c2f54fdd9e06079a7edc14500ed3b0676086aa9fb300840ec4fd785ba05626bbceb303c134c66988139027e35da6aacf3b00d534c6698813d1aa93f563458fd39e2a079a7e8c04900ed3f3e1ac837c9f9b0a3c12fc43901ad096e12f864d04b53f2e0ec81b90b793f2639d84409f8f172c3284fa7805207827d2c6b11e313e3e084860a9f17173413046e184d206bc37082149f0318ec7bfc71b06693cc63348e9c9d9319ac27986609d831ac409746cb8d961b8a75dc0ef0282011c03b4e7f878a3eb273ec6d11e011c36791870c8f531ad409a47a59e660df234bc1030269196e041869683c7015c0f144658c62196a231c46308c91e8e02f8eba8f4302247c0467980b219e2109c08704251e760718f8e8f3718c479847978c6239f23cac5811d911e3602f8fa68f0b017c7d2478181063e2a3bfc04f03b11df61dd8ec080d7014c035406780a6019a036c05300d901a6029806880df014c03744a98c6612a2252c6330949128631984a082b302140ac41e780ae079a04dc08301350856043821482b702140ad437f80b20dfa1bec05906f9025e041809687b302241ec437b80b20dea1c1c05907050e0602c838083db015c0f641e980ae07a20f5c05703d504d602a813482630154098413380aa04ca1ebc08907ad0f6e04483da8133020c04c42bf8c220afa15ec61105790b0630882c08577184415d4217810e085a311c60d0c45195e318865685c318d417044a78c66129a251c63309451dee3198e7e85cf18d417342e58c6a0b92171c63505c5189e30686268cb318c432c45478c1e151a2a4c60f0a911da63c687688ec71e743cd46e78f3a1b9a360c79d0d8119f63c2867c8d971e1436546af8f0a1aba39ac7951efd19de3ca86768e3b1e5439a471b8e3a1c6a385c71d0e151c0638e87008ddf1c7437746c78e3a1b1a3b0c7630ec11d3e3b1874e8d8b1d8c36247718f021dc23b5c7810ed517f63d485fc8edf1ea43b747118e221dfa3bac7110ee91d6e388875a8e8f1c443a347418e221d02393c7110e4d1d663ac877c8ee71d643b947558ef61d523a2c77b0e8919ee3cb867a8e431e5c390463b8f4a18ea3cfc7a30c751e6e3cd863a8f071e8431d46818f3e18ea2fec7830bf9004e34080128cfb19f4009467b8cf6004a33bc67700253c0602b8f009e33040c02a8f189d63013c7584fc581ce011403b4f418c223d0276ac08f1da918be309862e9d97013c7654ea98c263aa274dc0f71d350fa604883e88153022c05440a5811602922a9c6150aa507d602e81f48453023c1144e87811e3a1a314c6130c510e5602f839480f3) (ReplayFast.packedGroup 6 0xaf2000c0e103fa09ac39a8f0f0d1600040335187874e0ecc65e5185a30a394c1df8e54a30b0ed41db8e64a3070e7c1d583a91cbd45fe1d483a5075639c28bec14f02413c7e1388f1e8f4f1e9c7a24ccd999a0e6c6634d5188ce421a629cd5118a545ee2ee86629aa345d400f80150251333e06680bd0549311e66783f3188d35361cb85a89a9717cc15e4c5598aa0eec1de8e6498ab39841df8e6298a7016c02f8c5318aa35441da8d4a98a7314c1cf83a91a99314e02d917b0736314a8bdc05b18b545e63978f351d7a1cb4003812ea2ef0e7466051718a62154a8b5c605090945a62d485a70a62155a8acc2770019455637c82c0a1f70e5c8aa4d839b0605ac6864d3b80be358c09c8d3a9fd7119c7f546578c32195a819c68307053c461838ef09e130d741eb4dd582f23c4269ac0cb003e058a658c789191b1be415d4c5d839e3d0244fd0fb0c4d209e6258c3b02d631aa3fec6fb1e851efe008800320791ece1b8850f8e421a321e8c68b0e520dea093c5d11d89008677581270a1e00841e880cb017a069c066917d03fa0a9c6dd43d1819602f40d3801f002a1ecc6b3813907a1143e0938021019602f402d8eeb034e32121e8d17b1a79049e85582d722d100863fe8eeb024e10f406580bd00be017402d8015004231740d3850f104e0f4444f81cf0b3a077c3df8d9898bb016c16b81a9029d209e8ba8826913f10f402f805b07a2167444f47bf839e02f406682a700b631746468d6d1bde04f416b87be98bb032c05e805b03fa323c16b8865834e31d23fcc3592065049e8b582d7024d1fd602f84848fdb07dc0fc8cb08fcf1bf415d47e19e120a62287c50f22ea2192093c1270f7d143e8ba87b6824f032c8bb80bd034e049c28787ed0fc2016c00f8015190631748b8813b22f634d23f0c05d027a35846b2820122e235aa287c05f22fa143c6eb8dd522e2377c8ac856104021fe2287c05b1909049e8bb80cb017a069c02d80150042077c8bc81271b4e321402e81f90fea1f9c3f0850f1ace1d743b281390df21c6c15e833505563dea093c0cb017a069c8bc80150042077c066805b003e1fb48bf9175024e0a9c8c08c4d0276317a8c0c1fd027e350a3f6d1750fd945fe06680bd00b6007c00a81f903ee45d409382a718c7318c09d8c50a2f3005400f917d22f645e28bec05d1b6945ee8ba8126a2e3033c05e9170a2f3017402d917918c204fc697517980ba016c09e813b189d45de16a916aa2eb017c8b9c4670909219643e848d10c945c62ce845ca2df1c841b7516d8a7215ea8b5d0ab22d3033c065805f1d3a19a4281846f0909459e38d87aea2cb1be415e516383fe32328b0c0cd017a0a9a69fc2f906a134d602e805b1a7e34d41008c4aa2bf0c9c8aec2b105a1456e0fe81f91bdd456602f805d22af14c42bd5155819e02f422e515386c23a2233cc67903d1454617d82f0a29f0d641cd837aa29b06b48a5c27903d102de1be80b703d145262208d559aaa1cfa8a3c04501ce01e28a2c41507da0f5c1b791438e461ce28a0ceb9072944fe21c8394a27b14e42df513b8ae2433a124c28504920a920adc10102d6056a89cc26f01ba1cb234bc1790d2d44de02a81810d4d44d607480a0a26712cc747513184e207b209ac17f026944ae073807a9563013c2ab48afa0b2189a293c61b1d92149c457897b864e405a457c5dd156122ae29090ab0895149e30d8ead12f6405c764828f0c363ab4457832d1156178c06b9101168244ac18084f30cd617cc2f885ed0c1a055417187090e161b143a7863b094e17041ea91332262149c58651338c36135c8988b0c9d5b1774764452788a2149c8238eaca2630fd40b8512f833a1144293512d81ee1492895d103225644062379100a2572c64263895ea11f0be4847512994c62574893c11511d9449602e81f5004a035a891c7890ece151a3a4c74902e1448617c8650a23f119c30551198b864462761c6731d850afe2fc82bea23b0c74877511b88de12dc1548488a2330db42c68546a22f061c143511587c6103a883c531220d444e299821b0b71444626184e10941443e2e281cd0526090a7fec091011e3ff275ac6111d69443664c8e07073e3822885c6710c514426298838f0af5441e2cc8550a20b19c4315510388ce4406279848286ab066c1aa50ff8122022c2e5840ea1fb17ac2df50fb8f121be47a150f98116023c130825b0ba2438a37ec76b0df943de26781a09d6b3ad47a050f58f1220be37c8f408fef20bc0e581d10fed20be3f181cd105d1f46048808d09a243d23ddc7d10f76045441550f588d212f2879c017004a0762878c03300cd43be3368664a1db0a9c12d50eb85fa022c00b808f004a3b1481c8262a1d31e0c3b58546a1cf098406380bb054d4396298860aa1c7005c01281dea1c318d43b150df8b1e1ffa86ec4f30a49436e1568ee0a1b300cc0348f650f01343e0b58d0ea1af0a140dd81f4a1ab09fc86749b7939226ec1b689b68f4710dc3d1423b8c221be43b1823b0581434e0e081c30c15434604382690d4d433e0d981f4a19b04f40994dd18a0e139a6e7cdcf0a0e3742865c18b05d60582864c0f5218f061c06b50c586860a8a861c0f52183062406b50bf84fa0a9285ec42b08b142ee13e8245217306d411450b781de3f4285ac58d15d542ce2c4858315cd1e9e3d38786a163))) (q (q (ReplayFast.packedGroup 6 0xac418882f095e73a0c120494d95e62534264895a95e7132c2668af2a39f013405151cd8852148219bc6c70e360bec76382ef02a20c040b8833701260a4413051cb812609928e4c5830c45471e19386649eff3dfc3d7500582c640128e2c2b123870c9417751c19d8e3ade177818b02c5277675b85488b13164c2c489dca0971c1c30c904aa37f0bf484451bd820a04828ddc60d0c1e29ea8dcd02d0a4946de3348664a36b055482751b381e601ea8d8c1110579113e22780d6a35f184c3378650a1b711c40174f6985220ce2312cf690c49199e19386669fdf19b43304ee39dc63fba777c6350c22436a76dc3071e8a3b6c7f74ba79e863bbc7a247ad974e1eb28d6c0f708b932c66588626a1df0c5c877517f8c6245fa6a5c7630d021e2476b8d4b0c4546ae19282caa3533b5c16051a7a2aa1e223cac4730c151df63ca877ca34b181408751a388e6043a8d0c4e10f4d467e0728f86a33b0ce47a78622a33700740ef5199830a0d42844c6132111117e22f8626a32f413c7718f40a32b06d42ab518f889a14825d5c1d70aad2e9e3c58f44973b2e9c5ce8655175546163068a66a307061406b517f8ec61e247a25177820a04a28a5c18503494526213865aa28b17ec15e50558c6a415289ccf490c4d44c60719148a257010408d511f86b6451288ac46f0905444e04191389ba310646e8430f84e60c3a6d8c0f51b6110160c28404868b17341a250ff8202465201ec03d231d0d1e02b8346a1f70eac8bb50f7a306461286ec4d32229432e30b911ea16b160c85a4fed81be3fb285ec0f92179432614090c8a16719ac86e50638986418a109c27304251e5e30687969d4f130c7534889882a22223dbc18d0f6d032e0c680caa15f0a0c74a509b8b9a444a834c4d721fd3ec60788fb0a0170624805478d81e21e323c0c0db0f0136e63368db89fc717248344fd98cd218a27bec045225512c60c684b09ef3012c7f14f758cd2198a743c2851d0d3d862e488a1106a173440d81d101061704043881b04821bb43628085010605c43ec4f398ac619e2779c085010e413a760c43b1d530a2406b48958c6218cc44a4dd383a209026e6c5970c51370e18b86629b730c743314db7805200640ef4db1868606926d0c3612039361e85785b89b0718241664d7586b20dfa3dfc0ed014d19e63df86789ac710ec0c7865f0a0534ee0d891309a6b13ec82e4d0f8cd61992686c04f0251333e6878d86990b135423d4ae981f203d4291479595d21e5262ac0f1054d1df65748cd90efa336a574d17f18a92b9657490b315c931fe35b813298e306b413b81e698d3039c7544c6788d212e2632c18d0255314e2638ef2924b14f4017488986b60fb41eb487d8ada44fa423c2a304fa098a3dbc4330966140a34ec5cb0a7e0f842db448989121a7448d81cf12491a760e581cd12691226481891303a22412202d0f702c50da600e8120868b088412e433b9dee09fc0fa4139875a0fdc01f841706b2453c8b7872a82330684761819e8043158c8a540158042005408c83a9073e35d208cc05b18d20e6c63240cf822241ba065c4b302c502f630084888043005401083a9073e0e9472c80bd18a6008409c811100b604640a4906f0f6d02f61cb80cf017a11740108015074a0e7c1d48e588043005402d833b07420e6c6608c5306760054088834501960e5c06780bd08ae017c2438feb09ba00821a2c39b00b631f219dc05b190a005402d811919aa0e64661430b8c120b4212ac0ff025d06a60c0812e812f03fc8184015802a06a402f8097023343ec065c5192155025e04b83bb076a394204bce5307623982028c3b7183100560d48c5300be36fc08c8db900a2025c05e80150145025e667825500be2efc1a284050615014602f8d6301fe01746d881111a7600d40288d0d0106036c065833b0d36025c04c822b108e36847bc81ad0d1a0da433d433b80be358c07f81111a761ad48188dc306920c2e6e683b11ba5032e02f8d0d01b6358c07f805d1b62044469d8035019a032c05e801f1b06058416e833b1b8605fc13b9031001a1ae40fc83531b420c2c19882a10456091434e8db68677007c065816105ba033405e805f0676432c6db8f750d3b017402f8db1036209c406d808300a23d8437186e50cfa1a743c0836986d2373208ccc5300be358c07f805d1b6204440d48d3b0196007c79c826b0d161b7c35890311b86046443e8d0d1b06432c0b08db705ba426a43ecc530352017c0888d3b00ba36c479c86930dea09ac0fe80e1017a00547be80a08233017c6b180ff022234ec02e8db11e721a347838035023121de269840c908f00547ec41a980be016c6298cb50352332a3e6c24b01410d1e04381b10cf506a602d805f0222032c00f887d0352058c63841a980b6017c633813b022221f44448c4316ee02f400a80a3014231fc3e68d350ba6017c2438feb10ee055442382fb0ca20d1c28d81a89a6b017c02d840519920eb465e47cd9fd61f3263fc05b00be31fa444c05b00be319c07f8d3518e205e4760919490fb017c83b848709ba13ac010c02110fa122c4445195807605ac08c51938d5e1af28c8c60508f545de1d19176a31f08d404d475b89ca1d6c35d4345a2c20cfe1a2833ea31b06b40f3518b8c0a1222716c701058132ce6598cb5076a38b2659c3a9073632ca8c4c6231dde) (ReplayFast.packedGroup 6 0x3843f0806aa60b1054221530387aa1754980c2110b754bfe21983e8a5fb18242414a11919e123c50850898b96422297dc47309094be630684cd22fd41f61ff907ca5ef19bc3144e69883e10642138e68a5eb3e8421584809e53061404680f71e511a8e02986a2a5e7023c045825b0fbd4bc60c08254a5df108c8a752ed882e453a975c6b31e0e046a974c08f050a035a973c41d06ba0dea0e1c229038616da356c0350d594b961ac839b06dd4b8e076842907fe028c00e83e8a5c314cc2dc52d9a5b21c52633c4d118cd4b7e070806aa5bb17448835167a2ce4a1296dc3d50b6d4b6638282ad05c517f637c8635055a17f43b184c12361414617d9050a0af173482b52d785a24b563048484a5a715d493e518f89ae463a187c17b061d4b462e98baaa59f173c2ab434585f60d1201ec0dd007943762e590dca17b0f0485e52c98cd24b22953c4cf254d154e2e88552a37718448dd51818cde1db2186c27b061945e602a9178881707e48c044098816192c204520b9e6607aa3d2c5630f4a0082903c3b1007201a2369c6d30d22019c00181e89bab02146ea51eb80923ba211dd1eb047318dc11c823b241547ae3b186810e2a3b5c9038338853f183c8f5429d853e0a7406b52cd898a1a02965c4f30a454b26330828f0cc94b1e02380788bd317a433152c581ee3cf2961cc531db23d0a82cd0590c454b0614190c2a57f0c8418f80d6a497492c94252bd8b723a1c2bf52bb8116024420752b9811a024425e5283a1ee330c9418cdaa56f12149438482a56b39d43ca52b389064ac630482caa55f14d42a852ad831e0cba2a9c53703aa154a955c18502d14aa66fe8cdb03f2386a953c4eb20b94a9652f84c514a14a8e156929aa54318d451e529f8be63b92405c08d011e0bd23dac7b50fbe0194405529d831e0bc294dc30705c54a6626e905ca52f02ec06382a0a52b39d491952939f7612ea948c27d050616e27f6c03f1fd9411630385509c5300a48224e199c3233440fe8e289bb719542838dda86cb0d941f4528f86021bee37d82baa51b32e471181fd1c1d46163089184a5170b341659289851607d2943c43707294a161838334a5070e74665515b9cea182a655ccab191e456c6f35281852608f293fc1cb1e8149de0c78486996b0e8c1de8cb49ceb0acc93f4caba4ee32aa739ce751c9e1954739527f856a00ba22bc42d08ad49f614681f491c323842478ad2a4f7387c72782df1b2d000602b8000a4f3132421f8510a4ef080c0fb8c98a4eb3e842435273997638940fe8e12a4d711cc9354ad795ae2ce2938caa31e8229a282ac61120a932ae700915b19553e3e0838f8ea4df061c19747ad8f5a38041008caaa4db11c41b350f5a1ea3d12935c2b50c151eb60ff820919310c563d6865686270c4c18a520383a2480a931d263141516162c28b5ca4d316342c789b8a4cf18645a252658b1e26d28efc1d123bd498e0e689c2a04319ac81051dda3ba27b2377c6ef048519668b38658924b1cdc39e459b8cde166a224c4510892035a3f3c7e70a9114ee305853b124949862fd84a2a4bf3fec51f525d87aa128292dc38f079149667aa8440a4af0394221525589fe1982929c48f11e108fe108823e9d3b074474e51e18b0218a27d3c04f1f4d3a768f089f48edb0b5c74e46ef8dde1db2928c1cd1181493e1448f74a49b0cd4925c7170579492627f838b090d113e223844e84bf017c12f52478b023f62922c0ef00fd3d367a68482a48716747ec52418512402291fc471070e0d9a91ed1d90c7548ee238860aa47310fc56a523785ae18b291ac2c705dd48ce237860aa46314c42aa522f85a60b2a916c38f0aed48ae90f84a0a453122c56a50e58c2a4392913c5f7057548962d3855095af2c9c2458ad686670a4c1994a4d94ce29842458a4ca447487417752218c1a1d8a89cc60d2271487e26e90ee9b93023404782f29b8b37242838dc4a43b0adc15c802e9dc31844770521b85de16c43055145a28a128a90cc5970c5946c623085fb2361485e15582baa42b072c15d52138b9e441a8d8d1b108f54846158832705e1483e158832705dd48363b1920b8e2a0ce2904d08b02e9481e11a82c0a40b19a433052039e8a323674287890bf232323f3c5f30fcd48068d38626a38b044423e508b8c221b0c3638ed70c7617dc15e46fd8dfa422a59ec4cb02dd262e0e881cf131525d60e881cf132125b64b68b3d098e25d24b6c4c3099625b2535c2b1238a041417a4933a40224cc2638a6aa403130c26589308a1310fc28450538c1a414a8ffc3b907660e9c72851fd9b6e40128fdc60705dd47e615890caa3ef134483f49d78396275a8fac2b106460bba8f9d1f312ae13244ba51f3899a132c582497192e2132426589529603044483b4911899a24424b8cb01099a25c252bca5714aa13344994a578992132c496493594ae133449a51f189a211a4027847aa3df07448f2495992b2130c263895a92b32c4c2658958a3db0ac417b51eb8b8a1d8a4c1c1d1039e260a8f4c7590e61479e38085f30575471615882f5238a058a8f2c1cb13911dce3b98730a3c71a0476b91d2a3c3073c4c9476f8ede1e1a776c3011dd9477e0e78986a3bb07344cc51db85620b328ecc71b0db546a60e391a8a3af1c5c16051c98c3647228eac19b0a4938b6716863aa3a7074416051d185f2)) (q (ReplayFast.packedGroup 6 0x24404785811ffe18fc74f88b6904b32a42c08825116d16466548591116d209606480c525ee140a410c6430c5116462c085911d3e18fc7fe4591811a023c8f685812216031405d8017004a0b5c0ef8c3f107a1fa442687e5104216440e788410b3621923f4c017004a077c047808d060e217c4128ca70fd120f600b802503be023c04688a910aa201441e8ca7839e32ba61fc017004a077c047808b187e329c648823121da324406380bb040a0a9c65650ed818e02ec15392f2995f31b416f8c8a9953491c45b4c93819202ec26784d308b60f32621c8b70116031c05d8017011e00942c0910b03be324c876808b1886023c6548231252e1f7c1028cae897f11bc25f51a78b1e073c8d38f44a60f173c2a8519189b2464496750419282132c54d4475805611d48209307096d4d5e55d84cb128d4cf631c8fdf8b1e4cf215cc5330056088415c90571fe63b1c21a815f07d136c604780911fe52eae2e88baa9a9b088417d834517a7098c55ec0eb014529d6176860a93df13ec3304659860e196494249cf860e4b6494247f58c8e18f42954781886a3f7a244cf650f0104e61d88c1c822704e49ab81110c021fd4089814d1e36303a089c11317a612249b08db09103170c3f3448989121fd4415c6150c2618049bc848489132f4c09c8147091204dc9ab8b7d176a300c01a80ff01c220aa3facbd302724d5c24a8147175a2df401a935702722f4c0898489026e2ed407f87f5185a038c415c0690d161ac409847f58c02120c2428437235912260898bd302724d5c3008397090a120c21b8495028e12245be83bb235a30b23f8c0ff0261125630a86130b52303a244c6150c263532089c60109061374242843709e620ac5e981390fea06640ca819b26ae185430186490c26185c244811311022cb459780d721ea1e9c54e830113dd044e9ab813917a6066c0ca81990fea20ac300848309e6121421b84dd0912185c08987e70b8a273c24a87f1130d273e30b8b36892b171426e87a7269a0c043248617142a4c9454f4113a6ae04e44158601090a184c30b8505026e185424a89610e86044c3588131176a4de42d444898c2a184c30b8489165a073c4e744898912185430186490c2e1fc40e78881157a2cbc06b87a706020c1c53a8a9c8fe3180c32486170fe226c44e880d70f4e0c0418389a714eb0864177491992f2073c48c482b97a604e43fa8199032a066c9ab8601090613cc30b8a410c262a04300848309ba121421b86030c92185c4158a6901ae1e9c1838301146627be11282ee93af267453a81cd13dd262e4c589d7143d47be2fc82ba891347bc30a86170912261a9afc6150c2616828f7c6150c2e47ba8eec3c10b512f4e09c811117a605227e1c6011e362eb25e9d3570c2a184c3008bc3090a0f142d44bad8c2a184c2d44a678c2a01240ef81b503b619243228f7d1f860982455c7290e8512260e78a1282734dd409d8bad26ea4d5c53387f5091e4d7c30a86490c2e19149bb8fc5216e03bc03f813917a644a49b088ab033e0354244829d04c9122630a8617091204548ee4bd38c2a185c58f89c7039e298209cc0ef00fe04e45e95379871e16829bbd375027e04ec5b34bd3a16e2f3a09ccfc5216e2e1c5ec83c7078a2f4c09c8bd0a6eb185c478537387fe03b421484589e933d248e453438b8a4d0a9b8c221211d4dbe30084fd090522ae323863d1156035a9b6c1ad04d607a29b5c7290e3d4da61e08c1ca6cf038c9035365832a4d8e27a8524a5eb4d843fa860125ea035a9b0c6010312120a455c4f1115523be590848f11dd299e309861711e7299c479811512c14d7e30b87ba8feb18043fa535d8c2a184c30086a513c54d6e3008484a6b3185430989e2a6af185430b93551656184c30b858f16694d5630b89cca6a7066429552e580824b929a8c393090d4d3e2e685390b714d360e790f4a1131364844534b85da12c490d53498a7217742dc53479f1e00ba9a2cc65096d4d0e0e887e6a6830874763533f809602a299ec1cf0fcd4cee2ee8db8a67303bc0d052b5a56a00ba960c43b25814cde2808664a66b10ec2199034a53b063494e533388de0d92998c1b3207d480e30c85c524054cbe30b84d10ca14cb62708656a657133c0b153298c96193c130514386b60f648a18370a64f119c24153258b9a088417982ef0c0e042c06585bca647173c2ac52c5811e0a2496241eb84ee07aa79cc4251e711ece01c835b07e61ecc98f532184620fcc504531f81b601aa896c66d257e19926c0d12d0a41342e6c0816b1a154c7600e807a8f4b0e6c1ac81b1084a1e925aec39b1291278e4f18b5d13c926864f089a103a2264253dc1cb039a29ea4f1d31d13be160c4f1531d8b16163c5aa4b5d96b2161c5ae531b8b222d6241cc8a5103a074441c5319841201ba369c1fd0da54c5e77b81f4a62b13144b542238bc2088c2dc5313a1a608a2086c18b05d60432988c49b02c54c3e8698ed4a61b187c2d4530b806601a2984c0bf01a61162983c18d02c1340604380851a013d4e393869e9b8f01240ef81d90ba21542423c6290c7e190c42382a69b8b37146e3477581e23d4a0f1c55f229a1b5c3ba85948023002c00881e29d230a0c7c48e90a3d347a42eb52e18b924b828e6c3e32081323626784ef097113b627691cd096d1f9e64685ef0fcd323664686228fc3) (ReplayFast.packedGroup 6 0x35546a98cfb03fe33dc6778359074e158413590b719c606b47f04d65850603bc6f282a69aa735946788deb19fa354c7e64d65878a35927eec3b719dd328e21c80ef00b6023c88b828919da035c13b818519ba337c34b86b91e06328c0d681e703ee3f3667590af19d135960778d649f7701e42b0855f19e23f3467e4ca39946338a6c3ccfd01aa030420d8425084e33d46788cf907220e3c29c8d8709d6117214cc269045a0a627d8cb83082e10646788c3f19f13dce2b9860a9eaf32946724edf989633ba763c72f1d7a04ca74fc3c50ae241ec1ca4df580b603c406b4df1810e09cc39646c9807233ba109c1f7035a09ac21a8cf3199e37c497341d399d2080c072826f21ae0a641168ce6835700940d98ce31bea06ec00d807b078a33ec0df8555097e37cc7c88cef0086339c0d58e9f0456074c36486df19c2061c0c28ced0426337a74fc1b30376006c6fa807b078a33ec0df8555097e3ec46f9cce719c633a412d822d1be537d60778ce09be708144c64d539aa6339413580ef19ee33bc67581471f5201fc67183c7035a07dc67a92ed1be33f743984d539bd633f4146856f03ea006c6a94deb9bd633a46aa8df09bd73554677842519ee453c3988f031d9a338c6f9827f1bd537ce67282790ac606b40f64df181de01dc0778cef084a016c0248ce31be2339403f8cf7072e0f1c8a78cf50e563cd40728f230e7e110c22289b30a0e33e40c4843325d2424c6734df183ee312c2b187311e0645326f5cf571bcb0d0c6754d89840e35a461c4d6d81c601aa6b4c58101de0de421e83c91acb01fc6aac14719d5354e7528cea9a2303942224ccf874233da657cc9d19ca03943bb8f350eb2109402c8ca70ab6435c8678ce705164344656cced195305fc66e4ca7874a1dce21283808b2b157467784bf073a42443b98594994b0b1c6754ca39f5233aa64fc1ff03ee07f467d8ce3187232747978cf4993b326c61c8ceb1f52338264dc0e504f207f41d28f38992f33e4649c18119b91a8604484150d41324666e8c8fa1620032645c26f0aba0e8c20b91e90701322679a838098df0ea467b4c6d8bb637443aa87789897158c1ac84250705056634b8f7302b123ae4758cc3074a3962475c399073e3352470c8e10922122c4754a0d8b8a170c5064c43891e2c7a61fc47f1ded30f66b285071ad1213e17d884e919f233c48f811513d926ce4d98d5307e633d24d9c3f707da33ca43dc0e31aaa21ea458c6151f5d22a600e8394914b036c86c473d8e7a227639b83d890f70fb4982486d822630c2434d0d721aa098a432c2db05952186787917906f7003c1bd485f90aa37ec70981f91975215642a820103f6323a42acde7040e3262427cec703160bba426c1950a4521060ca85248f5b1eb4939483d831a12ac0b24831a08a076a412c10b02c1208607992c69033265c4c189b2902f171c12047e9875e398203ccdb100f11eee6678d3c80f301e445147b58c1a4832274c87b098a21b203cd0df00f222da150c0c9018a0244046929280f303240638091011e160403c86291fb218fc2f585ba80f3160491b8817018a160403c87d108ce3f647a640798fd202ec06382a70fd2205c00b802302461eec41282a1017603140d280250b0201e40ec882121f101e600b80bb00f2022c047825b18961ed440c84e8904b031405d81a5011e34da150c38f05412066118822f1a85205e2c092f7116d201617c880a90030c7480b47f79dbe129a3f2c091011e44f2341c4cb1f010c3e156924a85430c3c06380bb116e1fa43fb82a1054e43e2150c7ff0fd202ec06382a1040e082402980910116020400b808f004a02340ec87e51bde37d46c48df31a2237ac0fa82c7083a0d741d580db0ab635b46f8837d02f209cc34147f78c8647823f2c0c70176005c01282a103b21f923f4c58122151f961008209040e37923efc4cb0c6a4832386c2b110151646047808d05623b1a187cdb1061d13a6045808f19ce338c1168ce8897f338c2a28cee861f0c3c2c088b70176005c91b8076861f023c0468591061e0c9c8f6430f8b2212fc62187df0aba158432980c70116005c0478025011a07d40ef8c89192e31bc61e8ca5035e08c42748c9b061e1c3410944e98ca6197c63084e919451f7e0638017011e00940468581113a22c4427910b10c207d43fd81df1062073c7a08c6d1916322437c82df03fe3fa22c8c4bf018e03142c085910fbe22c4459884f22160cbc4308307018e005c01281f50ff6077c64d81fb19211f7e2c884bf188616042b087df0b0e200406380c5004a442c19781f5100a1f943f48c9a8fbf031c0628025114a22a4426910b065e217c18381f51935164625f8c43018e005c0478025011a0ac476381e10b2215843ef88170fee07d464447df9886158400b802503c212fc2c380c7004a07d43f187df03a232222c8c017004a023c04682b11d8e078484780c701762274418881903a207d43fd82a122c63222274c08d18de05e40488c9f06ba107424f84e90ea63cd41bd839d193915f606480c70122023c87e44bf897e20942c0857d231615da2bec581195245b441e8590897f024404684bf1952164442085811886032406380c501760244047808d1f76192c32084d31926116c7ff90fb0afa21a41638e9e908302440468581099e12f430285770af620f616380c9018e)))) (q (q (ReplayFast.packedGroup 6 0x1b4e39492e68d6f05a466f45b187564242221c003004a005c013809100f233cc67d841d19e215b41e0914083db0b1467540118ac6327c82480110705000e00192fa826b10ac67a413180720b7c43d844319e60fac89940fd85d6339a001ccdd0b6203f40018413086e10c42158cf919e633d40c0808905be3c9a001c0190d6e000c67a8131236630e2098c13519d20c3401586b7072a156c2d88cf7216204c475e86910da633942b88cfb077e4c6209ac00319ea00ac35b8395003e008c005813501f21e146258f951b0d000e01586b7072a156c2d882df19ee018c61c86d5026242c41dd8ce90d723af46368f030d223394034800303d91b560988ebd21621a446b446b78d6e3af43488063187235946728c6d19d20c3436a8cf5216235a618681768dab0f048588cfb0daa33ba636c029001604d413f8c6c9acb018c61c86b71d7a1a4435c8f03072e16c46aa8d6519d202c409a4d65872e16c43d4820119f60f04858817719e91ea63d4806a9aab07f463887a98006079a35bcce1035630e4098ccdd01fa42c4098413599ba01542d880fd00563554141827f050209f467e8ce519da339c0bf80870f521cb416f8cf5026a0f0467d855f1a763c0c1e186b9187242c48184135872a156c09a86b71a75355600f80230016035c6a9c0f519c131b66a98cfd0aea07d22ecc6c90d450d261a48cea8b6331b42ec82b5170609ec1398cfd19ce16c43ca4c6d99ca09c4673827919fa2e0c2d8926a8e7b0e5c28384190e823442271c0530a0e106416f87350e761e7463683eb1d1e126c05c41bf970630fc67c81bf19ee141c67e81bb005a138c1ca839719de1c44850846f1ded1c4620d843d19e626cc636835b0e79138e21885be83d3157c13c820103d21b5c3a0871109c5354e20d8425084233d46788cf301221e12651c41b04f61cb263fc05719ce021c3458cad0e6931c60fe92de98db0b7c21e8cf313661054220402199ca06b467880210dae1ccc76f4c4b85063cf23d2cce1189633943d28c9f19d1312e01c8359084a0e6c2ad837d0e661a545c28ce901c242c40344b859eba33823d2c55b035630e467282790f4a07e46758ce3218a091467381b119de07b47998c4a8f4b33946758e9504fa339c3d28cee84eb09d410a48698ab62e14672827f054e0a9417e88690ba2168416a8cea970b158c67e8b8199d642bc67049a9a1ae33920f5cc7f03d526967818d3a8eaf33dc1d68cee83c70eec67b4177a40e33ba005c75719ea002c20c8cf903123382005cce10eae33d416f800b19ca05dc0f18185030e30e466e8cdf213a33b4042827721623c3a16fc0e305bd26062d98cf291870e647fc475785be1d5c676818719c11d5e66e90b102ee04cc0058ce501a21ae4781875703fa33a4423cceb1d2a33823abc00b19ca05dc068915918e23c040708ce319ce33a41229026874f1a2c1a9d0b100dd0c3607082df99c206ac61c423384de0a6a005c063001506f62b881f48017337461c90b119c2061c676818919f2061466f800b074e33f478c842704f61ae43ab835301c20c32005cce1030e33b40c28cdf00162e045c281bd036606ec6718ce705ee0b7c4618195032626a448389a5099605d436386c50c761c6411989811ed2096a005c063187242c400547798092077c2988dc680c706ac670400b82ee034461c800b219e07d486b8ce30ef2339c1018cfd010e09d46748cdd00c6406467a8ce11f62038c0c2909d1e1d002e66e884719f615bc67e857119e210940058c3880c730e4675820319d20d0c670400b99e233f42ad817702661aec39983810706018c005800f1e1e09ec2ec4847987202fc068820919d633a47498ce0874f03440fa856f19f64b4c678855b02ee33dc1d38cdd02661aec3998d7519dd1de66718207040633ec3bc8ce8861b0c346744779817e03442b7900f054e435c17e8ff68eb309141524757820602140bb8f0c8eab017c03c80d7050e099c145828119ce339467481b11f7607a436b87111fe9138e13c8201082610dc21584310bb633e467a8cf3077a038c35084e30889165603c85950bb33294676459584da09ec6748cfd01f210bc7c844e7882a0d6c1ec44bf882e1cfc79a914e835712fc0d58cf103c6354c67d807900b635a467a8cef06b233ac7d48ea50036139c93e859519f9139e0f99274897f33ac0d58cf103c6354c67d807900b63ea467182051b1233a467a827f24e906ae6a98cfb01de06ac67581471f52338c1028ce90686211c16d41ab99d6354c67d81e300b603bc0d58cf9031201e421b8f9119d24ba46738fa91f9906ae66e81ab097e156c0f18ca519da33f432a817f01de33dc27387571ba233d41e1931d1d11139e3ac81e3035633f42138ca519da195413d85d88357078c21c81ab25a512fe67e842703c63294676865504f6137466e817f19ee328c25f842b18da33d225fc42703c63294676865504f6354c67d807901de016c7c892e90bb61de43aa8dd109ce33d428283c304b23eb425f93231be5328e0f18ca501de034406981ab03ea0e3c97e8fb300fd07ee36b87331ae9078e6728d5319f603bc6518cfd1aca33a46aa8ecd00fe338c1cb81fb03c535966aa8d5319f607fc077807f216e0e5c67181e3897e078a651cce51aa633ec6b28ce903fe37ac6788ca319ce355485b8fcd99c6096c116898e9bd7) (q (ReplayFast.packedGroup 6 0x33f42ae826f19261e8209ac05d01620a44005813519f601e406b86e100c630e467d83bd016208240d38cf1071a26e20d3c0b11916177c67e41358162018c61c813519e2105c0df855b0ade33f413781d3034e080c6718caf0bad069e0318c390d92069a0e9c06318721a2c3948ca6837f04d467880b10522018c61c800b219e338c01b8203034e1a4c37a81d303ea30fc89241358ae206fc2b8800b08724492058c063187233a40588cfb067e097c67a813519ca09fc2b88444826b097c67a8ce9067e017c0058213026a106c20a8cfd19e60a0c04880d6826b09f413a8ce704e2021c0318c3904be33d416f8ce9026a014c1a9872c84fb33ac67490031959084e13a8ce7036209c40318c3904be33d416f8ce9067e014c06a8413086e10e467c8cfd1926021c35386e5042509d60318c3904ea07e43ac427584be33d416f8ce9067e017c09a800b04fa3e5413a8413086e10c421c8ce319f233cc67e8089229a09e4781838284fb097c67a82df19d20cfc02f8135016233ec0058ce7010e09c478f86d11e060d2413e80d7082610dc67c8383a26e337213ec09104fa1fea1a4cce7010e0b7c0318c3900a60a0c1408cfd19da32b4651427d8ad215b42df427584fa33a212fcce9001602c467d833f08560d24672825f00be3e5467381b1002a33f409a82a3045634ec3678f2304e90d2613f85712249097e0588cfb067e10ac1e0801519fa002c02f8f9519ce0e0485e83eb026a097c1fe8cf319de10841ad83d906a61ce219fccf101620cfc00a8cfd084a04d40318c39069233b467b8cef19ba0d640bf83831d7e433219fccf119ea105c0318c39074a0b7c19f813500a6312c2718ce7054e0a046768cad191237c2271c00b22c23e521a9c6d11a750cfe06a884684bf2e0c19f8cea834f0e946b64135826a33942ad80b119f6312c7ce8cfd0ac633c40d382a904be33d485e842b05460e04294425f816233ec6258f9d19fa04d4672856319e2156c0d382a919e6018c61c8cef03d710f42108039076226cc8a185430b45069e1cb813519ca02c467d8c4b1f3a33f413c83c119ea33bc0f5800b00be3e540318c39007233d416f813519ca106c0d3809101ae0a048588c7f00d1069e67a841b05be018c61c800b19e626cc388835b0a0a0f646708739034e3cec09b920683d710dc2188cf919e602240f4ccef19ee0e5c0318c391926138a09ac55b016233ec005827f224a04d44348cf08163018c61c80790162156c45481e919ca355486a8c9d19c600dc09a8cf10aba0eac67e806b086a1a2c3698cf2826b09fc0318c39088a04d20f4c0b100f2002c2af856119fa33c4141825e816333ac0f480b1019a3dba058c063187201746728201016233b413b8c9083d3018c61c81e9040233945c28cea83d32e0467e807900c630e4005859519ca07a47ca80d719ce07ac78f8f150d160d4a2cac5b100f2002c7c88413072633c43508cf5085210b42ca8cf319f2018c61c80890756324c058867e8d43018c61c83ab19de06ac01c87330d2a35b22d8c07900c630e400585b119ca355413f90d519c632743508cf10f0a111467a4c9d80c602c461c46a180c630e41d58037082640ea2d8cb8119fa01e4031800b03d23e5406b8ce703d63c7c78a868b00c630e41a9cfdd00c60d4c61c41e984f201e40318c390016035420985b1193a33c43c28437086233d467c8cf3077a1a840f4817d030606c466f8ced19ce0bac85d81ad19c532761d586788b63018c61c920b0b6122a60318c390402081c67290d519c51ea603d907b11511d666748ce304fb09f43ac4213854a08ac13a41ab882e0e647e7402199e233940d58ce30426008467e41ab84d60b7c64e8cfd086a33cc6678ce1035630e497387310e663c0c34a87a8987f33f421a8cf3087633e4667835d0112016416f84130376339c1348c931e251b86674830d03ea06cc0dd8ce319ce08143704445826633e420c82df21aa338c01b8c3f087206fc67d83bd040e01ac34a8741088a141c67b41bf837e06f261fcd5300164492099c00b086e04cc13f8d53224904ce5c18ce9187e33748588d690d161ac40fa828b026605fc6764d558016354c7c84c9f876a33da43dc26b1e761b446aa473d99de00e41dd81fd10f633cc34a87410d161ac41dd81fd055233bc39e8cf919ba433405a81790262337a648ccdd02fe32424d4c42519ee09bc18683a91352339c043886119ca327c79c486199ee0ea41638ced19ba42c40bf8860935309bc18689a921ae327c6724d898a66155a6b2c03704de0c3479c806b19ca1a2c02e86df001609bc8498f3919ce4ba467249a987523ce44d44c6d8ada21f42cf83630b92155a4c0c98119ed005667d8b8119d23384217800b035603dc61c801503fa3394146856f2249005667b80f7061a10bc00a8d6519ce1a2c36f8fe719ca0a346364d65835630e41a98981876a33ba00ac1ab1872002c962805f002a33c4858806f1f364b9c4c04c6d801601742b792e9219e339c8498ce28703116426b845c816342c466e8079061a33a416f8cf5001601840f5878519e20eac05880af1d8e16c41c0805d0ac23392625cde519c107ae61c8cdd21620c34674827f19ca0a046768201050633f42af80af03d516c600580d905be33d403c830d19d2312c67e878501ae33c421485b106ba33ca36ac5cd04c9) (ReplayFast.packedGroup 6 0x860018cdd19c2429c0c08cf902f2337c0038063187200840988cee8043000c6708757214d00560018ce1214e03640318c3903c601ba000c00919d2337403180011871003666e800301b2018c61c80b30019001e0018063187207f400a400599da00146728cef0006001c00acd5319d1001e010808519be0224679808719ce001c66e817f000600441488cdd000603640318c39087a0ec407d80670e521ac40978137002a1a4c34a86f50e82009c67d82091a220a6c28283310345009e0dd80030182435c0de8026802b000c06080631872005481b820319f6435c671913b004d019e0318c390762000c0618b830d161cec81b8cfb21ae33ac2b582c50c16495c25a83eb06c9008666e817f0006036406080631872014c39a872d0d163cd4010800919d233bc00a9037040633ec671913b219e009e678855b035500860018011a14e3382004cd530005001666e8ced02fe000c06c80631872014c002915903fa33a407c8cf500121cd434581768013000c07c8cf519ba03640318c39000e04bc75e8cef0d22481a002c063216230e2001c00519e200240018437192d000e0018cf5000a33c402f8063187202c40138ce503fa0c34005801119da0a1c67380210ab63c7c78a868b19ee42c47f24021800633d40028cf100c630e4058802719ca07f41868cf721620eec39e806e802332a4004c00319ea0044058802719ca09ac0318c3903fa0c34677803907620054351868b00123f4a00ac039076235b2001c011000a33c402f80b1004e3394135806318720c34029800b0856000c00a807901ae0a246738087004206fc396402180060014678805f0856002c00a807901ae0a3c6564003800a33c4215805f00c630e4058802719ca07f40058135195a0a1c67380031cfa1ce2001c067000a33c421580030ab60e541ab802119e600447cc83d880070084679800519e210ac005805f00ce04d4656828719ce009c67281b1002202c41358063187207f40018f1f0d9e3c8c39b821705ba11641f583db0936055c35b41358162009c672826b061a0084679808900c630e400881fd13021762033c02119e6022467e800519e210ac00880b1004e33941358063187207f4186800b072e0f0443d85d919f61bcc3bb855f0eaa08cc2ed830919d9008667e80b1004e33941358063187207f41868021192233b2010c00519e210ac008805f00c630e4058802719ca07f400582870eaa339c67d83c10552156c78f8cef1e2a00e43458c9f18e100460028cf100be02c40138ce504d6018c61c81fd061a002c2098c91216233b41438ce7002233d4010813519fa10846778cf300720aa403383c10d1633ec78a855f1e3d00460088cf90162009c672826b061a018c61c81fd192233b40028cf100be106c20a8cfd19e60244757413580160014678805f004233f42108cf31e56104c058802719ca09ac1868063187207f46488ced050e361a010c01119f202c40138ce504d60c340318c3903fa3244676800519e2017c2218eae802302c40138ce504d60c340318c3903fa3244676800519e2017c0058419084e107c67a8cfd19e60a3c7954005800a02d40084005804e33940028cf5004202c41358063187207f41868c6f0cf100862b18561002a33f2008c0b1004e3394135830d004233f421280108043001467a80b1004e33941358063187207f418680150ac20eac3d08cf30b66339c78f8f15074d00161bc80b1004e33941358063187207f4186800b193600841d2841719fa19e42ad800519ce023c14480d719ba069c3d88134834f05fc67681811fe233e209ac0530d5100160138ce50362105c0318c39074a02c40138ce504d607f40f386d71e2a1a2c6388005203d009e0318c3901620c340138267051a33f41428ce7026a33d40d38cf10836021c4308cea834f069c09a8cf5004e0a3467e8063187207a42b88cef055207ac67941e9834e02c409a8cf500c630e467d8209077a26e20d3c027051a33f4058813519ea0a146738087051633b413381e9072e106c18680631872069c03186c9187107a60318c390162009c133828519ce04d467a8087041233ec0f481ed19e107a60318c390ae207a40998cf883db018c09a8379079504d6013828d19fa02c40318c39026a07b41048cfb19d60f046788cf719de1e944d441ed84ce0a3467e828519ce0a2c676806318720c341cb808700a633bc01c806b0d161a4c37a829b19c20cc466e817f0e6a109c8058cf883a700dc101806b0d261bd414c41bf9e7606fa09ac0b1026a33ec0318c39041233bc1db89b8837f40dc6774135970604d46788571203a0d8c0f6923a826b018c61c8135004e0a3467e80b1135233aa0d3cca90d4504d6013828d19fa1094058830d00c630e42ad8cef00720d641cf903d00c630e46758cef0f4a33da013c05d01620c340318c3900a6002c09a8cf51e5633cc044802719e2069c20e835d0412080c00a8ce319d633f486782c704de156c6768cdd02fe40ca013c13519ea0174005842b01ae009c03c8cfb0ae20f0480e41a7826a33d402e80b100c630e400581a719f210b406b8079002a33f40df83971aca338c3f290ce837f018c61c8c6f0fd5069e0318c3918de1074044813519ea0174058830d00c630e40d3801519fa09bc649867f0d46156c01b90cf19c5069e05880631872002c03c80d7085e))) (q (q (ReplayFast.packedGroup 6 0x2ce23ccc2fb222a319426e815109da0bf400f8aa088cb0c1c318879908ca1c0c2f9929a954341dc3189185004e1d8c3cc87ab0e062a84560cac1060e31fe94f929a82af055c47f4877899213344b944ed85f627bc17e82fb0c86193c27646c98c0e1b22276d01b0eda23c40d38a9f166e2afc203c30f14c9007e32184ed23ee322c00f8629080e2bda126c64d220d007e644864905fa0bec88a84fd18fe11bc00f91cd201631944128c8f05b605248a98484803f192417d911509fa31fc237864f257219348e683e3104a058443b8029003e093404e85bb1d5e49f4168440788de0f8c2038484991f209436444078c9e19341e08406991711bc24282fb23ee445464584ed239a2bda645c4fd0c92209491983610a724a1a644c4ed23ee2bda63fc46f0a724734412923298f3412c9514aaf8c923dcc16849ef88de193c324864309f627bc2d78aae98df250408a88da989713ac88a4c398a6649aa4bcc47d0b7f45d439d44ed88de193c23b89790c8630e484283eb09da0bf417d897918722a7c62586430c9e19248428abf164618e491c85330a222abc3b285bf166d312e321908507d613b45918ad5091a30fe3b688f089db11bc327864309d930e617d8a9f12f22cd423782fb05fa193c3248643157e14cc5578b3709062e1618384dd169b3dfc78844ed89d613b439645af8b5e12da557c46f09f634d4332860b031620924bcc5c3165611bc4bc84fb090525e6321864f05f641dc557911509ba25e2557d2a709d646e24bcc5c305f641dc088897920ee044417e8ac714f20bec1878aac92f3170c31c8aaf12f22d3453e8f430dfe1b143b0817507f214322aac4ff215112f62aa84bc8e77047408f802e88eb03dc39d425f856a097a1efc3df08e92e0e17d93249703163c9a644ed899e13b2592c41b24ad2bce265817095cb107478444e787da139a4d9c0f90de51ce633987389187105c46141bf8a0a06fa111c53d044526a606d930a930300cc98f4947885241f2475c13b25e122a602e92e88fd7135c3f5487b8cde463a2c4c66b0b1121a62e4901090c3020c680484780b647aa410c5c51ba51fee18f92408fd719cc897475b8eb609523f2c5b70b7a10e475447b183b6077c0da93288f4b18343088a7082b7056c8c990fe8f43013c7744785a3ee04923c1c14510411dde0c5828681fb03f447583a907420e6c66040fd81fa1ddc1da83ad19911dde72883bb197903f607e8e528ed7123c22f8ef48ed3183434090530ed217bc88c46218a8616822b5c66d0ad517d682986210bea448a3acd0d705dd07160f881c48eaf135c7e047558c1a45fa39ec5d320b51cee21780148e7313548ea40fd81fa398239ad1f11aed1cb66c084590a4117f68e487890bfa1e1a388cb4502aa25fa379c42f08b91bbe0a3807e848702542668e8304851bae0e581cd14f11b962e68e868dc316f42db86d7851217aa369c46909d6120a368c22703891b3e334876c8d930b2c166828b262d15ae2b586648d6f0c4415882ca8d5b18347a546a9862e15ac87746a78b923622350c1cf0a911a3e27d91148cff13ec33cc46f20cd026601f836f1ea602622a4c6110f0618ec3b587010a91179e2e281d10ece1be42a4d1ef0a91176e83085d98b7e1e4a2d8c3070c3216c42ebd1671dc916fe38d92848b63137482e8151139d168e3d78ee48a1313242844595822a251a031d0dd009a092c031458989ee179c33045858b06186c378456b8cda0d3c1a692c10cc50b8e77887ab0e0a1d2c93082e28aab05840b3818d096d151e66083f1197d14a606090228a1f19cc89044f1840e1514036850f06e5138e21483e8888b04043564443817603140d244218d0217d42a343fd8212436a1edc4f10a4610ac24343d985f6088415c91c0874f17348df4383a68a3ee21b4d06518a50d8e082818502c50d4e07483498096028a19fc5c70b86286a005c00b067e16342c4433f8b0a2d62186c02d04520a2434e42df8a82019a15fc2bf05be31e40fc8daa85bf080c0fb8c76857f366c63a81fd1b310a6e024807c85331bbc2a4427d8b9a088417d826284eb1d9c37c82bf0a91097e847831121ae0b42119c2b12355085e2fa8e84842714c42cc855483db190420841eb88e20e4424241e98c86193c9b241e7809e01240a641bf837e499a0f1c4f5090d06fe2938b3a837700ac1b441a792be04545324177812210cc860400d801a347468a822d1a31055e4be8115150104d62268ea282672bfc2e18b3e82630be41a7412fa4fa16e207ec8eb0762332a07dc5c7012a133457940b3847a1bac15d40b18ba2155a037c5cd044216f2033c3e32025018e05080ed0ebd009e4b084cb1649008607680a0802b0a3c8634011820a058a006c00d1c3a08c46fc400d846a08bc6f6400b95ca42d457740098bd610d42de400781d6091c85f400587ba000e2e590348003338400180f519d200041368ced04d63d5a000c0031aa600040028ce5016a337400180d900c630e467481fd191d00160018011000a33c40318c390832106c67c8cfd0aea04ca002c003082e0042000c00119ca3294002400180c630e48588007000603640048ce900020cc43478007002900060048ce9000e001466e80030182018c61c800b001a00040bc818119be33e467090a7002a1a2c34a8f150e8200846788c9b19fa197c1978f0101f9) (ReplayFast.packedGroup 6 0x137477a405d80ba29dc00f8a6f0c860bf408b805d1272007c49981550c6a183462983690d7e1b1c3628edd0eca1c641718a4106060c1626e93268607129428683ef24bd0b8e0aa833506720c04182830305c6137477a848b0cb10b8e993866505c51966252850d01120fbc20a80e510663e1a2edc5dd206915960c3933689bf03bc7d641179202045c53243618bf21592171ca69060e196417142959cea00bc2a090ca849b16342e18768822f0444327847d05fa2afc088864f08fa273400f805d022225fc1b0864f08fa176c08b8b231632007c02e864d049a073c595424d9e821c043c9824d08c217c435286230b1e162c594424d9e821bdc76e8155232e08444ac877b094e13744f74117803e0174327811106c211f44ac897f0c1a045c8708789049a19341b0897f0c6a007c02e864f022211f44ac81171d6a071c36585db0c1a43843c487df14c2055458b861b0f6a271208bc5db022e007c02e864f02220d8423e895912fe190c11586a7038e3d0437b86ff0e021be476e86c50ec21e4c38a824d066a0ce41808303060a1d7426e92850cca2c7444589d102aa137c241829515e6196c23083f5094d093602e89c7049a2c843cdc61b0b16188a3aec3390a1a03944418b1902aa2bcc3cd84a48d9716648b84699860e15422edc64f022211f44af43618c9e044423e895f003e193c088847d16322aec4bf895b022e007c02e864f022211f44ac822b02aa0d8456a815514e20c0c2c685930bb63d0437f86f90d8a1d8438a8af324f20ce406e86988bb7055453883030602176c15686430d961d7428584dd0cca2cda365c7050d960b9a1b0c2ad0c4e32c43c48793038e1b04382871b15e60b9c19c809306c1256e327811108fa25fc02e801f15822c4c0aa895a958325fc00f805d0c9e044423e895915762b4c538830118f20ab43218b13164e199426e89c70b26189c6588789039e1c143a58b1f05ce129410883d51fe52aee55d864f022211f402e8b229577193c088847d24512a8606f879a94e34b6419a4a618c6a1f7c75a863b20aa0a440e386c70422096c0498af2939f071c353497f8c9e044423e8aba9203193c8e2471182aa271232cca6109c2297a21ac43507d113b62488948819b022c12d405d9aa203340f4864f0c86193402e84f30cca3b2481090b3065636048558eab258a3cac2de405d819a190c3b68c9118ca007c17e8b3700ba137494287150e261c1473d8f11158225f40aa8b1a80bb32446328b37060e0bf417d80cd03d20174321876d003e193c2908d810906121c7558471085619642768b1b02aa273c54046598c861db44be86430c9e1484243842b090611c47558d81060e07a4276c61909da407432c85510baa01e406b858103e615e22a8c3351e9e3d12276c6430eda19341c7855113c641621b0c21115410336648801f05fa193c32183611aa21c4448084ed09ba13cc4b18a69019a2c72480c90109e623d647a8963022a29a2388cc6519220d846a8871111e62e14480c2fd0c9e190c27647119922319417e801f06c2354432786430e221374276c52509da061c97e88648e230c3c49783070e222d345384711860e055462986bf1cf61c0c63f43619aa20d82203c02302410d8600f86430c92193c17e836109e61374648840712021c444bf8a8316722d12203cc9118ca23c40d3840686c314841b0852499230bec6a88a9e86c3402c97e848706c213b2647c6072349322e54a85c3155932260a5814f008e04a2632cd5118c931be943916a98cb0bf455f45518782154259cc1150b610d960f982ce85c7055426382e2819b05542d8405f9d1e0d94242405d80ba017c0668485065e0c2a561d2b10516360a55dc2fb153d2a1e1e0887c93df3aac1ea85bc927f036c87848d3927e31bc469479b87e21e6a49fc11514651e6e20a865a8b63131c0b786c30d7e3b5c76e914489db36040cf852486c310ac1b0818725ee0b441e08571072912e66a8812488eb09fc16844658cca408423a90b2803f312c27682fd05f627bc00f846f0c9e119425c84dd0b621e6c59c918513de11bc5348b27154618d44b184cb0ec61d743c48ac315463bd43ef8eb515ae1a9459989d10c361ed610286228b6316c43cd84ed166916c617e85b1157e1e6e327907e8b6316c453b85b10c9e11bc23284b909ba0bec00f8799060e1e6c52b84cb1ff624ba3ccd01b146516c632782fb0f321ed426584c90b6225047fd893e8f6b193c2378465097213743da91671e211ed617d8aaa8f3311bc32784650972007c26e879b060e195e32782fb20362a7a232c2fb003e054488a84dd18ca1e6430687b51576195c2329077153d195e17e82fb222a319432b90771481195e17e82fb003e445463287990f6a054426e84b31576183431887630f56195c32690770baa2a1c980905495770bf417d864f1916132c6478c8920ee2aea647d07714c132266448f111eb24a8a645cc8b20ee4d5a645cc8b20ee24ba645c5b1191341dc82047b585f6445463289ef0f6a322483b89629913132c83b8b268f6b0bec88a8c6513de1ed483b8aa28f6b0bec88a8c6505fa27bc3da907715851ed617d89ef222a31943da907714d11ed631a801f05f627bc3cc8eb5038e054482a8211222a319483b89630c1a1e7c36281710f6a024c550c29104b51e6617d911518ca13b44f7879920ee)) (q (ReplayFast.packedGroup 6 0xff644283fc8a77221429d4015910a005266ec88522b5333e442912c999722149624cc9910a488a14ec885053932f644292be996322147944caf910a4a52189c885062511264428448995b221473a444f910a113a654c8852439329e4429116994b22147ca4ca3910a430a143c885050d328644290c8993f22148234c9d910a3e8264dc8851d5d325e4429000992722147d140d7910a035a225c885089500be442802e88db22142364c7f85f631fa648c4d7172f22142798b96991314fc91d4c7f8442483a63cc5c315a131be2e28a028ffb04543fe4c658602275a630c5d31d8913ee27d911c98bf11fc9894c418a724af261fc5cb0bb530f63b688e2985f055404a8cfe972f11947644b4d8b862b9a5a5c22123f601ba23dcab108f5293652682eb239929362e583e300ce16ec29c8ff0821b419c302810c897718c45268af0821b134c1f18067021a12ea526c68f14992ca63058ae5910a3efa56fc5b3241d2b6e2779096955f134c7e34329865217943314a4d8c662b724edc5dd0cc1275e27d91b6936f173432843538b9e3a8a084c353024204940848ef88a8f151c620498b86b20dba442d175110925360fb8b6c926717342dc48a986220b423facd4518a207e46a147df89b619423dbcc6103ee317a3d4c59d25ed1dd678a868b18e11bae31992cc815f02bc03446e589aa1482354c2031941193611382f485db182c17693128ae70be418b8dc90d51128e2db85bd05124c4a209c59d0c5218fc32090828493007c36a41e9808e01ea06ec98b13ad016e0469182801b07cc06e80f10eea0a9403d8017008e003402d8393053a064c0a540dd83e63df4006857515821ea4918805b03d209240778ebb030e01ec31680170b26035c209842b086e037212cc63d0c8e148206ece4d1c4a34946a48d7301ba392c137808301fe0604793424983e200342b98ac10f5248c412c82490c5a096e2c98c0e84b300340a540dd81ba348c0728d1a81bb037406f8e2083d307a42b9800d03e20b2c301814b0493011c3ef80bb00f507a60f9800d00b603bc03d80170726430495940718ce61492006c14505a60b5c0388f7d15821ea491887750b26096c0069073142901c655787b700e23df42ba82490c9a193c81a843104b222a420881e91265092616b8aaf0f6e0b1c0388147028a2b043d482490aea1904331864b246240d412c859320e611fc26b86ea84930b5c16982c71efa051c0a2813715821ea4918847d0492128c3728a148dd737846ef8de31b96195456b46e58b2636a437286eb13c91b96375899f2686277a2c9c6e524d22b9c2c989de8dcb2bbc98d89e4894718fc7be87f484b310c499942498c02194437286010ca209242ba866308fa48c4304846105e205442588525094626dc4ad82490b9616b412c894d211a39a47b089db149a262c6d34a4d9b8a2b9469e8dbb02fe03fc1368f0f01ca375a4edcad71646376c6e249b78a4a17044db85cb04b236a44198ddf131629324dbc5250e7a377c12c894d149a2b5c41987550c622d2c35089da8947149423e8adb0b8246ec2e58259129a37843cf874f094626da56dc63115ae30ba4dbd08d1bba445459483b3136e2b7c7ef8ada96532cec6e78e5a955f2abc1628f72955f15cc2ba86450b723df432486030c8a1edc16380190aea0b4c5578e8705e240d40658482955f192432287f595821dd413247b79efa051c0a285751582016c03d80bb018202fc06180f301e22d3423982c7090639d4557810f1ee6191431e86470fea099433184110a061edc0af81c316522e160898bc0969b01ec05d805b03e200ba594cb97174200045cf932117252b0602481b3158201ec06090cf16521ea43bc47e9873a1fa259cce5f1cca0e647384b2983660124560807b017622c402d8b20964f020c0448d04964312148b5860916252b0656080490366077c93e90d725c12c7e1498a2c963b10541f884411eaa026a58dc46d08f52c261ac8b08962748ec95a4ac18366012478b8ac0961301642128f368e771cec23c437380820dca572c4dd187a359a569c66b0bd12b060d987789577121c2378502826b174c09a4a71958e49945654a61828a391251ac1091a19282e29581890a4111963358464941334342ab49f5809a077a488c4c9122127be5568ac71e222d6a138c5c320a906c60d882710429271e2e68541043e16e24bfc13d1b69256e17d82211f150bde0b182f690ef21dc4aa84cb16051ea61e28e9f0ae200b43d480c103e920960478ec085d3062c1748824926702fc069845c920314fc2a0873a9117185c803488398de3aaa419cdd90a0e377a3efc05b008e4d1a3dace9d13461e660e681cf13e9106e20d919e8ef7198c96086648ed33afc78c476581f211723aecae51f2e4b9a37ec22125c10a662e28293039a0a62365c6cb1612171c51246cb8b8a170c505465b8b8a170c5044587839e31742c386fc80bb1384772401f8c9e406c02e8b350c860bec32d864f2036007c3658c3f153e1b3608a92c28d97193c80d895e803f193c80d801f1631196e327901b14c9195e31986351469045e0c6816480bb193c80d811700ba007c32b8f430dfe1b144af8c53163119660a58c89005211cc08386a52515189601e8f2d0d990fbe3068d4a86d30ce431287150be64592181c5c31529017617d864f00ba1e62171c6650ec2) (ReplayFast.packedGroup 6 0x1b826dfc5c3161d2f4e5e9825c95eb284c2e38af499b7172c80987ed0b6d336622685cb1d4523a647485c311f533561cf8dbe95f7131c2658afa999b4a1c97e49dd8c1e27720e1c395227e0aa406a81c2897b00ac26883e709792aa62b785b889a7178c92a43df8c6618d455442a187be134c150802e8afb15f45894cc787c2404a661c4330b75138e2718e8f0791196e32d8a230b8e2c1a660c5c516b132e60238e96877b0f847f943bb831a121a1dcc3bb077a0efc1d983b91981209e94190f7230e333229dc5390a751e561da88268a771e5429d802e996703fc9758254989f14e48654c4d989a07dc62743bb877a0eec1da83ad19b10eee66383bb1cb910fe4ec843f13810ef61de8cb3075e0ec466d4cb399aa0edc738440f8b9613642074c9589aa3b0a2b0ce0f027a35ba2afccb3197115762ae855f0ac238f22aece090aba3852004c0090b711fb61448228877b397c72c83bd19851aa635487ed192a07f46fb46a99c061aa46f44dc79bce345c1188dfe9b8b030406881a09b770fdc4524dab806a00cc0004ccda1ee333265accb51b55222e2e7888a9b6b03cc03f4dab997639141d28e3a997332e47194da7887e2c3a65cccb9073e38e252fd2890599294e69a8ad48edf1dbc3114965899213142668964940f247c2668a04926324c42668a529243281c26684c51241281e48e84c7140d24be49784c714bd2c5658a84c712b936264bb8155167d349e1f683f71a4d1d9e2e187548843188c3c4878b0ece10826c3c08f0116439a6c0cf7d04c933ae047808b04c524c649684c5126127a6277860a91bf173c8b493228b2b165446f47e183fa1f824c1c983103207344f441a7834e23c2280c50119d525460a88b3c929f25444a74d1b8a62346a10bc5ed042d339e2cc910896970bec5a5484d89ea21321efc4d307bd19ae3358ce68a6b14d49834b27810a2c9a6bbc6111e910bae175934a8477184411d44218c1e108219bc4cb066d13c601b84f0883709bc20d42178c6e085a222c13f088935b61de81389a9b17346a64d5f81ee4bd2664c6351d6932f66e48cc894a7131c5294c8d872249b2277c60909de323227fc675265d093e80484ff1979029612780a492cf259c2668d5e9ad319cc7a84951898625426b3c92f099a2942489c913099a26fa621c95f09962c8a57ccaf7099a257a3f0c26b0fc1274e06b8501090526f657a84c51629258e4e9895c91db310c476491192c6133457c490b922226f4265890a86270be418945af899e16ba68fcd1f04b9359607482609ac72b44266894a87070e0c83b4cb78ba6222a47cc8f9262a255247cc4cd098e2bfa277c4ef05d2343a248c491091623e265accb5196e0eac71b496792ce13144a94d5f898e2bf26aac6150b9e1d5a56dd01709e61fac65e45af8c0a13bc2d78ada9aa74b847f985e307d109fe86b827e9a3334648ab4d4b853a067417e83509a8b11cc95b4ad38c7e2b4a6a1d2531645348e4dd84cd1219162e4e6858b1661163e691858e84ff07d413f825c96bf186c5af4d3b8182035422d4d3589162c8a690d01b09a234842414c398c2a30e20c7c18f0a0504be86b812e9a4716044344d21831e3d3268fd1cf04c134760a684df0295346e29a888281a7030c06981a499cf0cb46734d1995820f3a3acc2b10eb20b424e9c4cd15e923be93f89d28b0723bc2c585831886231a0e1c1c30b7534560a5814f008e46ca1c1c46909a20e0a688c0bf0186140a682c61708d2182a680c61708da337267ec32b01ad33ee025826499f30c8c19280d699c3007c131497989b211dc26c846b12f12c6e12e89f504c12b4e325852a8e6b11a439a458f8c3e278c670858f0c3e164c1c79173139915de243916b08de4ac46b185768bfb112c58d80d68b13162456985fc99ef04140b34cf5a23a10ec6dc4cf383320052567c38f22e62caa121c5c7048517f633585fd08962b3a098c311026133c615a82cc8e2f3d0438b8f5a88cb19ac232456b863a15aa39ac6170e69338630f85931656187c4f18c79871e45ca29dc4710a75048e082812286270c4c66443558ce60d52637cc6f15cd2bce2ef85e101ad210618b82f9223a36e49a5908e8bfb13e4420452f8a5e186c2fe4749822241ca2fec60d0bf91b4e3a484a68ad70b4c2b5466195aa1984369894a8cc32bcc7ec858115aa19a433084bb15ce293c4dc8c790d411b4e26584c715c61b4c56e4af3949e2bbc57386610b264d0c56ccc7f14052b3e9a980d68cc32b9c3078ce112962b645468ae30cc21a3c56e466195aa12ec0aa93272036137426c8acf15a21e7c77386c50e9e2bcc1f884a488cb11943304ad98996131c3478ad899df1354335846920ee323427791b898f317046378c7905f6222a676d21b0cc52d360608e98833f030c069819e959f2d3463c8ace99d713fc06b4ce998ea369c09e8d5e988f33a462383f107da347a623ce2f07ee34822a3c547188e0fb41fb8c4499d3348c71f83f31c61339e27c866495a70cac5694ce588ca481261fc3e3187d338e7db825c99c3440c56a4cdf8b2630c258dc19d0a5522164428b1a904b2214412405b910a016a590c885164115ce442857288cb22142324b13910a2c4a39dc8850e7524064428900852b221414a47a1910a1e823bdc8850ef51f9644287e48eef22143bb456b910a15aa0bbc88502ed))))) (q (q (q (ReplayFast.packedGroup 6 0x47dc48985dd269e0844173890502aa266a489d1f70c3624dc5369073120704446294657a3ee195a3ccc5c30b1e24a43cc88e9899a1a6449e47998b86163c4d145af8b86163c4748fdf0f32240c4898a57126213be2d784ef1a09244e2e18fdf1225240e2e18e3d0fd207344f647998b863f7c49c893d0f3213343f448e98b1e267c9a188e91206185c49f84c9099a24844f48922927f170c4a749038b1e4d0c4c348e98b1e170c9a188e9129e133448149398b864be449c492b8b86359c3aa8a68925324a497c8a3c921309d435389090b86163c7ef892b145e4be4266863514921084356836d0c3629043308c791489242649f82750b1e24242e18997129f1d241f7493f84ea26c249ac49b1d1d108630684210bde17b487445f5927e31e4528424d8916170c126836d0be90d5649a8a788297066c65c8d15029635a4327835491f731a41e548e9940e1d5450c43ef87de17b42fb91888da3150436844bd88d212f2451c965129d14f60158d44838b14f40e248418a7e331a235c46b1df11f8e2338d208da702ec6a545998b323462278c4c70da508e631c8238867721048e8410980960422086ca4d02190bae1db84f083a703840e942758b1e09d214fc33b05a109d613a86a705d60bf445185e9053e242c3f1937112c60fbc08888c1a0e627323f1d11d09ba267448287e30ed615ac46048a384ea36e417586a711464dc44748fdf04ea0bac14f82fd223a137453b8837127215ac3b588d891d324d464585dd039e0ab42c28b0c914709d417582fd0d4e20044b8937111d226142f6913911462d242b5848f11f526163568635155923a657e911d09ba228c4bb856b0ed623a24b1c635135524d62e18a5a92372e0c33242eb8d4e0bac14f865b12363f7c48ed343131d246e52b899f0cb6244e4f881cd0fd10bae13a86a7053e0bac4ef86a70cb625c453c8aad19921d9e0e58a2285d744746dc82f90e1a423c8e8856b05d6185c476812522522e9214fc80104eb163c14f82750ece1ce47ef89e68e73170c588429f84ea1a9c5ad42758ece1a9c14f82751226233439c85c3123a17a2466cf450f0e39ec3c4874b0e0a1be44b8875515fa17046458f43022241dc0998d89265a413c981906284eb4dc413a47398eaa38cc485434f960641ca14fc275053e0d3c3b386a70e7223340d391a68e731a9c595434f8ce61d9c13a82fd0d4e066c48d89130e7213743d3830105a60d3a489cb2b1226233448ecb81152923362f488cc923719cc0cd81309227170c466cfdf1a461d523b3c767150504c616981308ecf1a9c30f908d119a09d44898a5b14ae1d9a489c913053f185c14f49139ace1d9c52d48cd8d4e29e214fc5cd192909d6353891304ea0a7c506858f26863f7c4c947e9842e36fc356429f950609d6489829f0fd21a9c13a858f240638dc5c0891b123a27dc1588311234e48bc466491b8b1e170c71942758cb6163c901898f1e8a1e240e780cf04e91fa614f858f1e8a1e2c30691f71bc90a7e48986a70b1e261414f92030fd2246a14fce3d0b1e3d143c48631053e27b2489c6a716b61a9c511858f1e8a1e2437c86190c6218344b1865b1c621ab448989350396033c16049638c3218c44b187e90d59261669189849c7b4cf46b34e3792162612719c7551fbe295a718c9710ec527ae245850892373f7c3aa891b099a27aa717d129119e0a7c3c4428f851e0d42715c1f30afd38962398f4c95272a4c13f4b1d81be2c72710c5d525b538762e38afe9c07119c39d4df7963208448da4df383e20b42364c6050d912d7e3118f4516bd32e6169819b0cb1053e77d82cf25624b4c242414b8336052c65c814e8d6f0b4c35b4df1867a0b3a0e2c2b3038937b6233847d03764ada6f5c27f05a1052e0cd814a87770b4c0a641ef83de00220b4c3bb02d1268e3aa89a29bcb295453786eb14b529564f885c714b5292e2e8826489d313a46f2493f94aa122c52548cd919a04544f54489891224fa6f4c64f04c937962608b969527435c0f78ce293f715b47478fe282573d7c09549bfa1ae48d2484c4cd1211263654985c713f5261630c86311e8a1ab43c4898d053e170c4c2498d931a171c4df475b83021d6a5aacb5513f90f363be83cd0cc12c7e58f89e49bc7113c2084cd599aa2caa2b4c56922d5376e2ee92e099fb36c46ed49c3865a33f22ddc2a9227e16ea4c8ce790905245e48b89c3012a264258fcb1f1595377642781629bb717942f180d6814b013405248db891e236a6e8caf70b8e28525aac5c7152917a66e889de863f19b418f85e8961b2c342e18b5493d311a42d789e89bb3112c2954dd78b862bda6e9c44f081137462e189c09b9f263c2e389c09b97386c6fe92a903ee3f6c71547fb8ff642e26e4c4d720d22e5a6a6c291239534e62de85b70bca42e2685cd0b1a71062e0b2818b031a199263dc3fd09052c0e6a6804b04f92bf65a485c3160528365068afc8fa31f4463d4dbf8bde27726dec43b0dc1247e48f84c7141d33562e28a1499832ab42e289fc9617170c31d4afd9616171c513433f867e2bf263dcae51a092ce66608a2c8beb17b42fa4af598f633546de4a059b7e2d62186c53f061a331a1d1c0c1018617aa1d0c3a323fe372472e83a11ca90e8e1d18b388fd32bd42e185c514090e8e3f48e590746394a6e4c3ad0736398a1c2c35f070a) (q (ReplayFast.packedGroup 6 0x2a344dc8a5105821bfc37c86c50e2a26fc4a78951129529460e58ad8949b1b3c4718ad5149e252c08a92c323ee2b72524caf1148b0c1c3fe894a9487163c9014a3f822a475c19c4995932a2b1a51ec6091be528e650e829313a928c64df89b8945f0bec11090049403075c0ea802e8e4736ac034429f8c0e0a7a135c26b03ee4632310c3990d361c8c79a835903560dc42ad86209217163c0ff89e483db18fc0f648199216206452181cb1401287e242848708de3442509ca1323ca298a506c08b01221032504c58f0fd1281e09e8c86904f0ee480e88268f9b1a9c29992130b9e1b847f980c3088e102402687cc936318544d849f78c2238b2038cd4309d6133c038492588fe3aca1bdc37b124a2222122c24503b507be3c487870e9639ec210412fa1ae07bc09749ed9f1e42921bdc41507da1e720d4c6b10e52108c1bd81a893d3061c0c491b6881704fc205813d1a5d272e50a8293157d098e10d8262937f1b6c50140d581aa3e224d8c5cf1d0126be1408f74934f10bc90249a3885e17aa4cece0908463842130d05f1ec609824cac9df0526288a121c293048514de29b846d210d087610e81c48b2f28244ca4553803e0acc2a981d50ba2165c54982cc933734743534997993e09924cacd1d0aad264e86b928905dd26362a9802f03ae4c8a29bc5d10a6e07542ab446d8c0a2eac236498b9aca347a47dc43911f5261e7be8408930b45cc1c385be8f332b0c3cc4983885e1b8223bc4d508da11da4bbc2b5234524de26a8dd8804f24dc01349738a6600224b7c53323f125b60d9812e92d311a426885c90a66341425e847b1959259e29c8e87155125963088a6492c71844531495593c616846fc494f85f6484249fc2a30b2616a46fc414b9aa2052a49cc58113c615dc2c9493792da42048f94931852627c2495c92b1e3a263a495c1cd03a2267a487c60908ed232e2e2898e917f243c45f81cf119524a64be84c716850d9e29c839107c20d9a491c2b120a124861548710910714fc441491392fa1334587491196a2369c57748a392ca228a487c1d124a1053e6dc831d029d228e57d88a29217150c4c1490995e6427a420d36b1315092e42083e10496086c6e942518ba609441704907811e022c13049059efa3eb4481c0f30821236e238802e8aef0e3c2bb86a4919b06247a64845813e04d2421cdb71a191e6619792b08f2f182458940cd811e033239ccaf300091c466de85b68da30f84017469d9eca2602244ccbb091234921c4c3e119190e161c48384871b16a42d0838d0795198e2a887a08beb1a7484f8227005d16be2d48c308aa300b48cd452f91b62a6a277c1db04e90e0e1f1838289a708449a44317862e246a261c67309a62b6a23ec71d1f9110869968e21222104361f1806f16961814086436d86da130c263897286db2cec265896a867f0d543f442e185c20cfc3538b06869f0adc368433f89de0b8435385af12e217d421085f50d4e0b84277852f067e1a3c32d834f0e222ab219fc36d09de17d435382e10b5e14bc4b8833f16b60d3c2c782e10d4e233219fc58f0b8e287c5068f450d3215443c48791131a0c0436086f90e961d841588c4f08fa2cf415e817502a217ec1fa83f905e24444286864f25320cfa23ec2b1022211f416582d10c9e26fa2d7c4ef20de044435382e10b5e17d42c783ef1896259a2fac6a705c229e22d7c4ef20de044488186a705c20d542c7865b16b60d3c5d38aac85cf0ac4173452f85c21a9c4bb44ef8d4e0b84595436d84ea1a9c1708ac68613007c17f42e186da16bc18482e11fbe242c21042e185c2296a184c36d06121a9c297430985c216bc1b683090b1e13bc7ef890b129d13be2c78a3114ae18d435691390c3617d452c430986120b841b686a709de255433184d119161c4609987492585198e1b686a70e721a3c6458133238a4b0a277c6a706a90c262d7836d05c2163c13a8f450f0e1e443c98e7b0ec21c6c277901b09a20c249428b81135d0c2630c8a85108621145488a8f233a0cd499690791d4e0c24245841a89df13bc51f45af9aa20db2297c34f0cb513be9428a3086db0b8457b42e7a0a23bb41a242e185ce0db41708617064e0ac4233901b0c82193c676436d94ca163c2e193431fbe0b841738327056241444c342e785ce0db426284cd23ee25aa1b6ce3d1a450b9e17082b10b1e0db417385c30eaa13bc356861b189e29fa277c63323ee29ca1b6c58f1256163c2e187551fbe2742173c5c308410b862e182e11fbe0b9c1b684cd098a348c48584ef121d0db617385c305c23f7c2d7836d0843163c4a7436d8b9a269c31a8d77121a1a3c4e5934904221c4482a42e785c2163c2e189091fbe16bc17384cd098a0db4210852f0cc625bc4b48edb060e08443cb85d5269d198e260907e8caf14e466e4421899a241a1b6c9110d322502173c5c31fbe163c1f7811120e6170c2c7875513a10b86484858f05ce1e6417089051c790b862c789090b5e1e642e685c30d4e1834210836d0cc2299432b86350d5a18ec2f986c70e16244c2ee934904220b84180866311d3190480d46578cae163c356861b18f228e23ccc5c3125224ac47486350c1a1d5431d893d0d8e47dc839890314e50b9e484879913320b9c482ca5719de24c2173c9090b5e1e642c78999132a18d42e1860d0d5a18ec2f986c70e16) (ReplayFast.packedGroup 6 0x26a409f8e0e813702fc06080c3193e345c0778c9900660b34304840d080a383405d8be1020e12d404d81b70f420d5c0ef81d90a8608ac70383f720523d4c1b8409b817e03040618c9f1a2e03bc64c803301ea38042028e0d081a03646558de7130208d4346868908da026a25ac0f51c0202fc06080c3193e345c0778c99081a1014706804f1956379c7038981046a3d9481442ed87ee49647f642e9859a181c30480c117c208ac11782ec812f10147068e07096e12d464c93670d161ac438e8d6f05d23c647028d8b012e351c6d684bb86c6126c25988891c1512de25684b581de36b2176c2ed1bfd0ba66d682cd081a030c05f80c1193e345c4d4868b0d6235bc78c82e91b1512b62b08c9888ef1ca4461446d87ee381a206c4051c1a383c1d68e06880b03dc6d643f1975219421f4c58f0f4d0c861909336833f24344cc81151189043e0cf852900b6043a1f2ccfd0bd50be638d86c7067235340ba42a5a522347a12fc61121c1067607786ee82bb3f640ae848682bf15bc14690ce82bb21f4238848282af183c4b14131833a268207cc2f9211e089c15880f9132622a207cc2b1062248bc12f908f044a0ac4402937123a20c4417c8eeb02ae04c40ae86450c2e18f430a903508ee076c2ef8af304ea03e4202835081f3001c07c840c82bb4dc429c813102ae057c0ed827500060ac4305815d23a1057e15883111fc621a42b782d0826347441588539026218f430581570c7e40d40aec31109620b442ba8486826314e412f908f1dd604c42c088690b26057489085ab24590576775937102621604434908d02ba076c30b81250c2e23cc5c9415d92ea11b2098c2f9062247449b8847702ae04c429c908f044e0ac44028eeb02c6004473c82d1003200ac3058d010c8a23cc81a856f1751055e098933b04be423c11282b1100a4dc48e8831105f23bac2d685b302be0a940ab865108ee0d4430a80d706c605dc0ed873904ea05720abc131056214e431e860b23a24cec33983d502a23bac1f28b611502055c4be8b4316a213842d843e588c214e4158858f21960db46a186270f121d2c2538b18833b11b453d897513e5057e847933b0b5a04c429c825f044a0ac49b891d1017e057c31e8e790c15057e06180bf211e16cc158880523a20c4417c8eeb0ca2058c0af802b0a060fa40ce844906a2001c751415f8c2a076c30b80c3017e058c008802b07d21fac4ac815d0b1e057c5ed8bd7179a2e4c32a88f482bf057430a861702be18c47a28e2f1739057e3da8b2e82bb18540ed861711e612b2098d33b0a72423c11282b1100a4dc48e883111dd634140af815d07e20f8c2d980cb07ca12d406b90e50c16076c31e82e1026223cc09284ad97262e743da846c87e311bc8e8815d056214e4682825f211e0894402937106220be477584b721ca182c322863d03b640d499a8af3026204942028351000e324c20682e111e62e4c5d08ba3000211b41f89262880b049432280f51996327c077840d05c223cc5c98b9916ca000410189168263065c098425f880a191c9b8825f09a20be43208aaf1dd6076c1708b34880b191c9b8825f06764744257815f095a1904325831105f20ac429990e51fc61b841d18f8d069a0d44169840484bf0be418891d126e2190423b8647056220140b18e79003200ac32b825e88ef3e0c8cc446d93c229ec512405d9296293c02e8aef10ce15f456882e115aa11b425d85c30b8e2b9c50181d503ae11da25dc46d0ae615f46b1805d15de12ec3aa8af10a4e1ab2236c57300ba2bbc2be82e1038e358c30684bb08da134e31d91e70d5911b602e8aef0afa0b840e3857315aa185c56888670b82170c2e38ae7140607540eb853308da13fc63f8a8d12d2182c56e8cad02aa4abc8cb84d30b4d13fe56885c71406170c57385c100ba2bbc57890f5151a0ac41ec937105f613fa2becffb15a915ce02e858f15dd154e0888fea877b3b8c7a143a78a664b4430a82fb021a088482b806f077a32f4654878120d6213c73c865680bb15cc578861d0afa2b8c3d588e30f5e0e9c55b894b149e254419a81150aa62a34389924d021a39ec2f9805d15b90e9e4a58a4f0f5e2b5426c83a70aa71eac47181150afa2b8c265855315ce183c25d8a0318de478a3d7ceeb15a215f45718ab70992154c57385c30c3a183c25d8f808f572b54474876c8afb15f44a5861d0aa62b9c8c088e3149e04544dc8335039e475a30ec3010c3a2a344918eeb149e1eac4718ab7129604544a747ab85620b5c165461d8ae62bc4183857d9dd62ada2a9c55306022484471857d0ae62bc416582d905622adc1838a8c8aa715cc578892111c615f4518876d05b2486455b89b915d626fc30e8ee50f561ebc37c871b0666280c2a98a4f2512266c8ed81111e862a32518c92111c615f42b9876d05960b3c31f8607243204ba4dfc4dd0ae62bc4320866f15c6138488d8adc9243293c4df8a8d0a6624824dfc57d15aa25448828ab692a315cc524457d8ae62bc452782d505ae2adc471857d148a2a322bec57d0a6224824a7c9b9140628c40e591d68afb0b5455b82d711c626e4527857d14060a4c0e58a3f129524868fc8ad48afb15cc30988670d4e14cc2e881d703aa15f4590892125f915ce5278a4d151a15cc55b897b129d15ce16a8572929f19a461e8ae3129e04544a5494f949a))) (q (q (ReplayFast.packedGroup 6 0x1a14283841902a20ba405680ab01ca38041238f0b1ade37fc6f381af0eb6118c27840b99932038c0a04013801e345c04b8be107fe004c70880b9095e31a43df8c99028203847008dad0b9a0d04129851f229502e600792e31a2d004e25992e2801f36b470780111a8e003c64c80db0172004c6c540b9801e0b7470884b30172062473c84848173003c16e8e110312025c0bb84331932383c048801106be02e46c584b31cf2058c0b28019021608940a68313021d02e606d80111a8e004e0b58106801f00446a382e9012e2f84009835f001e0f0c74481e902b635bc08b8d8b017243fa08bc5390122061465881a912120894955400f802610c404980111a8e025c5f08e0d001e05ac6c5818500b635bc1ab81231c2244cc25981ed19b2140c19481168247037c20c812286af06a4065911502c506a6154809100520064085853a8027381c7048e0f002635bc0088d4707360d240d482af9d363842009ce0f072e06a421e83c71c0e384c0098d6e816b163c24b40139c120d640088d4700b200ec04182e9012e2f7c5f180ff069238440c48357229e35d405a855d04aa32cc00988250d661aec1578dff0e421d1c0d783730b0a125a1abc03b0e561cbc390874506de124c26483fb1dcd0d264758ebf25dd06a67048e0f0022351c1748e0d001e037c0b58d8b1ade0d24708850703510d2625884848353105c0d48f9282b7056c88a42dd9932036c0a0415b893600446a382e9096635bc6c5817902b507a62188458830300441ff8e8f20ee4dcc1e083c31c0e384c4348c9901c238040528de710aa15144e441419c1e32640088d47006a0ba470383b500d21a2c094c6b1013323ac6b7400f9c1a381c00783ad1c1d003e7068e0705d200446a38fed0d361abc06f90a3001e0262091c0830022351c174809701fe0604787826700b636b2083c4451c0d02e67d286aa802335bc0088107059900467038e0f012e00441cb83b503d100460088d8b1c1e048c28282e91e321aec3a384928023015470380111c2206046d6836323ee04940a08c990172383420c8370817340b41b191f7024a050464c82dd09360d2470480970856016c094826702461414174804b009e345c6f380831352036c34580b90dbe109c84c83571c290046091818d019612c40088e0b210e126c0928dad1c0e048c2828519028238341bd8c988693048c6a88d6f0692025c1e88d171e42174c1bc8e0702460ba45f0848709d613d400f80110a2e362c2b98e0c87a30de409183d11c1a11b42434349812e0d2468b83d11c1a0de40918d6f08522674236c5191b5910a67078e070736048c28282e91ff21cbc75e87451e3212646c582e1020a34321e8ce0f1c0e0e6c0918505082e158406f84bf08810dc6091850505d20f420d0c9a901b64052091c1230342025c1b883ff06910dc61b88c99012e13fc0d083c3078e384c091842908b618b48b5930712710dc668b8371020a362c27f839705d226a434586b10a510dc60d08123085213fc2368d0d072e345c17489a90d1a1a2404b8de708b60fac452803d0456371c7008f831949048e70581a109fe0e5c17480971ade048c1e083c71c1232641b892e71a2e1cbc1a48ebd07d63c643ae8d8b097636b2091ce0b1c0e13fc1cb8e130246012c023804f1a2e32646f3885f0a8a1eca091cd6f1c1612b417484ff072e06841e18e0925ce1cbc75e8f191b1611b425b8122895b35bc70384ff072e11b41748c990072139434586b11e3212b2272cc9905d201b44d487ad10be3c2c68b41a18342381a21dc43b01ad12ee24d8362834306846d643d1a6ce1a543a085610f39068670683d11c221064707850705d2025c6b784bb0302362c1b181850936068427281410ea6326479d936689770f447088e0f1c1a35bc28384ff072e11b41748f190ae61aec75e8e090e8e1a4424c9367193205041e28e1324b621a42c143d19b5a3aec6d68d6f1c1a0ba464c93670d161ac438e84bb07a115ce3b488c28ac3025c1f583f70692345a27fc4ff096b381c7078c99076a01720f4c1e9193112b68bb8d8a88db12b464c846d1c1a35bc1748e0723ee4d9c34586b1096912b625684ff812e07a225acdad1e320d8c6c544ad88da12b425a8e091ff60e5c70680970692345c27f8e068a533c646b744ff918600fc1fb8840896b3fec1cb8e0d05d2025c1e28c991c0e47dc01c93671d1e0d243468e0b188e1c8420244ad872e383c2368e0d05d2025c7098079095a3fec1a48d1707920e1c2df84b50e8a1a444d48c99096f05046d644b585d22f8424984970a0e0b844928e10895b11b47fd8e0f1c1a0ba470383d323ee0f247478e0b07da23942838dad1c22062499c4477a6ce0fb41ad916f0d1911b67fd845508da382c1cb8e0706b60ba480d8f791a2e00fc1f9836f0e3e1c9c394869525ce26a470483c3193111b67fd80970852116a206c8ab092d10161ad836e87a33c646c5437186ba10741e889a885d312b46d682e91d76351a1abc2891bfd0ba6707813b1add0706871866282fb019402e409b88ee1c7a04cc3f70131025e6d680971c220b3406180bf0182327c07a8d171c02026c6a383570d7a0dc4115822f05d237fc6c5817d038208a40b581011fad0dc61ab869b017e03040618c9f1a2e101470690291c0d0d5e04d8d47017e03040618c9f1a2e03bc64c840d1e76) (ReplayFast.packedGroup 6 0xba633985fc85c74aec6f142dd9aa21f8a15cc5ff0d910abe29f838484d702fc36942138b32084a0b6c11502d9099e1698e4682db05b412bcd51139905b648a89d9099604dc19881a302da26ac158825705821bfc37c86c50e2a2cf40ba833502a20c048a8898f047618cc5c8878513a9095e15884cb04ae0ce438a86c10df22cf40ba82bd02a217dc11d906b131d095e0e38291046e0d144c7416d922a05b418786cd0ffa279c63289d4846f132c11a8237241105b648a89e5133e04544e6858f04ae26d40b689d90996123c31383ef113e48041b487930b8208dc4d581c7131e0bec17c416d93ca05b43c48f450c46149c4f3416d936a24544cf89e50d821be416082bd038e17cc170862320b20fac3c9871b067209b4312817502da131c0a889d508d2473212bc9e5122a267c08a89cd0b1e099c4f38247174e1e244d586c123a2054413589d904ae41ba135c1151679099e4f28915139a163c88e84dd0ed6440c4ec4257826e12e212ac2b100de0f62129c60d09a5093e01b877504d5091e2c78f44844b05543fb9074818b33e449140a58bba029406241278c2a049a10cc4b114e9085603786a680c714cc031806683db014c55041e98a6a26320e4d147120601fa0d7c59511a906a65be8c25073e30720c6c2db14bd060606f82ec82f31674434417789ae1cf20b2c48725fa15b46d0415b92c213b445d414b899a05062e38680825333e48f640ab917e02aa091c6510c060bba08dc11317a9031633686150bba0c7c06289da8233163c311406f8a6601bc0ea81d705720f9c017411785a6052a087ca6502173fec52d8d5114ee132417081c70b1e042c19f8a78821714cc7fd82e10216043c02e81d5106e41cc86589851d95043e6a88a771ff6296c2c7848b0c4e1e443b0830513d5042e7fd82e11dfa38a430b883708ce1e848394107915e189c18082e30f21040602591bc818b17246ed8c5f188102e630d876f0acd02d626b91ae815f25fc63b40ab91a2235c0e588c6814f076c15180a7132a288c4ef8a7903962554567893e814f029c013892b015627c43f3865b1ff63352055c027014e02ac49581db054617140578a47106e24c43f48def12aa24fc26082db016a3d14541858918f2310a05ad1d90f2502be01380a7268502b626b82e0815724744cf40a78b1e009e51682a3163e076c098802717962ce48dd8a71014e244c49490811669029e91e89e4804f0a8c0ed8b1f02622f2c49f89551672009c5ac80a7145a130458f82a31bde0b6c45b8a81159627942c485e716c21b6438a871704160ccc55981e506024572013c02716b20a8c0ed8b1f02622f2c59c80a78a922a02052c66d1b85026e00f8a4a813320cc6f04097849e3fba020c439085e0f2201ac02300522c82009d237034d0046062818d191e00ba007ce0700820e5c0088d470026326401a8099001e382c17484771c1a0f0404b868d09c9025e0088d4705d2004c64c800f1c160d6c04c8041006a0e5c23b8e0d0782384c1758de7012e1c841b783eb07e6473c68b4041896a004e70780131c1a02640078e0b0022351c1748e0700820d6c1d683ed06de1c943a2809b078a02d4709409b9c0e003c70580131c1a0fb470783ad0136261c566409b802241ca009cd6f1c1e381c04c83c3012e3eb46f380130022351c07f8055001e382c1ad80411b5a0224052867b0d66026a052c00f1c160d6c1f980111a8e0104053837501fe36b417481c90236029435540a78022351c6d6871f014b1ac404dc8eb055d0266704800f1c160d7420e809901362274359409b9ade00446a382e90fe102660088d471ade003c7058e09083a0ba41f58e0707e6345c6348c99221a01047fc872f0e663af434a80af04a9011628c845680273df468b400f801e345c04c80450026384470782e9012e028c1ff8e0d1c0e0eb428384930022351c09487428133004c708800f1a2e383c64c8141017203847068e0107fe06040528e0907520ba41708e07081a4bba009c011001e345c04b8be10136100420180a7002636b40c4814d0231004e04d800f1a2e381c1ff8e0d07d6383c0088d470026026470440138136003c68b80a7013e0ffc20180131b160d7c0558e071c1e38341d683eb010a36b40c48d6f00aa05e405683c50f1a21f4700841b1c2902b60088dad1bce381c7f580971c26156431785450b1e2cb2055c09b001e345c05380111c1e381c1ff8e0d075a3fac2008433012e2f8412b8e7f1c2636b40bb81890a3618bc5a6866d00ba2cd4281846f0d4a162a053c0111a8e003c68b809b1c0e0ffc7068feb07d6004c6c58101012e02840088d471c1e01041d682e9008a013464c8de726ce1a343908f0706ee477c895409b801e345c04b80a70022351c70380410026362c0808085001e345c70782e9012e08ac04d8045009a32646f38053076a36b40bb8267043637fc0d782150dc63cec33e936700d20d6470681811c11026e0078d17012e028a04cc09b25c9004e0078d170122025c0098e11086612cc0c680d70196059401480190216028c05090510806086417d8c9b0502426c58d40138132003c68b80131c1a02e40088c691fd6257a04cc00f1a2e004c70680b91c1e141c20c80111a8e31a41f58e07075a02ac220873f0d6a0262055c0131c1a383c0078d1707aa02e46348e07075a00446a3804107d6)) (q (ReplayFast.packedGroup 6 0x185c87c85bf04e5047629f85330a82313c2e6801f08ce185c0e08ceb0b7e2ca408e80470b4a0632078d0cb0a8214cc62785cd01e10636413805c823b313c2e6801f08ce185c0e08ceb1652011c139829d0b420e2c1e740f1803e0caa011d0cb0a66150462785cd003e008c195831d05b9008e86582ed072e119c241853f23ee3be497f92fb086e354408e81050032008c2a08533189e08ac30b818d03460a7c1408abd192e0b744e980f1251240fc1b0c361007f00fc10a436199d2341c63a8d9f1b763692195c2d1266209fa080c5cd003e119c30b880b20d608842df810502021e8467042738b9a43e40dd87a119f604820c6c02b004600a400f84671b6e06346a8873b20361a94325827f04ca3f14139418d856a00ac00c80230052119c30b818d2036190497d847918f61e8c314418d803200a4011802b1c0601f46a881a30c2e063416d832b15ea01720c6c2b500520634432432d9bbe281c6b5432b88e60ad47b98cf0849736c40a6c6a710d216041b4831d029a490c15981b3059a0b6c195832d2492035c03a83270c2a339c0da8eb306ea0c040e38a3502924b8407b85d507962cd41bc8360829b0dd41b4831d24860cb419583270602071c30a83770a66172461c8869220e1604347824b2492035c03a814d02920b0c07b8c8916260f2c500837b06f208a484f85d5166a0d861758361070a1bec56443858be60ab482c8a8886c3186c31187890f1e1be43b883610575092e1b486150d1e1724883832b219e30e41ba832d064e0c7492182db0612360c1c2865f0cba4b84328930f09b6092c5004385863a4bf40c6420f841e29da1bdc01d03ae08a46a9437786ea0da4196832b064e0c7430a804f07fa0ddc24184850d1e14041c38075195a182c2a583d3089e19742a683090fbd0dde1ba86150a6627b21bac369063a490c30a907308ce3acc10989851d9606321b4c53306d2006c024804f20e60dd46dc911d0776137492181c70c2a084c93e830b0c162cd41558c430b1e350c1c24375809e41cc0e39243166a163c1bb82db0596350c1ba4377a486075c027907304262cd402481c70d1e05241bb82d105560ac497e84dd20160f4c2a78d3907aa0dea1c2c6270f121e4437c87610576142c53b437b8b1e310c08782bb0dee1c0476e87930c4617c430d84a1162d00ce0b5803286ef2d3486743758c4e1e2437c836f85560dc21b4c36f06d10dce15d82ea86e30aec087436f870e11c424243698c2a49ac656802f03660b421b3ca9305a1084e1c78212812f33d466780970bca14021b1c38b25f6236c24241cda252233c0e6819e86bb2e6c3284347831210ea1a0c673126d06de0d989f482b3331470b81fd1c4d054e0db81b51bba3b3a057c4d70f52173c0e4405791b20ef446e403f88ce0d041a38159015e2c9c63e8c7718d6320c61d8c81007e015c0d6911f06b6054c76840af83f202ba1a3c8d9039e239a1a0c54703f236bc68483f31b6505660ac81cf12a5028e05080a3003e3ef219fcd0b0f2a1eea199c5390ada3a3c2db404180821b5a194cfc51fa2099218fcdb721490afe650877a82770c5c20582bf02761eda18bc7f5189a080c0fe8d40857f102c63142a5850626ba057c0af1ac109ce0d182bf0429083e7a08aaa836314cc499897307460a920accef9125901961498065041e1a1c36d41039af6022c696808f1c3e02346cb80231c8e1a5c3598f23020635740ac82c71c9e49ec13990991bfa3ac46ef4159811a365c34b86b91e061acc791808f1c3e009470d8f011b961dfc11581b0820702346cb86970d66040c0488e6d011634b40478e1f1c8e05ac01d815924f60b1c70d834706b6397a189c8d305810c162f9811885f331fc1d342f3839e085216cc2fd11150b562e184c90d4108560b6809311820b5410a91050249085604982d902db01bc4cf891504ae276426588c1022227944e6858f07de3fec6e7406f8126267c460811100de3d0c07c89aa80df2734380879300de05b438086ff0126267c48a825713b2132c30882e113ca19c410a85e90c7618c431a89e7062e26aa10ac0930ce22304088891504ae276426586c502de1d8417e85d108264cbc02e89d5087e0554753850d1356487c4f3406f9182044448a825713b2132c37f86c502de05440ba87010f261d8437b8edd01260bf40b689c1042a01bc1fa83f90a1a137463389d502aa138424e89ab2456279a037c9c1038e3b5c4cf891504ae276426586110ffe1bac66489d500de26aa10ac8c1009e071c12b89d9122a132c4cf85e903be332476789aa82db185c04982fd09b231844f39089048e2792049c0930c6e267c4da816d1192095c4ec89150996230408887ff139a240410a898f1b9e232c11d89df02ea4b3c8d486c2842b085404988c105f60884535810d034217a210ac99f136a05b44648915118204443ff89ab258627544e6811f023a12f465687d08127095c4ec899f122a132c460811101263bbc4d54093933e2454460811104ae27644da84cb211605d40498b3d02a208544c782fb044241ac13e82f30556071c94742159182267c4da809304ae276448a84cb0222025411d89c10c6643744ea416d922a05b44cf41a19b620852019c033034100d600c803484c7173413142ef88ce0d9a176c539110509ae339826a808b03dc02242eb821e2a02002c5df0009) (ReplayFast.packedGroup 6 0x21c05c410589b21be48d8874b0dce02140448083010e103c025907701730414410881101721f0a082c0850112223c3eb80b9898e129a040c10d08d6020408684d9044a08f405c8227110a020405c8227005e02140448105038a3cfc6c286170b6a3e3a0e2c081044e00bc0828b270b6a47e205cc5f901020714138825510c2041405c802e84e302040428089010e3634809810515c9095604083dd017200bc08280a11dfe030416241c58bf213640408885017302d42c7808100520d3c2a081c50bea079445685d5017108f611281b1016a043437c83310c3e0af40889191014d089601f810c834306841ec410d8e0a020412a823d10d60894424810d04e20be443f4271816a163c11e87930e3621e4414874b0df202d4042808904e2071c15d87e70bf609ce31c84a684e306c41738272847b09c435381c70dce06c40418087101e08f414987ee84e31b9c0d880831142203c88787ee84ab09c412a42c385c202d212ac3eb0e0a1b9c040887f0d4e071c14f880f10523bcc12a8848853f020c043881684e3170c1f5878b016a163c1618829111a0a7c9a18c4304e231fc40742c3816a163c2e18755099a1f3a14fc0b50c1a223488086eb10f109de26284a682d3071c1704035806a05a20d8c1b1016a187c450883504ee073c0b6427790c620d40428087232e03e442841b184ee06c405a82470232149c45c4277842a06c405a889b1cee1e6c02e8213115906c60d8886284e71c1442482259de620a20d8c0f910a21e243828ef3021e02d2067c22105f206c205ac27710c6033c05a881a819f033c41a81cb0429033e41a80cf02e70a4c10a40cf8fb222d40418087047a1ba43768ed70d8a0b04826811505ba1db43e040b5807e20a4067827304ee021c3e780b50346049443c87b9022a1b3469b8221109102d645a86cf0169033e13980cf044a05cc3e784c710f1089641684c70f8905ce04088b5016a033c260846509ba19a4139861302e6089439e88f8844b1f1c263884a82e722d404280891de60a7c38481110e9e321423084a90fa604548c087bc819f22d405a866904e6184c040808501123d8444384d520b6119426e81730ea21294416884b019e0a7a0b9c0b51ec2221c45a86690c26135482d808501061b1c38581731de605c43e24173810a020c3e380cf02e502d617682e511360c6c05a87d9010a022404180870586131c1959075044a1c2423086c502e604446428886865722d433786130102007c4db89b109aa212412a86a6816b09cc13b8085010e02d442d888f06560bec416884b20ea1c1c76b8c5d0fe50cae13988b50cde184c4db84d510f102d645a866f0fb209cc44a8613016a0cac00f89b709aa21fa195c4c7010a020c19586c702e102d600f85cd116a19bc30989b7016a1354435431b84ee00fc42c42e58fb20b94176c03f11190b960428089209a1afc76e906305872244139c2ed11720b0c45a910104e62aac19389d684e700fc161884904e6132c7b088b50cd2184c17d82e484e70b0c17688b50c261f743e391010cd20bec3ea827318863d84172d05b242212ac8e34273a65e32dc1398f6085870b0c3e782c306661f12161c2ed05ca0c6c1b0907702220b0a1b0d10114ee0cce580829e86370b9418d910116450c6e176888c85cb0bb445a8085010e413435f87031de60b9418089d710750bb613b886305da18c404280870fb2132c82686bf0d8e1c0c83a831b10e60cac42881a111410cae3078b0a8637021404382ed0fb2413435f870320ea043442842ed8b9a22d43098277010a020c17687c910ba19bc267905b107e208c77987090d8a216483b83830222215c266817285db173431888b505da0bec08681a1063621c444b85c30faa13343078085010618ec3638173022241dc591431b899e46ba176c2ed18962aaa176c307106a22d43ec889b0ffa46043e042dd8cde226a162c085010e218464f8d7e85870a7c41d4271810a021c435884904e220a214fd06d1de509de77588b484e7132c26487ca84c715bc93e41ed8c3e029a0e0c61f0b1e4d0c175414f85a6053a0ddc017080d031e0478091018e0324806415382a6077a0c6cf7104c905ee2d083d282a700b42e68541043e03c2095c02f19524d02090c80b02a600ba08fc3b900b9047632581df19d500fe01f8023056a0acc08e8091005e0d7c8b9411d807e008c15982b50b9a181c2de808f005e41cc233861724da48fc1c8811f11d21db408e92250381047608f85cd0046181c2de808f007e0acc15a802f247e23a43b69073264e49b41c88d510b6e047435382e10e22198422a8c6d0016244453083b8823f00fc01182b5024241ca08ec5cd020216f4047802f12f206ea080c0910da100fe7fd907300460ac402785cd0c0e2ac4025811f23ee33dc00f826504c635440238031003a08ac080901b1dd619043158629058a0b0c80c92d71d1e0ccc66683971dd6068c01f817a8203008c1589073009e17343038ab123ee0b841ef8d5111460aac0888a051dc22a02078c5b9086a16f2011d07301e2432c2a0853f004606340808533189e173400f84670456185c0e0827f19d616fc5948047009635441318ce1025616d480c811c82f735f46ce8d0718ea368c6cc8da502f609dc0f6411d88ce3be40d1853305da0e5c1b040f1a196008c77580f1063604720c6c01f08ce)))) (q (q (ReplayFast.packedGroup 6 0xd42081c2fd004a005c08e8a0c810319b4190407d8cda008417e807d05060a3a03ec42f0042090401082fd0eca43e403e4021a6764c342c7911d1002040c0ee802100fa193c0ae80811bbe37b4470415d863a33d4169815c80fb447418e866d0ad602041a84021863a163c986866d09de091c00e807d06be0084204407d803a198400682d300fa0ee2123c661261a4cec67a8395074100360068cb483bb13bc6dc8283100226cc0818cf526764c3433081dd005a0e5412341dd81f20772123cf831bea1df20eecdb9050620044d9810319ea4cec98687ed0b960c342dd8f831bea0f32081c8010b1e4c3433081dd0916040a120c2fd063a19ac13580d7004a005c08e90f904a243aa10eca551e822d5202dc2fb169a034c02d81a5064a0bc2109c0890f121be49384141828214c415885910c2a08fc58940ff83a203fa0b9c32722f5053e30f817323b505060ea821c821702243c4858f0c1a1d8c3aa8633168902260448d51021504660a08b108217163c7a2810b16a60464044858f0c4e122c63c805c8233042c044803f08ce185c2c786270232186c7a288b314562d3c0e0848b091e2d5c57688fd0d4e41cc75989848217022401f858f0c4e046430d810b0426053c248824115c2288412581c1168d090699d810a84630714117cffb05c1084e0858089007e163c313848b00ba092c7fd84ee82170224085858f0112084c35381c704963fec01f91730d1e346c4518e8f23f206fc2e08d388427022401f81ec8113084c120858f0c4e02241188a52811309042c78627045e084c3478f4514a60e5c1c7807b090e13740878c43165604642f8861f02da3f7c0e785c101121d3492e85da8483046430d8b308427084c117423f83ae1a9a11ec38f26b508c696e818f831e08be2c78f45166d063e08c8527031e163c313861f14a6092c05342138a4e04620c7c23105a608bc2c786270232186c7a2861f029e2b5c599838f0aee1a94109848725f611bc23892b11b06063c0f8842d1d7201cc1c64231845e163c6a18626845f163c7a28801166d0896158832303e60b420eec815038222620e2c6171d66077423c40899dae1e2c04441bf84a617b42fb86f08163181c058402380462c220d8c0230835061601186a282e701740b986a70b5105ce2b88ac10abd05862388387090105768d6834a821b0f843e6410581e611647d688de81ff17142a440b593d213e429140659dd62b145a28a6f0cd227540508a1d039602d447b807b23c20192075c4f3019f057476440b58d9e2d1203dcb4500f62d0c02e80b514de166c5a09243167e2754449897b154e161c6488132816b02d49218b3e816b3bac59d8b191fb2160453789d5039e2b142a18ffb007e2bfc15181db14722f2c16a407b80f644742c784dd10022cec4b5876b029e23da03dc0b5019e29bc553805d00f606fc07f8105167e03ac53741058d4e071c08240ff837e224c57f81330b8e1a9c50e81c70a6e163c03f407b954e29bc07f81330d4e071c03d81059e821c043c9811881ff2bfc59d84c91992071c3538b3f01d73f7c04940cf819e028405c40cf816a29bc553805d24262d042c7861b0c461e2437c89cf1e8102d663f80b50173163c05940b5816a017453792131682186c2c786230f121be435381c7058204447f58b18816b028402e81ed0d4e071c19382b1143a2bfc56285c7049606fc33581190f121b9c7148a39047e0bda059ca6f143a4d0c59f40a1807e2c6203fc6230f121be47a08a9880f706fc1254055803e033a023c047046208d45f74047978e08bc5e440459f4e4292006c00d01de3702006c07b008e38d46a4800d1c96011471d8e47069235ca022c00d1c9601ec023801900fe3df471a8d491c8e04dc6928c0f1b8235cc47586b30e6e3c1c87f8d91030a058c1ab849b1c820fcc1ad841f07ad003603d8047003a006403f8f7d008a352471a8d251b8205ac0c48d911c8e05840b180cb093639041f9800d1c760e6c3ae400da50e00348ed4045804601ec0238d491c6a3eb46fd8031003a005c00d807f026e011471d92871c0635cc918800d00aa03fc851895d001e252435581ad06d619da022c07b1c6a005c00d807f014239146e080451c8e25e45ae40a19c6a0e6402e4087a0a2088418083370b45021631882428107297449d809513e502066e28c9c804344d401080a1208603ac1a84023816a187c17580b500461e2408c8081017202142f98083010e273c05940b9836205cc0404085810202d40118789036204642f782470b1e020c04288a70532200a042c081016a008c3c481190c3622b42c786271d5a070444b848b10fe31e43304081816a008c3c481190c3622b42c78627048e020440f8ead1026122c4078c791011020601f88868047021404080b5017231fc12382b10046223205cc0850e0a02e4779803f109102e601f8828810b021405c881b106a074445040b9810a1b9c0418087017209042e288a0810b1b9c35381c7010902e604086f9016a201c044c305057502160d88083010e206c9408214810320d43828ef310a204343a586f90dce02140448083010e089404080b9038e0b0415d81110bf641dc082829f048209cc4374105810a02244068277102102e61618081821a1be404081c70aa60b02040c10d09b2089437c80810d4e46c408283e30e961b9c04280890106) (q (ReplayFast.packedGroup 6 0x300c101826d01c2191c618815f184a10ac3968219040201040c2c1d317e9057e1d484230309048e0898b9880a318f40ee86650072014422a8d3b072e268c9af820080a318f40ee86650072001c324864500a209944a3815e80a30fac31e81dd0cca00e432386150c92184c32280510352048c36b81c3072e1684100c00716fa300c5ec8c17186a30dc0708203006e09b40ffc183084e06120e1c1dd0072001c30a861308ba167c06c80ed16fa300c5ec8c17186a2e3c61b8053006e09b40c18235229106a630a86130c8a0c340ff805d0b3e070c0d441ff8bfe18f40ee866500a21914370894707d600e4003839726be2df46018bd9171e080c34e803c81b7001c07080db1719014630a86130856111c02e859f00a107762168039000e010c9af8c1d16fa300c5ec80e10406077407b8e9b0a32116c1cb83eb00d61a343448721007a2e3c4a38405185107769af8bc2808707745ba804316d5057e2ff8645130616da022c007040207fc5b740398072185430989e30072082c1c78581079d00e6105839702be001c32386150c9218f430b8645048e0f049b48b7d180600e412683f126622fb4128804504561f82128c143178509361058247078221b2123c20b048e0f3a125cb1b03b5091e30986150b4208f4105424596f618546db8617022634345b2420b975a01741208b7d0432082a120c6150c26164a0afcc07000e18543098bf716e200e41208c0f0b5216841e083970ab63024606815f001e31c40b9c68b0e5235d20afc00717ee038432386490c7a19140af817318220d74212813f0ff109060038bf70412085210cc3bf076a3072105cc1b076e30c20eec039006e2f3a028c1a903ba01445bb41dd873a0eac5ba4173809e22c209ccc15058e3032097c57b13c503563098b0e817b0b8c13a4007800e02f43018f670599001e003860101aa15c424240df86860cf416540d5817a037c1a18bc30c26001c30a860101a9037e00386150c26180460780d58d4a164a05ec603017a0a0423a40bd800e406462a823d0c26185402e85a90b2630b409c8b7c800f185430985a1000d009e323863d26c24d8a004c6150c2e23b40e08a10800f185430989e3000e303c1a18bc2800f024430a863d0c26278c06a8007057e2f0a003c6130c2a3ddc00380270bfe180c3228e91025e415c7b182d0800f001c30b8b30800f185430989e30bfe185c00186452522002404881730b6630dc05e90d717da158c61282a9000e357c5e140078b6630dc2b18c2504f230b41cb835f0c8e19140038b8f01be082c5ec81dd16fa37d49b7841109c5082e30a824483bb06b40fc8fd5204902f62188433017905ce30b80030bfe191430087110dc23e142db40918bfe191404780910b79049e0988b9280ab031c02a40878562021a06ed1291e85024e0e792270d41000e0018b2b01121e2437c810f0016037462e809281bb000c54f800b0c3e31fc05340b181121e2437c810f1e823302001c6a7038e043c04487890df23d0454f80890f121be400186a7038e043c29982bb055617244b6832705a1000e0588003021e376c2e485310c2a03748ca8e8701121e2437c86a71daa071c90b82d081bb17740b986670c86086490840b18006177408786fd01121a9c3c486f90161000e00186611656043c09381c101121e24382858f18862c8c12685dd0a72285457b895f18fe24cc61f8df7153d000e00182e103b602243c486f9024e000c17081c7188631fc06e8637023a040a06ecc4314120372001c0890f121d2c1cb8653187e01ec09385dd00060f540ee41e998ba2a7a0eecc43071e121c35284dd08c212820dfc08f0122404a0c7c2b70c99062e0e3820e81bb02243c486f90b1e310c06e818b037e28da0c5c63501121e246219220829b02243c486f90b1e1a9c0e3814c82bb247c49793431629049e00581270c3e05744bd82ff1aaa029a0aec10f12f64404274858f024e0b840e3814d0e021e4c0c7414d843a06fa093cdc918fe0b8404487890df2187c17580b1838e02967a08a9e80172004052866d063a246c058800b014a049c27d803f09b502c633684fb0016062c05282d907d6187c12580b1024a25dc6d8933b0b4e07a2058c0890f1e1b746dc831d0b1e002c33680a505fa08ac09b82d31df648bc2b582cf069a02c404581e504c62b0414881c704161222052cdb90bca002c052861f02ba1a9c867831d1b62173c261814d0b4e20c4168415d89f6002c353815d0ff63bf46a9415d8016185419d409d9ed603c204bc45f0a15002e005815d1b721794336831d1ff64cdc00682fd0042025c227809d212a16cc204415d811236e42f2878919ea03e427d865300160e5c03d863305c2057412081da82bb0b840e386f90c1a228c0818763023b0d547a0830282070b840e386f90c1a1d8c06ec3551e822ab2040ca0b05d101f606e820e804343e4871825119d5003659581c11429002e6dc933b261a01f400582e1001a137c2a8913f07990036217870e801701f499d861f0016008417e930d0cc219b42e980810686303c3ab89b3020600342b285550539020601085d300fa0bf448380811d3610bc07b8cce8103008417e85d3120e01f498686610ad649141dc407d810200842f1807d05c20474871829c823b008417e866d023901f62f180210b9a020403e866d05fa040c14e811d863a) (ReplayFast.packedGroup 6 0x97430b80471f5600f2023c003143101165c2800f006e191c30a86490c7a184c322804500ba011c0a2804b0b520fc2025c6150c2e16345954047806e191c322829b03920b82022c58f001e00e401b86470c9218f432286011e360fc201cc0370c2e0514092400f801e009e415935d181d003e0078037004e303c0228c0b008e302401c8c0c808f302c02e8399180d011607986f2804f017460383b31819003e0138c0b001e017402283af180d011624a800f806e003c60783c526b5003e0038bf7004e01e401b86470c7a184c295852101de0d1c146890b001d009e01b86150bfe184c02183c70786303c097803700860f1c6078079051a009c22540438c2a184c2d486130c2a096a01cc037078a301c1d6805c806f184c0b68043007200dc0238045048a18543098617041207f45f48bed0b52012c09b831f172a04fc5f5404b8ab62f949b3868b0e5206ac1c78be6808b012c00386150072010c01b861317fe2fbc5ee8045180616a45fd855b000e0e3c5fe81ab134a1cc2025c037000e185402581db036a3db41159039009e014c5ff8b6f171a2fec5cc83f70762229409f8c0080a74d5402581b52072013c018861503b608ac7b68043007200dc3098053041207f45f48b8917ca2e545f6902907ee0ec434f8621114a1d045f3813f164a15b46194053806e012c7b69355036a40e4018861503b608ac02180390c262de45b68b6316ea011481483f716fa1a7c31085a90e822ddc1cb8b250ada2dfa025c613007205b4023c04700962dac0fe8bc48097080c4a64047800e2dbc5e481f917b9010e01c80070c2a184c2d089e316fa300c5f681fd02d900e600386150c92184c32280390b42278c86b8b7d1806010c0238bd904ba080c4c74047800e185432486450366092a021c6150456076c0038c0317b208b45fa404185d60854495876680734d6c0208039006e18542b8857516fa30b461b8053042a080c6078bd91ada06dc1638c1d171e305c5da83f702fe06c2020c0390ab600dc0038c0317fe2dbc2b8856f01c62ff460283a517ee0b1c5fc8bb104f605fc0118bfa807300dc00386470c2a19140208bff008606dc5fd841100722e32021c00700822dbc3098bc9040e05b2020c04104124d52020c03716f2191c30a8645042a08145b581b708222d8c5ba803987ee163c06a4037808200dc2c083cf071e00e2020c241006d00f60038047171a2e1c1168b8a80734d6401bc601006e10ac792403780d200e430a8613006e30c45ea83c1035a168201bc08f00d20e5c01b8039000e00f4025804300b2024403580410d1601b45e48c71178901b61cb800701b62f740fc806c8083001c3948f15017a010405b40bd800e2f245e28bc703fa3c7a048c397017a1a2c3948f1501220e5c00380e1016f2ff45ee8bfb06b207e405b40e1872e0106101936d008235d45f24059807201a401b808f007a012c021839700b20b1c03580bd0d161ca46048d75180d02f60038bbd01b62ee2035c0f7194d01661458397000e1924322825d00d61a2c02c8397000e191c30a86130c8a036c5de8187193e04c405e80a681b7080c96f406b800e1924322825d072e1ca4048806b17e235d45f94091872e2f446ba8bce80d71ca41cb800700d62ff46ba8bfa80d70e5c30a861304060384134822d00d61a4c37a82970662029a025c08f00d20e5c01b8039000e0f046018bd90086080c070806b0d161ac40c2804b01ee2f0a025cca70eee2ed41968f19176d00f603483970072036c021808f07822f640038c0304060384035868d0d12156c01b86470c9218f4322809102260fc401e804b021100f65ec80071806185432486130c8a09945c780a7026213bc1f5803c821304241278bec82130a2c9448d5f00520b1c8be40db80d20f3c2ad935e811f184c30a8b7d0b4208f4034c6150c2616a40af8b7c8083001c5fe936d17cd00de020855b0072060c0d48397006e2dac5e88bd500862f3c0b98059800e2f240708069027a2eba01bc1a9072e060c020855b000e180401b8b6f16fa2dcc5bb805916ea0d6406d81f7011e2db206dc03703522df45ba804103062ddc0038b6f072e156c06d8b6d03f64db206dcb7716ea0d6402c8b73072e156c300808f8ade2dfc212837d1e6a12040038b6f085a023c8898b6916c606240f98c9e811f05fc5b3403783520e5c0c180410ab6001c01b80db17fa3094609820301c209b4035868b1e2a4db45f3856f184e074c0ff8bf31846023c1428c9d177d036e01b8041030606a40d683970ab6001c1e780db17f6080c070806b0d161ca478a936d17ca15bc3b98c1e81b70e5c2ad800706b2070c5fc81dd03f22fdc5ee856f180a2ef410080db0246050c084420184f6001c011817f1761077601b83970ab6001c036868b0e523c541be80b7084a2f742b78c0480db0e5c003806b00da036c5de8137027e04245cc41c386b200dc1cb855b04060384035868b0e520dfa0d6c3970ab6001c6188b7b1802308401b820301c2306c03583590d161ca478a837d084a30cc2b78beb016f06b405b41a98306185430985af00ba06a45bb839b16e906a602e83b5075230620c1c0410306185430991dc83072df4618838f04320172028c11307e10106028935f16fa0104226815f80ba0864618404183ba00e431e866500a24d7c61a8c1703062df45ec8037000e))) (q (q (ReplayFast.packedGroup 6 0x2663258de8806b34cc09e8c588003000401a409380020592048c001136d023e000853a81030004557407f8002128a03dc001162501e6000884680ef00049354075800248ea038c001246501b60008cae80d7000476140698002434a033c0011d650186000851e80a30004305404799f23b52007c0890f121be4087805100ce011c0078061038e01247d48fd11e82030405f834100d223742478aaa80d3423c01f8f6a80c3003c0338ffb04e9003e00786a700d2014403380470016043c0e380491f523b347e880bf01860184188908f1a7e06d43398065090601c4281406181121e2437c83131281003e034805100ce011c7e280610092077c7668fd10f6206d406080c301e6003c847852e80c301a402880671f8a043c03588dd05620c4410a82751f8a018405581cf026a23b2030c58f011201843c786dd025a0832035c275091e3364591406980a2019c7e2810f01121e2437c8f411e86071c13a86a700d2123c5918135039901a610a81cf224e22f2033c61f00a20b6a032c0010c0a1e5a028c10f0c3e0b4c039814500ea0144032848700ce029c3538db10b923dac7148fcb0866032c09440678b9a16444918221018a326c6614065890e137483980890f121be403280691e820bcc03340698002310c00180890f0e39ec3c4874b155612148b592d524661184004810b15461704210406780060ab40334065a0e6019426e800300d20ab45568ab50d4e0fa4560830125ad01a626e907300ca000c033c0890f0e39ec3c486f90576071c35389ee80cb187c2a1800309ba018403285a10a72095c044878f0dba1e2437c858f039e3d041068ab503ca3d1c18a40658a8602243c486f90b1e0f2412b844d039e4cf408e809280a3043c1698147028a41cc001807500e60184044878f0dba1e2437c858f0c3e0f141e1886900a2148c56984dd086e029c15780c7195a031412b8065039e3d0410681e5156a3dec1f4406580060abc0638cad0c3e21a405384dd16b6163c18a83e90baa0c044e381df071e007c6f5405190d2163c02881db1b52477c5094051800221a4001858f070e007c0288021195a0044594847f01322c8a008c001005249ac71280111d5501660a982e080a31d7c02880010b9a0e1c1c5801f222a32bc27e854101ae077c10d8bd280a7007c2c88cf90eb101466d890e305c1012e15881a0808f005c05d8076808b123402e40438a8607b201ec2fb0241009e1a282fb044209f48fa8fb4801300246a88b188013009c5378aa700122d0c58c803d038e1a9c01f80b8807b3d0401cc7010f260222004ca6f154e00245628065061e04448398b18804f028450e8009158a25ac5378611004e2d1410a81cb010a2bfc7fd8b18804f009c32980651685009e0138003007e009c329807b000602243c887610012163c1b68ac5167625ac059848b24f2142c288810715fe137421e86430cce2b7c76940278b1e009c05980010012187c33a80270072042c2e0905b0266136458c40398002130439e88a2804f25bc58c400980122cec53780a11dd62d0c0058b450c6202243c5858f0f4a009c17081c721ea03e45478943029627e2013ca6f01423bac5a180890f121be40058b45007a03e401380890f121be45218038807b000426b85cf143a05b4287927f154d00e64778aa4806f00040bb4027943627e45c08988801314147758b4300162d1404487890b1e03e401380a1006e2a9c1b68ba704be04447f58008804736c401140378142009c07c8eeb1686002c5a286190b1e01fc4e281cb141d009e775810f1685008e61c853308ce136423d8294801f19cc04040099c3a2872003c5410052089c15b818f00ce3ada000c009000e191c30a86490c7a184c30b86450c020004092800f0d4a008a007cfc3006d000600480370c023c6c01b8027028a000400486150bfe184c007922d13c5009e01380088047278c02840098c2a184c5d68593008600dc0048783001f001c32386490c7a1914028400980ba001c30a8613175a164c60e83ad1859001e30a8613000e337c5d68007872e00046198007180209bc5d980370c2a17fc3098009078a0f1c6108c1b185603942d0855b0afe008c0bf81388013184c618861513c600040038c01186200dc2ff857915822f5410282148003180424180370c8a1924000861503b6012481c8007031a039c8718ac10c06326c16840018002044c004800f006e001c30a86490c2619145ea813104ca3eac5e04001800200dc3008f1b0c2e00e40928645000e192401e8265001218543098126807b00e47e28036807300240078037000e191c30a86490c7a184c322814517262e641f8820513c215145cf4001806e001c324864500723604000403994ce00da000c0371efa00dc0078039028a002401e80010236002430a8613026100060038b93173208d4000403d8c26185c50b40398012003c01b80070c2a192430986170c8a0a6c8a3826511e600e40934009801e00dc022814701de001c32386150c92184c3228009007a163c1948fc505b613bc20883c7186100f60078037033a0112004c03d001e00dc0228147001209640238db4801300f40078037008a3ea40a380070c921914300800926c21204132825d08720a2464f4047806e18047828258807b175426e803d0b1e0c5201ec0070c9219140078037008a3ea40778189104a) (ReplayFast.packedGroup 6 0x15e61c85c9220e00143b2845d01da014c30f810500ba085469a814f12ce4a32029cdb10a72026c1c48a00807b115405540358a9643cc77e806c804f176454e40218cf20022003c035000e2bdc00382e1038e163c10b80890f12001c30685c311020082003c03d0a86001c6db802700b600f417d82b104424702013c05321ba027c0ef4007806a00f40038027000e2afc54f8003021e02243c486f90b1e317434c89d0806b00fc01e4007800e187c2a185a9007a043c2c7803505a60bcc6fd4035807e0162003c00705e6043a003c03d00ae027c2e9854300be0bec11080f9000e077c01a405f81121e2408786f91e823fec54f405780be00f430f813500ae00f42a1805b05f60ac4110827d238647f202fc0f900b73fec08780890f121be401e81e900dd01660d3810f01121e248aa81cf00de00f202bc01f0cfe19d40404053843e0b7a021cd51205e00b201ec1c1008602243c486f9125603e44fe8f41021d007600d801d045203c2017c60d0ec61d54950402d8b1e057408540219ace1d8a007c00f00ba0004010858f0c3e029c2d4803f1a6a377a007c0010c3e029c01f800f0292210c170400f8c3e00042c780a7007e1964007802d0b42377a016c0730d4a11bc02c40218c3e029c00083db1896017c01f80030042213427a9309090e3aac1c780110b821b82010c03f003e0004625802d003218fc6c3800300420b82016c0030c9602b46c380219b6e15440b18d0d02922b04024807918d20c2c09582608023000c00480890f161834375810b137a4a9499e89ba8003187c000819b0022146c28a80a70033007c04840118c3e00040ca81991896121c755848308e2066c04c801106121e640a38019004217343f2806108623a3c06b821b121205ec2dd40198002066c0f640118002312c0ca899125fa4c9c0cd80890f261c6c30f80a722a20c0419a8abe800300b405080990b1e004400091db0d6e089411981f101a606940358019143d0006008802d014200f40c9802f00020b346c192fd0d4a137404b805c80030cf40c9802d014202642c781370592014c1338d711c4615a42b8856f00e2121c71c80011c923a2c6c7826f084a390c0728dd480a707c469a806b00ba03249a88393085a0d8c03983ca805f014c2c7922f1df60b3c95992d5005e10dc035405386320d9201ec011005a028404c858f169a49bc16582cf25620acc352805d1a6a00be96a8019837a391a008c02d0142026430f814702860b4c01e80a701a62d341848443188602243c887610f121be4008911509ba06246518c9f00d61b54285818a8023004430488cd25f900462218b4d24de004400c902b003600242c782d1005e06940c48487071e15d40de805d1a6a39cc6cb8aa30426055402b402f81ee287c1c781bd023d00460f58cad00220b440f8802e807b0b4c0f682b105a600f402d402d8166028c069802d00a600f607480f512b500b601680a3169a07d404c80a3169a49bc06980b50166007c05080890f261c6c3c486f905a20c2c15584830312328c64f86d5038e0aec5199271250a2902016c0a3169a02cc04c801b005200b415980b7037206cc03882d1007a49ba05bc2b301462d3406980b50166007c17085d306ce061c6508996814702cc1698197016e006c15982cd01be435c7d780a3049102de16980b3016e079c169801f05c2174c04f827f1be2099205bc2d3016e0ad494540b783261adc05a8099005e11c40ef82e105423d3205ac0b3003e0082059c0a10019025e621858f1a6a025c59140a1813200fc993846703123d3439a822e8133000c01f8467046101ae0018d3500ba1a941c78aba80af246449e403b807608ec904403b8c7208e40ba86c30d8a3b5c38c82c1046e0ce201ac2fb23ea338a019c5d309ae01aa018cc4b001100560188f311fb23bac00a9101001218cc0199181042a0a8c6a884f3202e3b2401a80eb06020b1c2ce81610d52121c0ab865b150e408426081251f020c5c09d81ae806b13cc43d80ea80673cc4775803313d23e7a019cfd925960f1c75080f3002e2e5c28989a7070100c600a80bb03b5005676484f3006200542178eeb0cde343c292864b0c9e361c0678453138500c600a842f013219bc4f485190a3a03dc9648ce521c637341f24015813202d405b80bb09e6481496485230872438c64f80b701323cc405d84f3240a10e406783970a4642bc68782c7060219bc3728db7220202e474780b5014208ac004861f0a0a1194325864f26560054686898b19e61ec406c897b042200c4019803b034e356401a80568077106401d80b3093e2c7468140b39cae02fc65f403b817a02cc05f8c57188a00ec0c040bf9a6212648568722816702cc6938e19226100ce01980c3017a02fc73540c382b2067c6a740bf817a364c6698d571a5205ac22240bd89ce10541f6847c8067335c7378d791cb6356c6958e671b2a04f41f980328177490c07540b989ae174c5068b96816f028405540b39892316c0598cd0807705ac01d8b1d18e502ce01d8b1c815703f41e5805c814302647988fd91f523cbc9654099813202842798ae8814302641528eeb054d026606680a101322e5a050c0a10c96193c12e84d7019a02ac05a80b7016613dc90288fb019d02de06680a1015603a496540b381ae0a1c92740ab81da144c6879205085e270a050c0cd172d)) (q (ReplayFast.packedGroup 6 0x2a7c629802c800f001455f8a65001217046eb85c5142a001c00585f3001a0c041838923153d003617986fa8017001455f8087153e0c1c2eb400994ca18c410a8003039e1a844fb8581002500167758003800600060028001007e119c353806703b100160009073009e1a9a000c03f08ce406c32586410982002426c80010c521604005865b125618cc4ee852d000a0142005d01b09aa000477586410eda068c01f8467038a002431984d909820a8c32d89951b362eec9068818800b181c1588485126a01fa000c03f014e0014014801b08ce406c01f84d90152019c034804300020024847802f0015001601f8467038a406c26c803f008646ec00080090c661304327800d02a21e7c00286c500220ac400b9327001e4a74988400f801e00ac7014017808e05c40b781150091004641e9326801b406c26c803f001a4cfc8394005807e0012006d01b09b200fc02180010017002c002c005001a008a005c03f0082002a006c1d1001218cc26080108017406c26c803f0086002431984d50982193c006800b00231d244fb400d808646ec0008633002e003415882f123a20bd4180821101f6009a006c6330042004400e8d13003e011c169800d048600ca00fc115009a3b648e940178086055467f8cc90091003e80d84d90012193c01f808d004a005c045870d03c2014c00f800f007200f4617803480a7406c32084670eda06ec23c404d98a605d4008c011012a0072017c49b02cd00262688008800f1374003402d8cfe0022013c02f005a1a0c013400180022d62024c0010105011e00088fe80870004365403d800220e201cc00110e900d600087da80670004545402f80022ae2016c0011609009e0008956804700044934021800228ea00fc001103900760008a96802300044ff400f8002214a006c0011359002e00089f2800b000449d4003966a0006002803f000a1734000800b0006015400682e1038e043c2c5800316be1e244178a9e801b002c00686a7000a36c47fd8003021a30e4500400d8002187c2d3886900170074002400789c20082002c10f000a02243c486f9042a001c30f80a7144603e493f8aac800b085400281cb001600347fd80890f121be47a08a95128a13340a6400d8016085400281cb00720292005c005011203e40058ffb042a1e4c38d86db157d002e0028215039602243c486f900160aec2fb878b0b1e18344b78af9023237443aa400b8b9214cc00086a712da457a002c0051ff62852002c00510ee14cc0a691f91429001617081c700020854514879b0f121be4160811120de2852000c00b1d5a000400282ab01121e2437c810f02d20aea002c00501120004158800d0016003c0198007165e009c55f400f800a001c00082b10566003429c8cdb07c600b450980b0801b002c26b890f0001002e00082b305620aac04487871cf61e243a586f9000a14e410a861f001e172c00f807d19b6029c1f1800b00120044210810f001a13648d8401f800a007601f8007165500460038a27242a29f2007c0010562003c0448789000a001c55686350205003e002800712e100060078011003a00042e5853900e20024865805108c2022400280030f0e39ec3c4874b000e2cbc2108b22803b14e40df80c101a2086c4844001801e004429c80330b9606fc865800300e201dc2c780050c3e00740b3801f05a207c403d809f0002112475140018c3e13d4165819100020b6a00fc53900e201dc019801d02ce007c2e581bf21960cbc93792ad1eee008c10f807b108a027c02e85a90daa1de4686833f1bbe05240ad4023803e14e403885bd1f164b8c291401d8442213c5174011801e14e4865807100a211840088b23000602243c486f9000a001c30f8043014e043c07c811701ba3302008c5cb0a7200240018089000a001c011400f803a003c29c80712196014429c85cd000a00242308011000602240038afd004707bc5ad400f8a7201c486580890f121be4002800705c2071c008800f06aa045c011400f85c2071c04487890df2001c1aa800f004744a4160401d800a187c27780a6800b14e430f8db10b9230e488380050d4e008c03a805100e2280483880f113f606d47b580350efe012400e814f01f20b6c243933501561c3c0a44023855602243c486f90d4e071c1b840058046172404487890df214e4017801b047e155c02681c706a60dbc0028868806b14e42f08e2a800b114400285c91b62441c01a82d103e615c40f18448806b36c402392e11936024a017c0230d4e30e46d88539005e0acc6568101191900be2e48db1220e135c43489050a72014404781b504464b842b680ab089249dc51e402390d214e401186a7006a075c01e91f100e2000c62182b101121e2437c86a7038e08742c7814d005d00f601186a7006a01242e4910713f600f201ac0230d4e172429c805300b200d404e40538d4e071c2e48db1220e017404487910ec21e2437c8c39028200fc0ea8a01041e34d40328391090213742848af6804702243c486f90c3e008c15586a7038e0dca011c0230d4e14e4038800900a6015c1688571158202aa02bc0030b1e0c0459b91a11645014e353802300ae30e42e49107000a1d9422e80ed00a603048d6861f020a016c2b692e1036a42e43bf80f902920b6a02dc5c9220e008c00180631d1a121a02ccefd0d4d008e2e482ef0045) (ReplayFast.packedGroup 3 0x2257c0018c43098e00c2001c00716560014001821502f2002409288f1034e002c59181a3008a34f2005c003000a05e400488f102fa069c4b28a65024a19bc00a8031166e4b0c54f800b015e00dc4e582a318a1002e0028abf00962bdc50a81cb01090026001817905ae1db431f92190a7a0ae42cb4007800e2c8c00180310c664bdc2c08a65001208546eb86a08013000c53280310c664bdc2c080ff0006135c33780191429001e0038003000a141455f8b3714ca085433481cf0eda068c09281a7172227dc160803b1bae1bfc50a8c7f0d8a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26849 : (runProg 6 (evenMask 217) (s26849,get4 s26849 0) p26849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h42 h56 h64 h75 h78 h84 h90 h91 h98 h107 h108 h117 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26849 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4184 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,Z5241,Z980,Z980⟩,⟨Z1959,(R Z6518 u108 108),Z1959,Z1959⟩,⟨(R u121 Z2952 121),(R Z7578 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z194,(R Z4568 u42 42),Z194,Z194⟩,⟨(R u71 Z1163 71),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z6787 u16 16),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3323⟩,⟨⟨(R u1 Z392 1),(R (R Z4902 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,Z5732,Z1553,Z1553⟩,⟨(R u107 Z2446 107),Z6920,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3570⟩,⟨⟨(R u7 Z723 7),(R Z5059 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1790 u43 43),Z6029,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2666,(R (R Z7299 u16 16) u98 98),Z2666,Z2666⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4260 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1058 117),Z5293,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1993 7),(R Z6638 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3092 u64 64),(R Z7692 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4683 u56 56) u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1229 u84 84),(R Z5549 u42 42),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2316,(R Z6814 u108 108),Z2316,Z2316⟩,Z3382⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4929 u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1589,(R Z5769 u42 42),Z1589,Z1589⟩,⟨(R Z2501 u108 108),(R Z6995 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3633⟩,⟨⟨(R Z806 u78 78),(R (R Z5086 u84 84) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1823,Z6146,Z1823,Z1823⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7404 u16 16),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4376,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1101 u30 30),(R (R Z5342 u42 42) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2052,(R Z6723 u98 98),Z2052,Z2052⟩,⟨(R u126 Z3202 126),(R Z7757 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4752 u84 84) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5615 u42 42),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2348,(R Z6858 u98 98),Z2348,Z2348⟩,Z3452⟩,⟨⟨Z583,(R (R Z4969 u42 42) u78 78),Z583,Z583⟩,⟨Z1646,(R (R Z5829 u56 56) u120 120),Z1646,Z1646⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7082,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3696⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1850,(R (R Z6334 u16 16) u108 108),Z1850,Z1850⟩,⟨Z2772,(R (R Z7451 u16 16) u28 28),Z2772,Z2772⟩,(R (R Z4039 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z4452,Z141,Z141⟩,⟨Z1126,(R (R Z5375 u42 42) u90 90),Z1126,Z1126⟩,⟨Z2083,(R Z6751 u75 75),Z2083,Z2083⟩,⟨(R (R Z3258 u123 123) u125 125),(R Z7823 u108 108),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4839 u42 42),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1469 u30 30),Z5688,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2404,(R Z6886 u16 16),Z2404,Z2404⟩,Z3519⟩,⟨⟨(R Z646 u78 78),(R (R Z5019 u42 42) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1700 65),(R (R Z5872 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,(R (R Z7189 u16 16) u75 75),Z2623,Z2623⟩,Z3762⟩,⟨⟨(R Z915 u90 90),(R Z5181 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u117 Z1903 117),(R Z6410 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2864 117),(R Z7486 u16 16),(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4207,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z989,(R (R Z5265 u56 56) u120 120),Z989,Z989⟩,⟨(R Z1972 u98 98),(R Z6542 u28 28),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u121 Z2963 121),(R Z7590 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4582 u42 42),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),Z5516,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),Z6793,(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,Z3341⟩,⟨⟨(R u65 Z422 65),(R (R Z4908 u78 78) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1563,Z5741,Z1563,Z1563⟩,⟨(R Z2475 u64 64),(R Z6933 u16 16),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3595⟩,⟨⟨(R u71 Z740 71),(R Z5065 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1794,Z6050,Z1794,Z1794⟩,⟨Z2674,Z7309,Z2674,Z2674⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4275 u42 42) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1070,(R (R Z5304 u56 56) u120 120),Z1070,Z1070⟩,⟨(R u71 Z2007 71),Z6666,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3118 u108 108) u123 123),(R Z7719 u108 108),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R Z298 u78 78),Z4692,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5564,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2321,Z6822,Z2321,Z2321⟩,Z3390⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4938 u78 78) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1594,(R Z5774 u42 42),Z1594,Z1594⟩,⟨(R Z2505 u108 108),Z7024,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3642⟩,⟨⟨(R Z810 u78 78),(R Z5108 u84 84),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1827,Z6162,Z1827,Z1827⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7409 u16 16),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4383 u42 42),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1106,(R Z5351 u90 90),Z1106,Z1106⟩,⟨Z2058,(R Z6727 u108 108),Z2058,Z2058⟩,⟨(R u126 Z3206 126),(R (R Z7765 u28 28) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1378 91),(R (R Z5644 u56 56) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u62 Z2362 62),Z6864,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3488⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R (R Z4992 u42 42) u78 78),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨Z1652,(R (R Z5840 u56 56) u120 120),Z1652,Z1652⟩,⟨Z2582,(R Z7135 u28 28),Z2582,Z2582⟩,Z3733⟩,⟨⟨Z873,(R (R Z5151 u42 42) u84 84),Z873,Z873⟩,⟨(R (R Z1865 u98 98) u108 108),Z6358,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7458 u16 16),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,(R Z4071 u78 78)⟩⟩,⟨⟨⟨Z163,Z4508,Z163,Z163⟩,⟨(R u7 Z1132 7),(R (R Z5381 u42 42) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),(R (R Z6760 u75 75) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3291 126),Z7836,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4856 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1485,Z5696,Z1485,Z1485⟩,⟨(R Z2427 u43 43),Z6890,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3530⟩,⟨⟨Z651,(R Z5031 u78 78),Z651,Z651⟩,⟨Z1713,(R Z5970 u16 16),Z1713,Z1713⟩,⟨Z2642,(R (R Z7199 u16 16) u75 75),Z2642,Z2642⟩,Z3778⟩,⟨⟨Z940,(R Z5195 u90 90),Z940,Z940⟩,⟨Z1919,Z6430,Z1919,Z1919⟩,⟨Z2869,(R Z7497 u108 108),Z2869,Z2869⟩,(R Z4140 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4223,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R Z5270 u42 42),Z1023,Z1023⟩,⟨(R Z1976 u98 98),(R Z6566 u28 28),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7594 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4639 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,Z5535,Z1182,Z1182⟩,⟨Z2262,Z6797,Z2262,Z2262⟩,Z3355⟩,⟨⟨Z440,(R (R Z4914 u78 78) u84 84),Z440,Z440⟩,⟨(R u91 Z1580 91),(R (R Z5751 u56 56) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6948,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3613⟩,⟨⟨(R Z754 u75 75),(R Z5071 u84 84),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u107 Z1805 107),(R Z6111 u16 16),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2682,(R Z7360 u28 28),Z2682,Z2682⟩,Z3863⟩⟩,⟨⟨⟨Z35,(R Z4296 u90 90),Z35,Z35⟩,⟨Z1082,(R Z5329 u90 90),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R Z6694 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7743 u28 28) u98 98),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4704,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5578 u56 56) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2334,(R Z6835 u108 108),Z2334,Z2334⟩,Z3422⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R (R Z4944 u78 78) u90 90),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1606,(R (R (R Z5780 u42 42) u56 56) u120 120),Z1606,Z1606⟩,⟨(R u121 Z2535 121),(R Z7047 u75 75),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649⟩,⟨⟨(R u1 Z823 1),(R (R Z5117 u42 42) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,(R Z6190 u75 75),Z1831,Z1831⟩,⟨(R u117 Z2758 117),(R Z7416 u16 16),(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z4411 u56 56) u120 120),Z88,Z88⟩,⟨Z1115,(R (R Z5363 u42 42) u90 90),Z1115,Z1115⟩,⟨Z2071,Z6737,Z2071,Z2071⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7798 u98 98),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4778,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R Z5660 u56 56) u120 120),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨(R u126 Z2380 126),(R Z6870 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3501⟩,⟨⟨Z599,(R Z5005 u78 78),Z599,Z599⟩,⟨Z1656,(R (R Z5850 u56 56) u120 120),Z1656,Z1656⟩,⟨(R Z2607 u98 98),(R Z7154 u108 108),(R Z2607 u98 98),(R Z2607 u98 98)⟩,Z3741⟩,⟨⟨Z882,(R (R Z5156 u42 42) u84 84),Z882,Z882⟩,⟨(R Z1869 u108 108),Z6374,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u126 Z2816 126),(R (R Z7465 u16 16) u98 98),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4084 u42 42) u78 78)⟩⟩,⟨⟨⟨Z178,Z4527,Z178,Z178⟩,⟨(R u7 Z1141 7),(R Z5395 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6772,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3303 126),(R Z7844 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4865 u42 42) u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1496 u125 125),(R (R Z5706 u56 56) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u107 Z2432 107),Z6894,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3546⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z5036 u78 78),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1735,(R Z5990 u28 28),Z1735,Z1735⟩,⟨Z2649,(R (R (R Z7253 u28 28) u75 75) u108 108),Z2649,Z2649⟩,Z3789⟩,⟨⟨(R u91 Z958 91),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1928,(R Z6462 u98 98),Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z7513,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4152 u42 42) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4236,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1051,(R Z5276 u42 42),Z1051,Z1051⟩,⟨(R u7 Z1986 7),(R Z6602 u98 98),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),(R Z7619 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z269,Z4652,Z269,Z269⟩,⟨(R Z1205 u56 56),(R Z5543 u42 42),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2267 u43 43),(R Z6808 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3373⟩,⟨⟨(R Z462 u42 42),(R (R Z4920 u78 78) u84 84),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 Z1584 91),(R (R (R Z5765 u42 42) u56 56) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2489,Z6980,Z2489,Z2489⟩,Z3618⟩,⟨⟨Z802,(R (R (R Z5078 u42 42) u84 84) u90 90),Z802,Z802⟩,⟨Z1819,Z6126,Z1819,Z1819⟩,⟨Z2695,(R Z7398 u16 16),Z2695,Z2695⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4308 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1092,(R Z5335 u90 90),Z1092,Z1092⟩,⟨(R u71 Z2022 71),Z6713,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z3191 62),(R (R Z7750 u28 28) u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4727 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1280 121),Z5606,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2344 u125 125),(R (R Z6844 u28 28) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3428⟩,⟨⟨Z548,(R (R (R (R Z4949 u56 56) u78 78) u90 90) u120 120),Z548,Z548⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5788 u42 42),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7074 u16 16) u98 98),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3665⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1835,(R Z6294 u16 16),Z1835,Z1835⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7437 u16 16),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,(R Z4011 u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4431 u42 42),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R Z5368 u90 90),Z1121,Z1121⟩,⟨(R Z2079 u120 120),Z6743,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3233 u64 64),(R (R Z7808 u98 98) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z334,(R (R (R Z4796 u56 56) u90 90) u120 120),Z334,Z334⟩,⟨Z1439,Z5680,Z1439,Z1439⟩,⟨(R u126 Z2391 126),Z6876,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3509⟩,⟨⟨Z620,(R (R Z5013 u42 42) u78 78),Z620,Z620⟩,⟨(R u1 Z1663 1),(R (R Z5860 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2612 u98 98),(R Z7163 u108 108),(R Z2612 u98 98),(R Z2612 u98 98)⟩,Z3756⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5175 u56 56) u84 84) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1894 u53 53),Z6394,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7481 u16 16),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,(R (R (R Z4111 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨Z189,(R Z4559 u42 42),Z189,Z189⟩,⟨(R u7 Z1148 7),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z6782 u16 16),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,Z3318⟩,⟨⟨(R u71 Z370 71),(R (R Z4886 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1530 126),(R Z5716 u42 42),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2437,Z6898,Z2437,Z2437⟩,Z3564⟩,⟨⟨(R u7 Z716 7),(R Z5046 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z6010,Z1765,Z1765⟩,⟨(R Z2661 u123 123),(R Z7284 u75 75),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3822⟩,⟨⟨Z973,Z5227,Z973,Z973⟩,⟨Z1940,Z6498,Z1940,Z1940⟩,⟨(R u57 Z2946 57),Z7520,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4170 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4187 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z982,(R (R Z5255 u56 56) u120 120),Z982,Z982⟩,⟨Z1960,Z6526,Z1960,Z1960⟩,⟨(R u121 Z2953 121),(R Z7584 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4577 u42 42) u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R Z6788 u16 16),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,Z3326⟩,⟨⟨(R u1 Z398 1),(R (R Z4904 u78 78) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1555,(R (R Z5735 u56 56) u120 120),Z1555,Z1555⟩,⟨Z2451,(R Z6924 u98 98),Z2451,Z2451⟩,Z3589⟩,⟨⟨(R u7 Z725 7),(R Z5060 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1791 u43 43),Z6030,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2668,(R Z7300 u16 16),Z2668,Z2668⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4263 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),(R (R Z5300 u56 56) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1995 7),Z6642,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7693 u28 28) u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4684 u56 56) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5550 u42 42),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2318,Z6815,Z2318,Z2318⟩,Z3385⟩,⟨⟨(R Z488 u78 78),(R Z4930 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u91 Z1590 91),(R (R (R Z5771 u42 42) u56 56) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2502 u108 108),(R Z6996 u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3635⟩,⟨⟨(R Z807 u78 78),(R (R Z5087 u84 84) u90 90),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1824,Z6150,Z1824,Z1824⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7405 u16 16),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4377,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1102 u30 30),(R Z5346 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2053 u56 56),Z6724,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3203 126),(R (R Z7759 u28 28) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4754 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1368 91),(R Z5616 u42 42),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u62 Z2351 62),(R (R Z6859 u98 98) u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3454⟩,⟨⟨Z584,(R Z4971 u78 78),Z584,Z584⟩,⟨Z1649,(R (R Z5835 u56 56) u120 120),Z1649,Z1649⟩,⟨Z2560,Z7084,Z2560,Z2560⟩,Z3725⟩,⟨⟨(R u65 Z856 65),(R Z5146 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1851,(R Z6342 u16 16),Z1851,Z1851⟩,⟨(R u62 Z2789 62),(R Z7454 u16 16),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4055 u78 78)⟩⟩,⟨⟨⟨Z160,(R (R Z4459 u56 56) u120 120),Z160,Z160⟩,⟨Z1127,(R (R Z5376 u42 42) u90 90),Z1127,Z1127⟩,⟨(R u57 Z2100 57),(R Z6753 u75 75),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3259 u123 123) u125 125),Z7825,(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4846 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1470 u30 30),(R (R Z5690 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2411,Z6887,Z2411,Z2411⟩,Z3521⟩,⟨⟨(R Z647 u78 78),(R (R Z5020 u42 42) u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1701 65),Z5954,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,(R (R Z7195 u16 16) u75 75),Z2632,Z2632⟩,Z3763⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u117 Z1905 117),(R Z6411 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2865 117),(R Z7488 u16 16),(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4208,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z992 u28 28),Z5266,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1973 u98 98),(R Z6550 u28 28),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7591 u28 28),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4585 u42 42),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),Z5519,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2259,Z6794,Z2259,Z2259⟩,Z3351⟩,⟨⟨(R u65 Z430 65),(R (R Z4910 u78 78) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1574 u27 27),Z5742,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z6938 u16 16) u98 98),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3596⟩,⟨⟨(R u71 Z745 71),(R Z5066 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1796 107),Z6054,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2675,(R Z7322 u28 28),Z2675,Z2675⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4276 u42 42) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,Z5306,Z1076,Z1076⟩,⟨(R u71 Z2010 71),(R Z6674 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7728 u108 108),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4698 u56 56) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1235,(R (R Z5569 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2325,(R Z6829 u28 28),Z2325,Z2325⟩,Z3412⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4939 u78 78) u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u91 Z1597 91),(R (R (R Z5776 u42 42) u56 56) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2506 u108 108),Z7028,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3644⟩,⟨⟨Z811,(R (R (R Z5112 u56 56) u84 84) u120 120),Z811,Z811⟩,⟨Z1828,Z6166,Z1828,Z1828⟩,⟨(R u117 Z2749 117),(R Z7412 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4391,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,(R Z5352 u90 90),Z1108,Z1108⟩,⟨Z2061,(R Z6733 u16 16),Z2061,Z2061⟩,⟨(R u126 Z3207 126),(R Z7766 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4768 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R Z5650 u56 56) u120 120),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨(R u62 Z2364 62),(R Z6865 u108 108),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3491⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R (R (R Z4999 u56 56) u78 78) u120 120),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1653,Z5841,Z1653,Z1653⟩,⟨Z2590,(R Z7145 u98 98),Z2590,Z2590⟩,Z3735⟩,⟨⟨Z875,(R (R Z5152 u42 42) u84 84),Z875,Z875⟩,⟨(R (R Z1866 u98 98) u108 108),Z6359,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7459 u16 16),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,(R Z4079 u78 78)⟩⟩,⟨⟨⟨Z164,(R Z4515 u42 42),Z164,Z164⟩,⟨(R u7 Z1135 7),(R Z5390 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),(R Z6764 u16 16),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3293 126),(R Z7837 u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4861 u42 42),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1487,(R (R Z5699 u56 56) u120 120),Z1487,Z1487⟩,⟨(R u107 Z2428 107),(R Z6891 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3531⟩,⟨⟨Z657,(R (R (R Z5033 u56 56) u78 78) u120 120),Z657,Z657⟩,⟨Z1715,Z5974,Z1715,Z1715⟩,⟨Z2643,(R (R Z7200 u16 16) u75 75),Z2643,Z2643⟩,Z3780⟩,⟨⟨(R Z942 u27 27),(R Z5197 u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1924,(R Z6434 u108 108),Z1924,Z1924⟩,⟨(R Z2876 u120 120),Z7501,(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4227,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R Z5271 u42 42),Z1044,Z1044⟩,⟨Z1977,Z6574,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7595 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z247,(R (R Z4640 u56 56) u120 120),Z247,Z247⟩,⟨Z1193,Z5536,Z1193,Z1193⟩,⟨(R (R Z2264 u42 42) u43 43),Z6799,(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,Z3357⟩,⟨⟨Z446,(R (R Z4915 u78 78) u84 84),Z446,Z446⟩,⟨Z1581,(R Z5761 u42 42),Z1581,Z1581⟩,⟨Z2482,(R Z6949 u28 28),Z2482,Z2482⟩,Z3614⟩,⟨⟨Z790,(R Z5072 u84 84),Z790,Z790⟩,⟨(R u107 Z1808 107),Z6114,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2686,Z7385,Z2686,Z2686⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4301 u56 56) u90 90) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1083,(R (R Z5330 u42 42) u90 90),Z1083,Z1083⟩,⟨(R u71 Z2018 71),(R Z6698 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R (R Z7744 u28 28) u98 98) u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4708,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5584 u56 56) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2336,(R (R Z6840 u28 28) u98 98),Z2336,Z2336⟩,Z3424⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R (R Z4945 u78 78) u90 90),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5782 u42 42),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7048 u75 75),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3651⟩,⟨⟨(R u65 Z840 65),(R Z5121 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1832,(R (R Z6218 u75 75) u108 108),Z1832,Z1832⟩,⟨(R u117 Z2761 117),(R Z7417 u16 16),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4416,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1116,(R Z5365 u90 90),Z1116,Z1116⟩,⟨Z2074,(R Z6740 u98 98),Z2074,Z2074⟩,⟨Z3211,(R (R Z7799 u98 98) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z331 71),(R Z4785 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1426 91),(R Z5665 u42 42),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u126 Z2382 126),Z6871,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3503⟩,⟨⟨Z606,(R Z5006 u78 78),Z606,Z606⟩,⟨Z1657,(R (R Z5851 u56 56) u120 120),Z1657,Z1657⟩,⟨Z2608,Z7158,Z2608,Z2608⟩,Z3753⟩,⟨⟨Z887,(R Z5166 u84 84),Z887,Z887⟩,⟨(R (R Z1870 u98 98) u108 108),Z6382,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u126 Z2818 126),(R Z7469 u16 16),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4091 u78 78)⟩⟩,⟨⟨⟨Z182,(R (R Z4543 u56 56) u120 120),Z182,Z182⟩,⟨(R u7 Z1143 7),(R Z5396 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6773,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3306 126),(R Z7849 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4866 u42 42),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1497 u125 125),(R Z5710 u42 42),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 Z2433 107),Z6895,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3547⟩,⟨⟨(R Z677 u30 30),(R (R (R Z5039 u56 56) u78 78) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1736 u42 42),Z5994,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2655,(R (R Z7255 u28 28) u75 75),Z2655,Z2655⟩,Z3799⟩,⟨⟨(R u91 Z961 91),(R Z5206 u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1931,Z6466,Z1931,Z1931⟩,⟨(R u57 Z2941 57),Z7515,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4159 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4243 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1053 117),Z5286,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1987 7),(R (R Z6614 u98 98) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),(R Z7628 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z270,(R (R Z4663 u56 56) u120 120),Z270,Z270⟩,⟨(R Z1207 u56 56),(R Z5544 u42 42),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2295,Z6809,Z2295,Z2295⟩,Z3375⟩,⟨⟨(R Z464 u42 42),(R (R Z4921 u78 78) u90 90),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1585 91),(R Z5766 u42 42),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2490,(R Z6982 u28 28),Z2490,Z2490⟩,Z3619⟩,⟨⟨Z803,(R (R Z5080 u84 84) u90 90),Z803,Z803⟩,⟨Z1820,(R Z6130 u28 28),Z1820,Z1820⟩,⟨Z2700,(R Z7400 u16 16),Z2700,Z2700⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4311 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R Z5338 u90 90),Z1095,Z1095⟩,⟨(R u71 Z2023 71),(R Z6716 u16 16),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7752 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4741 u42 42) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5610 u42 42),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2345 u125 125),(R Z6846 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3430⟩,⟨⟨Z550,(R (R Z4950 u78 78) u90 90),Z550,Z550⟩,⟨Z1637,(R (R Z5820 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u121 Z2547 121),(R Z7075 u16 16),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3689⟩,⟨⟨(R u65 Z849 65),(R (R Z5138 u42 42) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,(R Z6305 u16 16),Z1836,Z1836⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z7440 u16 16) u108 108),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,(R Z4012 u42 42)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4439,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1123,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1123,Z1123⟩,⟨(R Z2080 u120 120),(R Z6744 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3234 u64 64),(R Z7809 u98 98),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4816 u42 42),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5681,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2396 u78 78),(R Z6879 u108 108),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3510⟩,⟨⟨Z621,(R (R Z5014 u42 42) u78 78),Z621,Z621⟩,⟨(R u1 Z1666 1),(R (R Z5861 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z7164,Z2613,Z2613⟩,Z3757⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5176 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1895 u53 53),Z6398,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R Z2850 u56 56),(R Z7482 u16 16),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4560 u42 42),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1149 7),(R Z5406 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2187 u98 98),(R (R Z6783 u16 16) u28 28),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3319⟩,⟨⟨Z386,(R (R Z4891 u56 56) u120 120),Z386,Z386⟩,⟨(R u126 Z1535 126),Z5725,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2439 107),Z6899,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3566⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1787 u43 43),(R Z6014 u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2663 u123 123),(R (R Z7288 u75 75) u108 108),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3823⟩,⟨⟨Z974,Z5229,Z974,Z974⟩,⟨Z1943,(R Z6502 u98 98),Z1943,Z1943⟩,⟨(R u57 Z2947 57),(R Z7529 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4172 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4188 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z983,(R Z5258 u42 42),Z983,Z983⟩,⟨Z1965,Z6530,Z1965,Z1965⟩,⟨(R u121 Z2961 121),(R Z7588 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4578 u42 42) u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),Z5510,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R Z6789 u16 16) u108 108),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,Z3328⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4905 u78 78) u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1556,Z5736,Z1556,Z1556⟩,⟨Z2454,Z6926,Z2454,Z2454⟩,Z3591⟩,⟨⟨(R u71 Z733 71),(R Z5062 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1792,Z6031,Z1792,Z1792⟩,⟨Z2669,(R Z7301 u16 16),Z2669,Z2669⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4264 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),Z5301,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1996 7),Z6646,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7695 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z296,Z4688,Z296,Z296⟩,⟨(R (R Z1231 u84 84) u120 120),Z5560,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2319,Z6817,Z2319,Z2319⟩,Z3386⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4931 u78 78),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u91 Z1591 91),(R Z5772 u42 42),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2503 u108 108),(R Z6999 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3637⟩,⟨⟨(R Z808 u78 78),(R Z5102 u84 84),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1825,(R Z6154 u108 108),Z1825,Z1825⟩,⟨(R Z2716 u84 84),(R Z7406 u16 16),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4379,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,(R Z5347 u90 90),Z1103,Z1103⟩,⟨(R Z2055 u56 56),Z6725,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3204 126),(R Z7761 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4758 u42 42) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1369 91),(R (R Z5629 u56 56) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u62 Z2356 62),(R Z6860 u98 98),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3456⟩,⟨⟨Z586,(R (R (R Z4976 u56 56) u78 78) u120 120),Z586,Z586⟩,⟨Z1650,(R (R Z5836 u56 56) u120 120),Z1650,Z1650⟩,⟨Z2576,Z7096,Z2576,Z2576⟩,Z3729⟩,⟨⟨Z859,(R (R Z5149 u42 42) u84 84),Z859,Z859⟩,⟨Z1854,Z6350,Z1854,Z1854⟩,⟨(R u62 Z2790 62),(R Z7456 u16 16),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4059 u78 78) u90 90)⟩⟩,⟨⟨⟨Z161,(R Z4474 u42 42),Z161,Z161⟩,⟨Z1128,(R (R (R (R Z5379 u42 42) u56 56) u90 90) u120 120),Z1128,Z1128⟩,⟨(R u57 Z2102 57),(R (R Z6756 u75 75) u98 98),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3260 u123 123) u125 125),(R Z7828 u108 108),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4852,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1471 u30 30),Z5693,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2423 u43 43),Z6888,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3524⟩,⟨⟨(R Z649 u78 78),(R Z5029 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1703 65),Z5958,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,(R (R Z7197 u16 16) u75 75),Z2634,Z2634⟩,Z3764⟩,⟨⟨Z917,(R (R (R Z5190 u56 56) u84 84) u120 120),Z917,Z917⟩,⟨(R u117 Z1911 117),(R Z6418 u98 98),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2866 117),Z7490,(R u117 Z2866 117),(R u117 Z2866 117)⟩,(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4211,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z994 u28 28),Z5267,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1974,(R (R Z6554 u28 28) u108 108),Z1974,Z1974⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7592 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4587 u42 42),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5529 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2260,Z6795,Z2260,Z2260⟩,Z3352⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4911 u42 42) u78 78) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1578 u27 27),(R (R Z5744 u56 56) u120 120),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6939 u16 16),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3608⟩,⟨⟨(R u71 Z746 71),(R Z5067 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1797,Z6058,Z1797,Z1797⟩,⟨Z2680,Z7337,Z2680,Z2680⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4283 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,(R (R Z5310 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u71 Z2012 71),Z6682,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3121 u108 108) u123 123),(R (R Z7741 u28 28) u98 98),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4699 u56 56) u120 120),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u57 Z1242 57),(R (R Z5574 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2328,Z6830,Z2328,Z2328⟩,Z3413⟩,⟨⟨(R Z514 u27 27),(R (R Z4941 u78 78) u90 90),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1598 91),(R Z5777 u42 42),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2507,(R Z7032 u108 108),Z2507,Z2507⟩,Z3645⟩,⟨⟨(R u1 Z814 1),(R Z5113 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,(R (R Z6174 u16 16) u75 75),Z1829,Z1829⟩,⟨(R u117 Z2755 117),(R (R Z7413 u16 16) u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4400,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1110,(R (R Z5353 u42 42) u90 90),Z1110,Z1110⟩,⟨Z2067,Z6734,Z2067,Z2067⟩,⟨(R u126 Z3208 126),(R Z7768 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4773,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),(R Z5653 u42 42),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨(R u62 Z2368 62),Z6867,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3498⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R (R Z5002 u42 42) u78 78),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1654,Z5842,Z1654,Z1654⟩,⟨Z2593,(R (R Z7148 u98 98) u108 108),Z2593,Z2593⟩,Z3737⟩,⟨⟨Z877,(R (R (R (R Z5154 u42 42) u56 56) u84 84) u120 120),Z877,Z877⟩,⟨(R Z1867 u98 98),Z6366,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z7461 u16 16) u98 98),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,(R (R Z4082 u42 42) u78 78)⟩⟩,⟨⟨⟨Z165,(R Z4516 u42 42),Z165,Z165⟩,⟨(R u7 Z1137 7),(R Z5392 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z6765,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3294 126),(R Z7838 u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4862 u42 42),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1490,Z5701,Z1490,Z1490⟩,⟨Z2429,Z6892,Z2429,Z2429⟩,Z3533⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z5034 u78 78),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1724,Z5978,Z1724,Z1724⟩,⟨Z2645,(R Z7204 u75 75),Z2645,Z2645⟩,Z3783⟩,⟨⟨(R Z943 u27 27),(R (R Z5198 u42 42) u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1925,Z6442,Z1925,Z1925⟩,⟨(R u57 Z2938 57),Z7510,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4150 u42 42) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4228,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1046 u53 53),(R (R (R Z5274 u42 42) u56 56) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1981 7),(R Z6586 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7596 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z267,Z4647,Z267,Z267⟩,⟨Z1199,(R (R Z5539 u56 56) u120 120),Z1199,Z1199⟩,⟨(R (R Z2265 u42 42) u43 43),(R Z6802 u108 108),(R (R Z2265 u42 42) u43 43),(R (R Z2265 u42 42) u43 43)⟩,Z3359⟩,⟨⟨Z452,(R (R (R (R Z4918 u56 56) u78 78) u84 84) u120 120),Z452,Z452⟩,⟨Z1582,(R Z5762 u42 42),Z1582,Z1582⟩,⟨Z2484,Z6957,Z2484,Z2484⟩,Z3615⟩,⟨⟨Z791,(R (R Z5074 u84 84) u90 90),Z791,Z791⟩,⟨Z1814,Z6118,Z1814,Z1814⟩,⟨(R Z2689 u56 56),Z7389,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,(R Z5332 u90 90),Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z6702,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7746 u28 28) u98 98),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4723 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5585 u56 56) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2339,(R Z6841 u28 28),Z2339,Z2339⟩,Z3425⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z4946 u78 78) u90 90),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5786 u42 42) u56 56) u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R Z7069 u16 16),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3661⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,(R Z6226 u75 75),Z1833,Z1833⟩,⟨(R u117 Z2764 117),(R (R Z7419 u16 16) u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4420,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,(R Z5366 u90 90),Z1118,Z1118⟩,⟨(R Z2077 u120 120),Z6741,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3231,(R Z7801 u98 98),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z332 71),(R Z4786 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1427 91),(R (R (R Z5669 u42 42) u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 Z2386 126),(R Z6874 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3505⟩,⟨⟨Z609,(R (R (R Z5009 u56 56) u78 78) u120 120),Z609,Z609⟩,⟨Z1658,(R (R Z5854 u56 56) u120 120),Z1658,Z1658⟩,⟨(R Z2610 u98 98),(R Z7159 u108 108),(R Z2610 u98 98),(R Z2610 u98 98)⟩,Z3754⟩,⟨⟨Z897,(R (R (R Z5169 u56 56) u84 84) u120 120),Z897,Z897⟩,⟨Z1871,(R Z6386 u108 108),Z1871,Z1871⟩,⟨Z2825,(R (R Z7470 u16 16) u108 108),Z2825,Z2825⟩,(R Z4095 u78 78)⟩⟩,⟨⟨⟨Z185,Z4548,Z185,Z185⟩,⟨(R u7 Z1145 7),(R Z5397 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),(R Z6779 u16 16),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3315 u120 120),(R Z7851 u108 108),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4867 u42 42),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1498 u125 125),(R Z5711 u42 42),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u107 Z2434 107),Z6896,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3550⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z5040 u78 78),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R Z1737 u42 42),(R Z5998 u98 98),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2658,(R (R (R Z7268 u75 75) u98 98) u108 108),Z2658,Z2658⟩,Z3800⟩,⟨⟨(R Z966 u84 84),(R Z5207 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1934,Z6486,Z1934,Z1934⟩,⟨(R u57 Z2942 57),Z7516,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4248,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1054,(R (R Z5289 u56 56) u120 120),Z1054,Z1054⟩,⟨(R u7 Z1990 7),(R Z6622 u98 98),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3029 57),Z7641,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z289,Z4676,Z289,Z289⟩,⟨Z1210,(R Z5545 u42 42),Z1210,Z1210⟩,⟨Z2308,(R Z6810 u98 98),Z2308,Z2308⟩,Z3378⟩,⟨⟨Z470,(R Z4926 u78 78),Z470,Z470⟩,⟨(R u91 Z1586 91),(R Z5767 u42 42),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2495,Z6990,Z2495,Z2495⟩,Z3620⟩,⟨⟨Z804,(R (R Z5081 u84 84) u90 90),Z804,Z804⟩,⟨Z1821,Z6134,Z1821,Z1821⟩,⟨Z2706,(R Z7402 u16 16),Z2706,Z2706⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4312 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1097 u30 30),(R Z5339 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2030,Z6718,Z2030,Z2030⟩,⟨(R u126 Z3200 126),(R Z7753 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4745 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5611 u42 42),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2346 u125 125),(R Z6856 u98 98),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3445⟩,⟨⟨Z555,(R (R Z4951 u78 78) u90 90),Z555,Z555⟩,⟨Z1640,Z5821,Z1640,Z1640⟩,⟨(R u121 Z2548 121),(R (R Z7078 u16 16) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3690⟩,⟨⟨(R u65 Z851 65),(R Z5141 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,(R Z6306 u16 16),Z1837,Z1837⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R (R Z7445 u16 16) u28 28) u98 98),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z4019⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4443,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1124,(R Z5371 u90 90),Z1124,Z1124⟩,⟨(R Z2081 u120 120),(R (R Z6749 u16 16) u75 75),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3247,(R Z7810 u98 98),Z3247,Z3247⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4823 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1447,(R (R Z5684 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2401,(R Z6884 u75 75),Z2401,Z2401⟩,Z3512⟩,⟨⟨Z641,(R (R Z5015 u42 42) u78 78),Z641,Z641⟩,⟨(R u1 Z1672 1),(R (R Z5866 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,(R Z7168 u108 108),Z2619,Z2619⟩,Z3759⟩,⟨⟨(R Z913 u84 84),(R Z5178 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u117 Z1900 117),Z6406,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2862 117),(R (R Z7483 u16 16) u108 108),(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R Z4119 u78 78)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4562 u42 42),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1158 71),(R Z5407 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2188 u98 98) u108 108),(R (R Z6785 u16 16) u98 98),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,Z3321⟩,⟨⟨Z387,Z4897,Z387,Z387⟩,⟨(R u126 Z1541 126),Z5726,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2440 107),Z6900,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3568⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,Z6022,Z1788,Z1788⟩,⟨(R Z2664 u123 123),(R Z7293 u16 16),(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3824⟩,⟨⟨Z976,(R (R Z5232 u56 56) u120 120),Z976,Z976⟩,⟨Z1953,Z6506,Z1953,Z1953⟩,⟨(R u57 Z2948 57),(R Z7562 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4191 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z986,Z5260,Z986,Z986⟩,⟨(R Z1971 u98 98),(R (R Z6538 u28 28) u98 98),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u121 Z2962 121),(R (R Z7589 u28 28) u98 98),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4579 u42 42) u56 56) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5511 u42 42),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R Z6791 u16 16),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,Z3333⟩,⟨⟨(R u65 Z421 65),(R (R Z4907 u78 78) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1557,(R (R Z5740 u56 56) u120 120),Z1557,Z1557⟩,⟨Z2459,(R Z6932 u16 16),Z2459,Z2459⟩,Z3593⟩,⟨⟨(R u71 Z739 71),(R (R Z5063 u42 42) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u107 Z1793 107),Z6046,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2670,(R (R Z7303 u16 16) u108 108),Z2670,Z2670⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4274 u42 42) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),Z5302,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1997 7),Z6650,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7709 u98 98),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),Z4691,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5563 u56 56) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2320,Z6820,Z2320,Z2320⟩,Z3388⟩,⟨⟨(R Z490 u90 90),(R Z4935 u78 78),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u91 Z1592 91),(R Z5773 u42 42),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2504,(R Z7023 u108 108),Z2504,Z2504⟩,Z3641⟩,⟨⟨Z809,(R (R Z5105 u42 42) u84 84),Z809,Z809⟩,⟨Z1826,Z6158,Z1826,Z1826⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7407 u16 16) u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4382 u42 42),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1105,Z1105⟩,⟨Z2057,Z6726,Z2057,Z2057⟩,⟨(R u126 Z3205 126),(R (R Z7764 u28 28) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4762 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1372 91),(R (R Z5640 u56 56) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u62 Z2358 62),(R Z6861 u98 98),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3458⟩,⟨⟨Z589,(R (R Z4981 u42 42) u78 78),Z589,Z589⟩,⟨Z1651,Z5838,Z1651,Z1651⟩,⟨Z2581,(R Z7097 u28 28),Z2581,Z2581⟩,Z3732⟩,⟨⟨Z864,(R (R Z5150 u42 42) u84 84),Z864,Z864⟩,⟨Z1863,Z6354,Z1863,Z1863⟩,⟨(R u62 Z2792 62),(R (R Z7457 u16 16) u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4067 u78 78)⟩⟩,⟨⟨⟨Z162,(R (R Z4504 u56 56) u120 120),Z162,Z162⟩,⟨Z1129,(R (R Z5380 u42 42) u90 90),Z1129,Z1129⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6757 u75 75),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3263 u123 123) u125 125),Z7834,(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4853,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1472 u30 30),(R (R Z5695 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2426 u43 43),Z6889,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3528⟩,⟨⟨(R Z650 u78 78),(R Z5030 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1706 u98 98),(R Z5962 u75 75),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2635,(R (R (R Z7198 u16 16) u75 75) u108 108),Z2635,Z2635⟩,Z3776⟩,⟨⟨(R Z938 u27 27),(R (R (R Z5191 u56 56) u84 84) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 Z1914 117),Z6422,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2868,(R Z7491 u28 28),Z2868,Z2868⟩,(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4215 u42 42),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z996 u28 28),(R Z5269 u42 42),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1975 u98 98),(R Z6562 u28 28),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7593 u28 28) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4627,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),Z5534,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2261,(R Z6796 u28 28),Z2261,Z2261⟩,Z3353⟩,⟨⟨(R Z436 u75 75),(R (R Z4913 u78 78) u84 84),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1579 u27 27),(R (R Z5750 u56 56) u120 120),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z6942 u16 16) u108 108),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3611⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1799 107),Z6094,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2681,(R (R Z7358 u28 28) u108 108),Z2681,Z2681⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4292 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R Z5327 u90 90),Z1079,Z1079⟩,⟨(R u71 Z2013 71),(R Z6691 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3123 u108 108),(R (R Z7742 u28 28) u98 98),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4700 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1244 57),Z5576,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2330,Z6832,Z2330,Z2330⟩,Z3415⟩,⟨⟨(R Z515 u43 43),(R (R (R Z4942 u42 42) u78 78) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1603,(R Z5778 u42 42),Z1603,Z1603⟩,⟨(R u57 Z2509 57),(R Z7040 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩,⟨⟨(R u1 Z817 1),(R Z5116 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,(R Z6178 u75 75),Z1830,Z1830⟩,⟨(R u117 Z2757 117),(R (R Z7415 u16 16) u98 98),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4404,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1114,Z1114⟩,⟨Z2069,Z6735,Z2069,Z2069⟩,⟨(R u126 Z3209 126),(R Z7792 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4774 u42 42),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),Z5657,(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨(R u126 Z2377 126),Z6869,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3500⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R Z5004 u78 78),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨Z1655,Z5846,Z1655,Z1655⟩,⟨Z2599,(R Z7149 u98 98),Z2599,Z2599⟩,Z3739⟩,⟨⟨Z879,(R (R Z5155 u42 42) u84 84),Z879,Z879⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6370 u98 98),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u126 Z2815 126),(R (R (R Z7464 u16 16) u98 98) u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4083 u42 42) u78 78)⟩⟩,⟨⟨⟨Z166,Z4523,Z166,Z166⟩,⟨(R u7 Z1139 7),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6766,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3302 126),(R Z7843 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4863 u42 42),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1495 u125 125),(R (R Z5705 u56 56) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2430,(R Z6893 u98 98),Z2430,Z2430⟩,Z3534⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z5035 u78 78),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R Z1734 u42 42),Z5986,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2646,(R (R Z7217 u28 28) u75 75),Z2646,Z2646⟩,Z3784⟩,⟨⟨(R u91 Z954 91),(R Z5201 u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1927,Z6450,Z1927,Z1927⟩,⟨(R u57 Z2939 57),(R Z7512 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4151 u42 42) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4232,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1049 u53 53),(R Z5275 u42 42),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1984 7),Z6594,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7609 u98 98),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z268,Z4651,Z268,Z268⟩,⟨Z1203,Z5540,Z1203,Z1203⟩,⟨(R (R Z2266 u42 42) u43 43),Z6806,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,Z3372⟩,⟨⟨Z457,(R (R Z4919 u78 78) u84 84),Z457,Z457⟩,⟨Z1583,(R Z5763 u42 42),Z1583,Z1583⟩,⟨Z2488,(R Z6961 u28 28),Z2488,Z2488⟩,Z3616⟩,⟨⟨Z801,(R (R Z5075 u84 84) u90 90),Z801,Z801⟩,⟨Z1818,Z6122,Z1818,Z1818⟩,⟨Z2694,(R Z7393 u108 108),Z2694,Z2694⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1089,(R Z5334 u90 90),Z1089,Z1089⟩,⟨(R u71 Z2021 71),Z6710,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z3181 62),(R Z7749 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4724 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1279 121),(R (R Z5595 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2342 u125 125),(R Z6843 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3427⟩,⟨⟨Z546,(R (R Z4947 u78 78) u90 90),Z546,Z546⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z5787 u42 42) u56 56) u120 120),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z7070 u16 16),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩,⟨⟨(R u65 Z845 65),(R (R Z5128 u42 42) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,Z6286,Z1834,Z1834⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7427 u16 16),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,(R Z4010 u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4427,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R Z5367 u90 90),Z1119,Z1119⟩,⟨Z2078,Z6742,Z2078,Z2078⟩,⟨(R Z3232 u64 64),(R (R Z7804 u98 98) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4793 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1430 91),(R Z5671 u42 42),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u126 Z2388 126),Z6875,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3506⟩,⟨⟨Z615,(R Z5010 u78 78),Z615,Z615⟩,⟨Z1659,Z5856,Z1659,Z1659⟩,⟨(R Z2611 u98 98),Z7160,(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3755⟩,⟨⟨Z909,(R Z5172 u84 84),Z909,Z909⟩,⟨Z1893,Z6390,Z1893,Z1893⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z7479 u16 16) u108 108),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,(R Z4099 u78 78)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4558 u42 42),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1146 7),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z6780 u16 16),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,Z3317⟩,⟨⟨(R u71 Z369 71),(R (R Z4880 u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1499 u125 125),(R (R (R Z5714 u42 42) u56 56) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2435,(R Z6897 u108 108),Z2435,Z2435⟩,Z3563⟩,⟨⟨Z705,(R (R (R Z5044 u56 56) u78 78) u120 120),Z705,Z705⟩,⟨(R Z1738 u42 42),Z6002,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2660 u123 123),(R (R Z7279 u75 75) u108 108),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3821⟩,⟨⟨Z971,Z5224,Z971,Z971⟩,⟨Z1937,(R Z6494 u28 28),Z1937,Z1937⟩,⟨(R u57 Z2944 57),(R Z7518 u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4251,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1056 117),Z5292,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1992 7),(R Z6626 u98 98),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,(R Z7683 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z292,(R (R Z4682 u56 56) u120 120),Z292,Z292⟩,⟨Z1222,(R (R (R Z5548 u42 42) u56 56) u120 120),Z1222,Z1222⟩,⟨Z2310,Z6812,Z2310,Z2310⟩,Z3380⟩,⟨⟨Z481,(R (R Z4927 u42 42) u78 78),Z481,Z481⟩,⟨Z1588,(R Z5768 u42 42),Z1588,Z1588⟩,⟨Z2500,(R (R Z6993 u28 28) u98 98),Z2500,Z2500⟩,Z3632⟩,⟨⟨(R Z805 u78 78),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1822,(R Z6138 u98 98),Z1822,Z1822⟩,⟨(R Z2713 u120 120),(R (R Z7403 u16 16) u98 98),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4371,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1098 u30 30),(R Z5341 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2041,Z6722,Z2041,Z2041⟩,⟨(R u126 Z3201 126),(R Z7754 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4751 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z5614 u42 42) u56 56) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2347 u125 125),(R Z6857 u98 98),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3451⟩,⟨⟨Z561,(R Z4968 u78 78),Z561,Z561⟩,⟨Z1643,(R (R Z5825 u56 56) u120 120),Z1643,Z1643⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7080 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3691⟩,⟨⟨(R u65 Z853 65),(R Z5142 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1838,(R Z6322 u16 16),Z1838,Z1838⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z7446 u16 16) u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R (R Z4038 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4448,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1125,(R (R Z5374 u42 42) u90 90),Z1125,Z1125⟩,⟨(R Z2082 u120 120),(R Z6750 u75 75),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3257,(R (R Z7813 u98 98) u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z338 7),(R Z4828 u42 42),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1461,Z5685,Z1461,Z1461⟩,⟨Z2403,Z6885,Z2403,Z2403⟩,Z3517⟩,⟨⟨Z644,(R (R (R (R Z5018 u42 42) u56 56) u78 78) u120 120),Z644,Z644⟩,⟨(R u65 Z1698 65),(R (R Z5867 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2620,(R (R Z7188 u16 16) u75 75),Z2620,Z2620⟩,Z3760⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5180 u56 56) u84 84) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1902,(R Z6409 u28 28),Z1902,Z1902⟩,⟨(R u117 Z2863 117),(R (R Z7484 u16 16) u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4567 u42 42),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1161 71),(R Z5411 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2226 107),(R Z6786 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3322⟩,⟨⟨(R u1 Z389 1),(R (R Z4901 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5729 u56 56) u120 120),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u107 Z2444 107),Z6918,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3569⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5055 u56 56) u78 78) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1789 u43 43),Z6026,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2665 u123 123),(R Z7295 u16 16),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3825⟩,⟨⟨Z977,Z5233,Z977,Z977⟩,⟨Z1954,Z6514,Z1954,Z1954⟩,⟨(R u121 Z2951 121),(R Z7568 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26849 ok26849)
