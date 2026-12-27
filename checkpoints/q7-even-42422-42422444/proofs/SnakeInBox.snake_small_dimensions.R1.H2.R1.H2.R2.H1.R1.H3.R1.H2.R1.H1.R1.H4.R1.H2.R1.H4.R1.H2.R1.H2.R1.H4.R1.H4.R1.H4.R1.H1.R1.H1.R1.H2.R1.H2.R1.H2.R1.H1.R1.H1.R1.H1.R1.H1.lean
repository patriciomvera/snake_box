import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s31160 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100066027552779) (lf 13154844740) (lf 90117)) (node (lf 1400875) (lf 136349911810088) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 8855446056262632734764) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974965) (lf 8634058127770183745620) (lf 974965) (lf 974965))) (node (node (lf 1206988890464952330) (lf 126453166161984) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 62125695639569) (lf 123158993797216) (lf 62125695639569) (lf 62125695639569)) (node (lf 14295916741) (lf 8855464076158700388406) (lf 14295916741) (lf 14295916741)) (node (lf 3449251) (lf 10738425888) (lf 3449251) (lf 3449251))) (node (node (lf 47830433718291) (lf 1117024658043895920) (lf 47830433718291) (lf 47830433718291)) (node (lf 4094124077) (lf 981886979388424232) (lf 4094124077) (lf 4094124077)) (node (lf 53332689952801) (lf 954873077803057216) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309887) (lf 7453178237092054122508) (lf 3309887) (lf 3309887))) (node (node (lf 1318945) (lf 1116994970222805016) (lf 1318945) (lf 1318945)) (node (lf 8412670172896167501956) (lf 8412535047308448284716) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 109412288176133265261609002) (lf 8855392028460266979400) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3408241) (lf 8191246163922941165590) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1597603) (lf 109960223064104) (lf 8191291228506517274698) (lf 1597603)) (node (lf 8633913991695749628042) (lf 100066027634742) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966972615) (lf 9150422830154240180278) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 1080983764853276758) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 1008916277022687304) (lf 1187975) (lf 1187975)) (node (lf 1466515) (lf 128653330301014) (lf 1466515) (lf 1466515)) (node (lf 16644735176) (lf 1116994970222854202) (lf 16644735176) (lf 16644735176)) (node (lf 3244303) (lf 101164196724744) (lf 3244303) (lf 3244303))) (node (node (lf 1261025489527685128) (lf 136349911810072) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 35738356162593) (lf 112163608395816) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778806339) (lf 131955086458944) (lf 6778806339) (lf 6778806339)) (node (lf 3178833) (lf 10066509844) (lf 3178833) (lf 3178833))) (node (node (lf 2886000675) (lf 116561923440664) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 954857684640202796) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584194605) (lf 8855446071655795523656) (lf 7584194605) (lf 7584194605)) (node (lf 3473785) (lf 8191147090228696973344) (lf 3473785) (lf 3473785)))) (node (node (node (lf 882795696314450053) (lf 981879285827190828) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 97318390243469) (lf 102265051070522) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178579145) (lf 8633977046484216512566) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023607) (lf 8855491117547673960538) (lf 2023607) (lf 2023607))) (node (node (lf 2214731789) (lf 128656551526411) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091763) (lf 1080990364876013670) (lf 105015777091763) (lf 105015777091763)) (node (lf 990912328639266970) (lf 1080976073238118458) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211553) (lf 6272631650169745866760) (lf 3211553) (lf 3211553))) (node (node (lf 8043492070650799079562) (lf 819749693805658136) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235342531) (lf 136353133035560) (lf 15235342531) (lf 15235342531)) (node (lf 13134604257418382426180) (lf 1008926169741606976) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3440987) (lf 13153894420) (lf 3440987) (lf 3440987))) (node (node (lf 55528357437477) (lf 125351037157400) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175328513094792527882) (lf 8855337969871575646252) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856929839) (lf 1053958874728317012) (lf 62129856929839) (lf 62129856929839)) (node (lf 116557292929035) (lf 828759099465662500) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 79174032212100) (lf 954865384912748602) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879702695) (lf 128653330300992) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 9150539923744552026166) (lf 5839167571) (lf 5839167571)) (node (lf 892989) (lf 9150639029324633423974) (lf 892989) (lf 892989))) (node (node (lf 14027202705) (lf 1026943869403299936) (lf 14027202705) (lf 14027202705)) (node (lf 34638576115755) (lf 1116987273641295912) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826911) (lf 8855419042361449857082) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 104462731952136) (lf 3457325) (lf 3457325))) (node (node (lf 6375612447) (lf 1008906378532012056) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 1035951066443415592) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219110) (lf 1080992560946430016) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506533) (lf 6493992586751244533782) (lf 3506533) (lf 3506533))) (node (node (lf 56628003266595) (lf 1080990361923141656) (lf 56628003266595) (lf 56628003266595)) (node (lf 130306155323595) (lf 8634031084182186917932) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856716849) (lf 1053965471798083680) (lf 62129856716849) (lf 62129856716849)) (node (lf 4295163915) (lf 122056931524646) (lf 4295163915) (lf 4295163915))))) (node (node (node (node (lf 1138821) (lf 109961632350215) (lf 14899675230) (lf 1138821)) (node (lf 58827831894059) (lf 900814493943660588) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449747535) (lf 8855473077860397006892) (lf 7449747535) (lf 7449747535)) (node (lf 1007715) (lf 8486511196778003169364) (lf 1007715) (lf 1007715))) (node (node (lf 112711552868493) (lf 131950724382784) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030833297) (lf 131955086819440) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641372183) (lf 9150620988537844842550) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 882802292242808880) (lf 3383707) (lf 3383707))) (node (node (lf 84023517438318590189256710) (lf 100066027552792) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356244535) (lf 1080966172666970152) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457250336) (lf 1026930672914726976) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3440961) (lf 91268860657676) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293657) (lf 123151745286168) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630687899719) (lf 7379535393577343860780) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411962027) (lf 1053952271081717832) (lf 131407411962027) (lf 131407411962027)) (node (lf 3539313) (lf 122055857782806) (lf 3539313) (lf 3539313)))) (node (node (node (lf 2483101701) (lf 119855827861544) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 100066027814966) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192783) (lf 100061330014262) (lf 62128917192783) (lf 62128917192783)) (node (lf 958549) (lf 1080989262411497558) (lf 958549) (lf 958549))) (node (node (lf 1302667) (lf 116561923858516) (lf 1302667) (lf 1302667)) (node (lf 12416606373) (lf 1026940572277702746) (lf 12416606373) (lf 12416606373)) (node (lf 51133398212635) (lf 8043681238323460374586) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195157) (lf 6493929528659879837704) (lf 3195157) (lf 3195157))) (node (node (lf 50031738707987) (lf 4295295000) (lf 50031738707987) (lf 50031738707987)) (node (lf 11806208975238779502624) (lf 1008916274136809512) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15772459235) (lf 1008922871206674496) (lf 15772459235) (lf 15772459235)) (node (lf 3375445) (lf 936836688792256532) (lf 3375445) (lf 3375445))) (node (node (lf 11476967587) (lf 125358016593944) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614661) (lf 1026915279751872556) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726093) (lf 9150611991234194735176) (lf 15906726093) (lf 15906726093)) (node (lf 3219847) (lf 12349341728) (lf 3219847) (lf 3219847)))) (node (node (node (lf 319495) (lf 1116987274648551468) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 1035930179346415674) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178579089) (lf 981896881167351862) (lf 132505178579089) (lf 132505178579089)) (node (lf 206716307161204) (lf 8634103170363527299168) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3288473609) (lf 116557292945492) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091735) (lf 1117024659453182064) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321749) (lf 8265096210403906191418) (lf 6510321749) (lf 6510321749)) (node (lf 3211559) (lf 6494001586253917896712) (lf 3211559) (lf 3211559))) (node (node (lf 88521223397517) (lf 112161729118232) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 1026937269984591912) (lf 1613893) (lf 1613893)) (node (lf 13134604257418382180388) (lf 1117012562409111616) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3318163) (lf 7453178242589612261398) (lf 3318163) (lf 3318163))) (node (node (lf 125905692565667) (lf 1026940568519524376) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 981896880496263212) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175194347) (lf 123158993305686) (lf 16175194347) (lf 16175194347)) (node (lf 10470121496) (lf 122056797306916) (lf 10470121496) (lf 10470121496)))) (node (node (node (lf 109960827576454) (lf 1116994971498381370) (lf 109960827576454) (lf 109960827576454)) (node (lf 12819226795) (lf 954873082634993736) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 1116992771199778870) (lf 14295916739) (lf 14295916739)) (node (lf 1933532) (lf 891787501265010696) (lf 1933532) (lf 1933532))) (node (node (lf 1812111379) (lf 1053965467167572064) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550600218) (lf 954863182198259752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232909938767) (lf 8634085135074296856634) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359031) (lf 114358336749576) (lf 3359031) (lf 3359031))) (node (node (lf 4228112407) (lf 1080963973643681816) (lf 4228112407) (lf 4228112407)) (node (lf 125908377215173) (lf 1053967664244621352) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726941383) (lf 112163608510536) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424615) (lf 91269531746326) (lf 3424615) (lf 3424615))) (node (node (lf 1035923583015338118) (lf 94568469332008) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301381) (lf 1008900880974135340) (lf 121510062301381) (lf 121510062301381)) (node (lf 13577312605488510795824) (lf 1080989268585611364) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 9060401176) (lf 12349423658) (lf 9060401176) (lf 9060401176))))) (node (node (node (node (lf 1204359) (lf 123155772399712) (lf 114361960628286) (lf 1204359)) (node (lf 129204361732267) (lf 981879287236476972) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989319) (lf 9150666019036560490540) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 8634103163766457532500) (lf 811059) (lf 811059))) (node (node (lf 112711552966797) (lf 112163608395787) (lf 112711552966797) (lf 112711552966797)) (node (lf 131953275027600) (lf 1008922875233304660) (lf 131953275027600) (lf 131953275027600)) (node (lf 12618104422856248573974) (lf 900822184887844922) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3326217) (lf 1507451) (lf 3326217) (lf 3326217))) (node (node (lf 100065692762246) (lf 13691486232) (lf 100065692762246) (lf 100065692762246)) (node (lf 35738356211743) (lf 116553870213160) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101321377) (lf 1117002666804314176) (lf 15101321377) (lf 15101321377)) (node (lf 3547567) (lf 7305793435686459179020) (lf 3547567) (lf 3547567))) (node (node (lf 123705863954589) (lf 136347495432216) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217785703672605851654) (lf 8264979109117012951084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071986469458493610) (lf 8412697192288196706376) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3473779) (lf 828752502127362080) (lf 3473779) (lf 3473779)))) (node (node (node (lf 4630683653) (lf 131950455947304) (lf 4630683653) (lf 4630683653)) (node (lf 33538393350181) (lf 1035927980323160118) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396716465226540187664) (lf 1080963973643763766) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121147447) (lf 1080992560946430038) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433735) (lf 123158993305607) (lf 1433735) (lf 1433735)) (node (lf 1458340) (lf 1026943870812586080) (lf 1458340) (lf 1458340)) (node (lf 104576584816600607743361050) (lf 8633977048683239768122) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227927) (lf 82472499068936) (lf 3227927) (lf 3227927))) (node (node (lf 102815008792731) (lf 5771690008) (lf 102815008792731) (lf 102815008792731)) (node (lf 4765294659) (lf 1117002666804314152) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 1117009263874179136) (lf 15504007363) (lf 15504007363)) (node (lf 3490133) (lf 792723697592205332) (lf 3490133) (lf 3490133))) (node (node (lf 12013854883) (lf 136353133035544) (lf 12013854883) (lf 12013854883)) (node (lf 13490512009) (lf 1116987273641459756) (lf 13490512009) (lf 13490512009)) (node (lf 16175177901) (lf 8855491107652069310536) (lf 16175177901) (lf 16175177901)) (node (lf 3441021) (lf 108862389141536) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1368199) (lf 900819990092513334) (lf 1368199) (lf 1368199)) (node (lf 1062946280693858444) (lf 109961632350272) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353681) (lf 1080976072969682998) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712122552) (lf 9150621011627589025888) (lf 16712122552) (lf 16712122552))) (node (node (lf 10805715085) (lf 1053958870097805396) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925142) (lf 112161729118248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853149) (lf 9150539925943575281722) (lf 14832853149) (lf 14832853149)) (node (lf 3457321) (lf 91268592222216) (lf 3457321) (lf 3457321))) (node (node (lf 120957017759898) (lf 1026915279751708696) (lf 120957017759898) (lf 120957017759898)) (node (lf 55531042021381) (lf 123151745466408) (lf 55531042021381) (lf 55531042021381)) (node (lf 129757741859012) (lf 1080987063388209216) (lf 129757741859012) (lf 129757741859012)) (node (lf 3440993) (lf 828750302432985110) (lf 3440993) (lf 3440993))) (node (node (lf 15369281669) (lf 1035951066443415576) (lf 15369281669) (lf 15369281669)) (node (lf 129207314768067) (lf 1053954474534322220) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175194287) (lf 1008926176989413466) (lf 16175194287) (lf 16175194287)) (node (lf 9328459800) (lf 7305703377987562766374) (lf 9328459800) (lf 9328459800)))) (node (node (node (lf 614411) (lf 13690732555) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 1026930676673052744) (lf 16040583343) (lf 16040583343)) (node (lf 981901281160872082) (lf 9150566945342316298294) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16510730462) (lf 792716005641420822) (lf 16510730462) (lf 16510730462))) (node (node (lf 14161207443) (lf 1053967666190827620) (lf 14161207443) (lf 14161207443)) (node (lf 105015911211163) (lf 1053942375476805672) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321435) (lf 8634103149472806371386) (lf 15101321435) (lf 15101321435)) (node (lf 3359035) (lf 5903633720499123699724) (lf 3359035) (lf 3359035))) (node (node (lf 12819112095) (lf 112162668757016) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289221) (lf 1117021358502264872) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720846502) (lf 1035940077903855688) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391851) (lf 96767089967126) (lf 3391851) (lf 3391851))) (node (node (lf 26940786663461) (lf 109961632350248) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323533) (lf 8265123224305089069100) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192107185) (lf 1080992567120494698) (lf 132507192107185) (lf 132507192107185)) (node (lf 125353386082328) (lf 104465416306736) (lf 125353386082328) (lf 125353386082328))))) (node (node (node (node (lf 1335435) (lf 94567328481320) (lf 7674755370644922777670) (lf 1335435)) (node (lf 6862972516324592599178) (lf 1053936881274535980) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 7822257256844736544822) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 9150639019429028773972) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980976582794) (lf 981894675969933319) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11289668611578869858322) (lf 1080980469271363668) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16711950537) (lf 1008908577555349562) (lf 16711950537) (lf 16711950537)) (node (lf 3293453) (lf 6493884492663606050824) (lf 3293453) (lf 3293453))) (node (node (lf 13745439023113) (lf 125354795368472) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325087) (lf 125351036977192) (lf 12819325087) (lf 12819325087)) (node (lf 1013431976714698912) (lf 123158993305664) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211591) (lf 792716001010696212) (lf 3211591) (lf 3211591))) (node (node (lf 123156108132508) (lf 1026930672914726936) (lf 123156108132508) (lf 123156108132508)) (node (lf 1035937878814244998) (lf 8855274919476792344620) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584194667) (lf 9150566955237920948296) (lf 7584194667) (lf 7584194667)) (node (lf 3375481) (lf 91270202834976) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221568645) (lf 112161729863724) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307602444) (lf 102265050890298) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 132505178595533) (lf 900819986804178998) (lf 132505178595533) (lf 132505178595533)) (node (lf 2040055) (lf 8634085152666482901082) (lf 2040055) (lf 2040055))) (node (node (lf 1695919) (lf 125358016880740) (lf 1695919) (lf 1695919)) (node (lf 11437260579116744491030) (lf 1117015863360159840) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610245001371) (lf 981896881435787322) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 828750301493461000) (lf 3162395) (lf 3162395))) (node (node (lf 120409073885339) (lf 126450682626072) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161584323) (lf 123158993305640) (lf 14161584323) (lf 14161584323)) (node (lf 8634112179769926238370) (lf 126450683002944) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424599) (lf 11140382740) (lf 3424599) (lf 3424599))) (node (node (lf 1351717) (lf 1026937269984591896) (lf 1351717) (lf 1351717)) (node (lf 14027399305) (lf 8043681230626878980140) (lf 14027399305) (lf 14027399305)) (node (lf 8855504637150434525356) (lf 981901280690258004) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3383707) (lf 130852622024736) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40134926082057) (lf 1053942377691824182) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228243499) (lf 119857237147712) (lf 4228243499) (lf 4228243499)) (node (lf 8855446076609906966672) (lf 8412670160794827784246) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1007725) (lf 9150621013826612281444) (lf 1007725) (lf 1007725))) (node (node (lf 11879456905) (lf 131950455947350) (lf 11879456905) (lf 11879456905)) (node (lf 16711622839) (lf 1008900880973791272) (lf 16711622839) (lf 16711622839)) (node (lf 14832804045) (lf 1116994970223034426) (lf 14832804045) (lf 14832804045)) (node (lf 3309867) (lf 828759097586614280) (lf 3309867) (lf 3309867))) (node (node (lf 1302559) (lf 100059853537304) (lf 1302559) (lf 1302559)) (node (lf 117111478853827) (lf 1026940568519524392) (lf 117111478853827) (lf 117111478853827)) (node (lf 129757741613220) (lf 1080989262411497536) (lf 129757741613220) (lf 129757741613220)) (node (lf 3375461) (lf 8191075027137100775446) (lf 3375461) (lf 3375461))) (node (node (lf 30239724216359) (lf 1035953265466703896) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058123378647646346) (lf 8043735273822407524396) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911055) (lf 1080983771027472474) (lf 16040911055) (lf 16040911055)) (node (lf 100059182202891) (lf 12349390886) (lf 100059182202891) (lf 100059182202891)))) (node (node (node (lf 1663115) (lf 123154362794048) (lf 1663115) (lf 1663115)) (node (lf 62125695672361) (lf 1117002669220626504) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544308438262509879316) (lf 8855446061760190873654) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 135255903944894) (lf 10067337238) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 46730922074131) (lf 1117019160485757030) (lf 46730922074131) (lf 46730922074131)) (node (lf 104466155389082) (lf 900822184887795752) (lf 104466155389082) (lf 104466155389082)) (node (lf 14967070927) (lf 8855491099955487916090) (lf 14967070927) (lf 14967070927)) (node (lf 3522875) (lf 6493929530858903093260) (lf 3522875) (lf 3522875))) (node (node (lf 14966579355) (lf 1026922976333217816) (lf 14966579355) (lf 14966579355)) (node (lf 7822338331541218279556) (lf 7379517379178834346028) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870067985174806694) (lf 8043735289215570313288) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539307) (lf 7305793441184017317910) (lf 3539307) (lf 3539307))) (node (node (lf 1333091880732508196) (lf 123155772080168) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8117504253868195217548) (lf 9150566939844758159404) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507124990128) (lf 1026937269984608340) (lf 132507124990128) (lf 132507124990128)) (node (lf 131950455947288) (lf 114361021104176) (lf 131950455947288) (lf 131950455947288)))))) (node (node (node (node (node (lf 286725) (lf 100066028249142) (lf 13289062470) (lf 286725)) (node (lf 32438747504683) (lf 819749700650844204) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465227) (lf 8634103141776224976940) (lf 5436465227) (lf 5436465227)) (node (lf 1007735) (lf 8855419056655101018196) (lf 1007735) (lf 1007735))) (node (node (lf 95117487743109) (lf 128651921014848) (lf 95117487743109) (lf 95117487743109)) (node (lf 62126769446929) (lf 125358017052772) (lf 62126769446929) (lf 62126769446929)) (node (lf 14832804037) (lf 9150611981338590085174) (lf 14832804037) (lf 14832804037)) (node (lf 3482023) (lf 792724802137096230) (lf 3482023) (lf 3482023))) (node (node (lf 47830836387863) (lf 1117024658312331376) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362575917) (lf 1008908577555300392) (lf 4362575917) (lf 4362575917)) (node (lf 53332555735073) (lf 109956934729792) (lf 53332555735073) (lf 53332555735073)) (node (lf 3350935) (lf 7674566187574735667212) (lf 3350935) (lf 3350935))) (node (node (lf 35736342749209) (lf 109955995140120) (lf 35736342749209) (lf 35736342749209)) (node (lf 1630279) (lf 8633895976193365557292) (lf 1630279) (lf 1630279)) (node (lf 109412288167125515646877738) (lf 9150539933640156676168) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3441009) (lf 108861718052886) (lf 3441009) (lf 3441009)))) (node (node (node (lf 7158066364012550996100) (lf 13691314216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 900819991501799478) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 900819985864589366) (lf 16040714439) (lf 16040714439)) (node (lf 135255098540210) (lf 1117012562409111638) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1302673) (lf 1026930675532202056) (lf 1302673) (lf 1302673)) (node (lf 12550856883) (lf 131951865233494) (lf 12550856883) (lf 12550856883)) (node (lf 16644833480) (lf 918844287629197370) (lf 16644833480) (lf 16644833480)) (node (lf 3260687) (lf 999873890375335944) (lf 3260687) (lf 3260687))) (node (node (lf 1261025489527668744) (lf 94560953106456) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 35738221944865) (lf 954873077803057192) (lf 35738221944865) (lf 35738221944865)) (node (lf 7181492323) (lf 136353133035584) (lf 7181492323) (lf 7181492323)) (node (lf 3211601) (lf 747685501624123412) (lf 3211601) (lf 3211601))) (node (node (lf 3422871587) (lf 13690912792) (lf 3422871587) (lf 3422871587)) (node (lf 40136939708425) (lf 94563771875372) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 8486529204579442917448) (lf 7315693613) (lf 7315693613)) (node (lf 3506553) (lf 96767761055776) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1105927) (lf 1008900883591462956) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 981886983817871418) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724066449) (lf 8855337975369133785142) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577781943) (lf 9150639022727563657306) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473613) (lf 128656551796842) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 1117019161895043174) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 1117004870257147962) (lf 1810525) (lf 1810525)) (node (lf 3244321) (lf 6493992579054663139336) (lf 3244321) (lf 3244321))) (node (node (lf 8043618172539944263818) (lf 837764092583575576) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161633475) (lf 116554004594728) (lf 14161633475) (lf 14161633475)) (node (lf 13134604257418382426148) (lf 1026940568519524416) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3473755) (lf 13288128532) (lf 3473755) (lf 3473755))) (node (node (lf 55528088969221) (lf 128649974693912) (lf 55528088969221) (lf 55528088969221)) (node (lf 113813212455107) (lf 9150485875051465343020) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076833871) (lf 1080980472492589140) (lf 61030076833871) (lf 61030076833871)) (node (lf 9060401163) (lf 96768029491236) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 900799099506311300) (lf 981886982677020730) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819243183) (lf 131951865233472) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 1035927976699150390) (lf 6107603027) (lf 6107603027)) (node (lf 761917) (lf 9150666053121420951658) (lf 761917) (lf 761917))) (node (node (lf 7674638256168252833928) (lf 1026943869671735392) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638576050203) (lf 837769590141796392) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 9150566947541339553850) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522861) (lf 107761266884616) (lf 3522861) (lf 3522861))) (node (node (lf 2080595991) (lf 1026920777309929496) (lf 2080595991) (lf 2080595991)) (node (lf 117111747322053) (lf 1053965465221333032) (lf 117111747322053) (lf 117111747322053)) (node (lf 13208400238163494748198) (lf 1117021358502264896) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539301) (lf 90170020102166) (lf 3539301) (lf 3539301))) (node (node (lf 88858040197222780681601030) (lf 1080992560946429976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793849541) (lf 8855392013067104190508) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129722499121) (lf 1080987069562355808) (lf 62129722499121) (lf 62129722499121)) (node (lf 109960223064088) (lf 130853024677926) (lf 109960223064088) (lf 109960223064088))))) (node (node (node (node (lf 1204357) (lf 109961632866376) (lf 15973417070) (lf 1204357)) (node (lf 58827831861283) (lf 112161730035756) (lf 58827831861283) (lf 58827831861283)) (node (lf 5302214727) (lf 9150620983040286703660) (lf 5302214727) (lf 5302214727)) (node (lf 1007699) (lf 8634085149367948017748) (lf 1007699) (lf 1007699))) (node (node (lf 95118293049477) (lf 136348502523968) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318457409680) (lf 136353133330552) (lf 97318457409680) (lf 97318457409680)) (node (lf 65426780905495) (lf 8855491097756464660534) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178761) (lf 11812118576) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279781031942) (lf 102265050841112) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244527) (lf 1116994970222805032) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401323032608) (lf 1035937872303685696) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3473729) (lf 93467883945996) (lf 3473729) (lf 3473729))) (node (node (lf 53330676293649) (lf 125351036977176) (lf 53330676293649) (lf 53330676293649)) (node (lf 56630687883331) (lf 918836590108164140) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407411765419) (lf 1080973869248593992) (lf 131407411765419) (lf 131407411765419)) (node (lf 3359091) (lf 90170288537626) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630585349) (lf 123154362794024) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416811) (lf 981884784794615862) (lf 59926672416811) (lf 59926672416811)) (node (lf 62128917192777) (lf 1008906378532094006) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023543) (lf 1117018059967332438) (lf 2023543) (lf 2023543))) (node (node (lf 1433739) (lf 13691314262) (lf 1433739) (lf 1433739)) (node (lf 12349489316) (lf 1035947771532460122) (lf 12349489316) (lf 12349489316)) (node (lf 52232909840411) (lf 8265042167208377647162) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 828744803935240200) (lf 3227925) (lf 3227925))) (node (node (lf 10404224882845061103626) (lf 109955994943512) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1441187619047604256) (lf 1026930672914726952) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789635) (lf 1026937269984591936) (lf 15369789635) (lf 15369789635)) (node (lf 3391829) (lf 999887084514967572) (lf 3391829) (lf 3391829))) (node (node (lf 12013838499) (lf 126457528238104) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 1035922479140831276) (lf 13490512069) (lf 13490512069)) (node (lf 15906726061) (lf 8634112164368642523208) (lf 15906726061) (lf 15906726061)) (node (lf 3375485) (lf 107762877497376) (lf 3375485) (lf 3375485)))) (node (node (node (lf 581639) (lf 100064618348598) (lf 581639) (lf 581639)) (node (lf 1062946280693907620) (lf 1053944577855930426) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353737) (lf 1008918478931623990) (lf 132506252353737) (lf 132506252353737)) (node (lf 206716307161204) (lf 8855464099248444571744) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5435957257) (lf 1008922873824018516) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841255) (lf 819749693805658152) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305051) (lf 8412670162993851039802) (lf 15101305051) (lf 15101305051)) (node (lf 3227943) (lf 828753600028393480) (lf 3227943) (lf 3227943))) (node (node (lf 121506840682651) (lf 954857684640038936) (lf 121506840682651) (lf 121506840682651)) (node (lf 46734143692867) (lf 1053958868151468072) (lf 46734143692867) (lf 46734143692867)) (node (lf 130307497681061) (lf 1026943867054456896) (lf 130307497681061) (lf 130307497681061)) (node (lf 3342687) (lf 84672461881366) (lf 3342687) (lf 3342687))) (node (node (lf 15369281699) (lf 1053962166686400536) (lf 15369281699) (lf 15369281699)) (node (lf 129206375243971) (lf 1008918478260535340) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090799) (lf 125358016594006) (lf 132507192090799) (lf 132507192090799)) (node (lf 2684551175) (lf 130852890460196) (lf 2684551175) (lf 2684551175)))) (node (node (node (lf 106507) (lf 109960223064128) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 109961632464968) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 8265123229802647207990) (lf 14295916691) (lf 14295916691)) (node (lf 16577847487) (lf 999873892322099208) (lf 16577847487) (lf 16577847487))) (node (node (lf 1812127763) (lf 1053965465221333003) (lf 1812127763) (lf 1812127763)) (node (lf 94905178115550791936065562) (lf 1008906378532012072) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12913153249393756454942) (lf 8855446063959214129210) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3408183) (lf 122054918258696) (lf 3408183) (lf 3408183))) (node (node (lf 6375596055) (lf 1116992771199516696) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853765) (lf 1080989262411497512) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805726941351) (lf 981896882375311432) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457383) (lf 6494019608349008805910) (lf 3457383) (lf 3457383))) (node (node (lf 1035927981061849222) (lf 100066027552808) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323589) (lf 1026915279752052780) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657386792661942320) (lf 1117018065604640868) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 119855827861528) (lf 114360618450986) (lf 119855827861528) (lf 119855827861528))))) (node (node (node (node (lf 1335431) (lf 125354795688036) (lf 108864805060676) (lf 1335431)) (node (lf 102815948431523) (lf 1008900885000749100) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448523) (lf 837769590544482358) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 8855464092651374805076) (lf 679987) (lf 679987))) (node (node (lf 6346382602072256233604) (lf 112163608944712) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131953275011216) (lf 1026937273742819412) (lf 131953275011216) (lf 131953275011216)) (node (lf 15101239497) (lf 112162668806202) (lf 15101239497) (lf 15101239497)) (node (lf 3178765) (lf 5903588682303826657288) (lf 3178765) (lf 3178765))) (node (node (lf 100066162565254) (lf 116558702215192) (lf 100066162565254) (lf 100066162565254)) (node (lf 11732412989545260630046) (lf 5771886632) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101305041) (lf 116561923440704) (lf 15101305041) (lf 15101305041)) (node (lf 3178821) (lf 108861046964236) (lf 3178821) (lf 3178821))) (node (node (lf 123705863938193) (lf 112163608395800) (lf 123705863938193) (lf 123705863938193)) (node (lf 127007083520195) (lf 8412553061706957799468) (lf 127007083520195) (lf 127007083520195)) (node (lf 1062978719843958954) (lf 8486484168583169130568) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3506547) (lf 90170691190816) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630814725) (lf 136348502523944) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 1053942378832674870) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078722576) (lf 1116992771199598646) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7986798679) (lf 1117024657037197398) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695879) (lf 123158993625184) (lf 1695879) (lf 1695879)) (node (lf 1507492) (lf 1035951070067343456) (lf 1507492) (lf 1507492)) (node (lf 122610379350171) (lf 8855337977568157040698) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277079) (lf 84671522357256) (lf 3277079) (lf 3277079))) (node (node (lf 120407194837147) (lf 119852807553048) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033746499) (lf 116561923440680) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 119852807929920) (lf 15504007331) (lf 15504007331)) (node (lf 3539285) (lf 11006148628) (lf 3539285) (lf 3539285))) (node (node (lf 15235080355) (lf 116554004594712) (lf 15235080355) (lf 15235080355)) (node (lf 14027399365) (lf 918844286689673260) (lf 14027399365) (lf 14027399365)) (node (lf 15906676941) (lf 9150639012831959007304) (lf 15906676941) (lf 15906676941)) (node (lf 3473789) (lf 7674755349754201849888) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1630343) (lf 954863185621057590) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 13691486272) (lf 3288719403) (lf 3288719403)) (node (lf 8855446076609906966728) (lf 1117004869988712502) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1007723) (lf 8855491120846208843872) (lf 1007723) (lf 1007723))) (node (node (lf 11879456909) (lf 119855827861590) (lf 11879456909) (lf 11879456909)) (node (lf 9076626847213796245654) (lf 954857684640038952) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305045) (lf 981886979388653626) (lf 15101305045) (lf 15101305045)) (node (lf 3522857) (lf 6494019600652427411464) (lf 3522857) (lf 3522857))) (node (node (lf 990879889489084556) (lf 1053936877918584856) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953868501719538221060) (lf 131948912230440) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 129757741858980) (lf 1117015860944044096) (lf 129757741858980) (lf 129757741858980)) (node (lf 3490145) (lf 7231844335302459260950) (lf 3490145) (lf 3490145))) (node (node (lf 1026915284114751620) (lf 1053965465221333016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8043708269824413548682) (lf 1080976072298594348) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943847) (lf 1026940575498928218) (lf 16040943847) (lf 16040943847)) (node (lf 94567060045848) (lf 96768163708966) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 1155211) (lf 116557292929088) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 1035937875927810120) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 8412724203990356328502) (lf 1744981) (lf 1744981)) (node (lf 16510730430) (lf 792716006044074006) (lf 16510730430) (lf 16510730430))) (node (node (lf 12013756563) (lf 1053967666459263076) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 1080963973643681832) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195679) (lf 8855464078357723643962) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391803) (lf 6051207673089068548108) (lf 3391803) (lf 3391803))) (node (node (lf 14966595743) (lf 954865381221548056) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311429) (lf 1117024657037197352) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071983720075411622) (lf 1053954476413370440) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3441003) (lf 882806692101259286) (lf 3441003) (lf 3441003))) (node (node (lf 22542605918217) (lf 13691486248) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793800333) (lf 8412697176895033917484) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507191877809) (lf 1117021364139524202) (lf 132507191877809) (lf 132507191877809)) (node (lf 126452897726488) (lf 107763951239216) (lf 126452897726488) (lf 126452897726488))))) (node (node (node (node (lf 1597579) (lf 100064618266664) (lf 8191264204709729747014) (lf 1597579)) (node (lf 8633859947400709554314) (lf 1080958479038808108) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893198023) (lf 8264979114614571089974) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 9150666041026793046100) (lf 2023603) (lf 2023603))) (node (node (lf 7527046286980775231620) (lf 981894678989979720) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499315) (lf 1117009266290393172) (lf 1499315) (lf 1499315)) (node (lf 136354475966664) (lf 1026922976333267002) (lf 136354475966664) (lf 136354475966664)) (node (lf 3326221) (lf 7231754255613330292744) (lf 3326221) (lf 3326221))) (node (node (lf 18143619768329) (lf 126454307012632) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819292335) (lf 128649974513704) (lf 12819292335) (lf 12819292335)) (node (lf 1859683) (lf 125358016593984) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 101165136265236) (lf 3260743) (lf 3260743))) (node (node (lf 1008894837821505680) (lf 1053952271081603096) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1035941177416278150) (lf 9150422824656682041388) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315742821) (lf 8412724213885960978504) (lf 7315742821) (lf 7315742821)) (node (lf 3408249) (lf 93469226123296) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074117765) (lf 112161729896492) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 900822190525055034) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573321) (lf 8043681236124437119030) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130791) (lf 8855446081551400173658) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842271574581133446) (lf 125358016913508) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578662) (lf 1035953269090599012) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253867210) (lf 1008918479200059450) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277083) (lf 7674566185375712411656) (lf 3277083) (lf 3277083))) (node (node (lf 120409073901723) (lf 128649974317080) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235326147) (lf 125358016593960) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 128649974693952) (lf 1876069) (lf 1876069)) (node (lf 3490135) (lf 792726996127137812) (lf 3490135) (lf 3490135))) (node (node (lf 55528088969251) (lf 1053958868151468056) (lf 55528088969251) (lf 55528088969251)) (node (lf 936859236700815496) (lf 8265042159511796252716) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1957999) (lf 1008922878454530132) (lf 1957999) (lf 1957999)) (node (lf 9059893259) (lf 828753601907441700) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 79790579942186610048679940) (lf 1116992772475125814) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228243495) (lf 123155772080192) (lf 4228243495) (lf 4228243495)) (node (lf 8855446076609906933904) (lf 8486457137089800208438) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1007709) (lf 8855491123045232099428) (lf 1007709) (lf 1007709))) (node (node (lf 14026940553) (lf 131950724382806) (lf 14026940553) (lf 14026940553)) (node (lf 16644513974) (lf 1026915279751708712) (lf 16644513974) (lf 16644513974)) (node (lf 14832803997) (lf 8265123232001670463546) (lf 14832803997) (lf 14832803997)) (node (lf 3375405) (lf 7231916385199915925512) (lf 3375405) (lf 3375405))) (node (node (lf 2214846491) (lf 900819985864507416) (lf 2214846491) (lf 2214846491)) (node (lf 125907571876035) (lf 1053962166686400552) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 1117018059967332416) (lf 1892455) (lf 1892455)) (node (lf 3391845) (lf 87970996813846) (lf 3391845) (lf 3391845))) (node (node (lf 56628003282983) (lf 1053967664244621336) (lf 56628003282983) (lf 56628003282983)) (node (lf 8634058124478159274122) (lf 8265096202707324796972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 1117012568046501978) (lf 16040911023) (lf 16040911023)) (node (lf 102263641554968) (lf 104464745218086) (lf 102263641554968) (lf 102263641554968)))) (node (node (node (lf 1155085) (lf 125353386082368) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 116561924030548) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308434414017740820) (lf 9150593966940080570422) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3162371) (lf 792721503199559712) (lf 3162371) (lf 3162371))) (node (node (lf 46730922074117) (lf 1080992562489983082) (lf 46730922074117) (lf 46730922074117)) (node (lf 102816283967642) (lf 112162668757032) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967070879) (lf 9150639005135377612858) (lf 14967070879) (lf 14967070879)) (node (lf 3244349) (lf 828744804203675660) (lf 3244349) (lf 3244349))) (node (node (lf 12819095703) (lf 1035930175722176536) (lf 12819095703) (lf 12819095703)) (node (lf 8412634141899923931268) (lf 918834391084875820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 8265096218100487585864) (lf 1925227) (lf 1925227)) (node (lf 3285391) (lf 8191237156723686408214) (lf 3285391) (lf 3285391))) (node (node (lf 1333088032240467976) (lf 125354795368488) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8707800064226900869260) (lf 8412724198492798189612) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1085498367919390896) (lf 1053958868151484500) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 136348502523928) (lf 122057602613296) (lf 136348502523928) (lf 136348502523928)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 10470088768) (lf 13557497930) (lf 77978150488493595035746308)) (node (lf 32438613270563) (lf 837764099160358956) (lf 32438613270563) (lf 32438613270563)) (node (lf 5436465223) (lf 8855464070661142249516) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 9150566961834990714964) (lf 974947) (lf 974947))) (node (node (lf 95118293082253) (lf 128652189450304) (lf 95118293082253) (lf 95118293082253)) (node (lf 91882494582086001678942224) (lf 126457528680550) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 120960574963908) (lf 8634112154473037873206) (lf 120960574963908) (lf 120960574963908)) (node (lf 3514795) (lf 11141079078) (lf 3514795) (lf 3514795))) (node (node (lf 47832447000599) (lf 10469310488) (lf 47832447000599) (lf 47832447000599)) (node (lf 1423172670715281452) (lf 1026922976333217832) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1585320401457348688) (lf 981894675969933376) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375425) (lf 87970325725196) (lf 3375425) (lf 3375425))) (node (node (lf 53330676293663) (lf 13690732568) (lf 53330676293663) (lf 53330676293663)) (node (lf 47833655337027) (lf 8855256905078282829868) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407546245291) (lf 1008916274136924232) (lf 131407546245291) (lf 131407546245291)) (node (lf 3457393) (lf 111060741341206) (lf 3457393) (lf 3457393)))) (node (node (node (lf 872488965) (lf 116557292929064) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 112162401124406) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 112162400370742) (lf 16040845519) (lf 16040845519)) (node (lf 991349) (lf 1053965465221333078) (lf 991349) (lf 991349))) (node (node (lf 1433745) (lf 1080973870792310856) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 136349911810134) (lf 12550824099) (lf 12550824099)) (node (lf 136354475966664) (lf 7822320309438543102010) (lf 136354475966664) (lf 136354475966664)) (node (lf 3326223) (lf 9126969352) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 100059182333976) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702576) (lf 109956934729768) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6913024067) (lf 116554004594752) (lf 6913024067) (lf 6913024067)) (node (lf 3244369) (lf 792721498568917012) (lf 3244369) (lf 3244369))) (node (node (lf 6644097059) (lf 119860458373144) (lf 6644097059) (lf 6644097059)) (node (lf 44535120453641) (lf 981879282807078956) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177963) (lf 8634103157169387765832) (lf 16175177963) (lf 16175177963)) (node (lf 3539321) (lf 936849888300892192) (lf 3539321) (lf 3539321)))) (node (node (node (lf 73735) (lf 1026915282100977708) (lf 73735) (lf 73735)) (node (lf 130304007577741) (lf 1008908581582143546) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353741) (lf 9150485880549023481910) (lf 132506252353741) (lf 132506252353741)) (node (lf 2039929) (lf 9150666044325327929434) (lf 2039929) (lf 2039929))) (node (node (lf 5435957261) (lf 136353133158520) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957911) (lf 1080992563899269226) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321755) (lf 954865381355978810) (lf 6510321755) (lf 6510321755)) (node (lf 3195173) (lf 828752500516749320) (lf 3195173) (lf 3195173))) (node (node (lf 8043618171440365453450) (lf 94562295316504) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235375299) (lf 981901273039798312) (lf 15235375299) (lf 15235375299)) (node (lf 13134604253569890156580) (lf 1053962166686400576) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490139) (lf 13959299092) (lf 3490139) (lf 3490139))) (node (node (lf 10773096719422698307588) (lf 131948912230424) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 120410416455883) (lf 954875282731991084) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503516619794991923246) (lf 1117009269511618644) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 123154362793995) (lf 12349374500) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 900799099506311300) (lf 1008908580172857402) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040468655) (lf 136349911810112) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 1053942375477067830) (lf 6107619411) (lf 6107619411)) (node (lf 14020074998952721350716) (lf 720650715424620552) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1204243) (lf 1035951068658057312) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665770) (lf 100059853537320) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690034767) (lf 8412724206189379584058) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211569) (lf 108860778528776) (lf 3211569) (lf 3211569))) (node (node (lf 4228112411) (lf 1035927976698888216) (lf 4228112411) (lf 4228112411)) (node (lf 125907840344261) (lf 1080987063388209192) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526599) (lf 1117024657037197376) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359079) (lf 6272640665065582018582) (lf 3359079) (lf 3359079))) (node (node (lf 127005875298467) (lf 1117021358502264856) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886871749) (lf 9150539918246993887276) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657386792662171728) (lf 1117015866581385312) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 13691314200) (lf 828759099868315690) (lf 13691314200) (lf 13691314200))))) (node (node (node (node (lf 1335429) (lf 109961632350219) (lf 7305793463174249873470) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 954857689472204844) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 8855491092258906521644) (lf 6375989323) (lf 6375989323)) (node (lf 1007667) (lf 8855446078252865290324) (lf 1007667) (lf 1007667))) (node (node (lf 112710479093893) (lf 112163608395783) (lf 112710479093893) (lf 112710479093893)) (node (lf 131953275027628) (lf 116558702231636) (lf 131953275027628) (lf 131953275027628)) (node (lf 12618104422856248672326) (lf 9150639002936354357302) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211529) (lf 11812167728) (lf 3211529) (lf 3211529))) (node (node (lf 819742003734659206) (lf 10469507096) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356244511) (lf 109955995140136) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321437) (lf 1053952271081603136) (lf 15101321437) (lf 15101321437)) (node (lf 3506497) (lf 96766418878476) (lf 3506497) (lf 3506497))) (node (node (lf 10625612834976808763408) (lf 128649974513688) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 56630687948871) (lf 7822257251347178405932) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071986469458690250) (lf 1117002666804428872) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3391859) (lf 96767358402586) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1409392645) (lf 125353386082344) (lf 1409392645) (lf 1409392645)) (node (lf 33538124898341) (lf 1008906382558887990) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192721) (lf 1026920777310011446) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147495) (lf 1080990361923141718) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695883) (lf 119860458741850) (lf 1695883) (lf 1695883)) (node (lf 1507506) (lf 1053962170041974874) (lf 1507506) (lf 1507506)) (node (lf 104576584825608357357961290) (lf 8412616119798322495546) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162391) (lf 7305586267904576503816) (lf 3162391) (lf 3162391))) (node (node (lf 10404368998033136959498) (lf 13690535960) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1441187618913386528) (lf 1053952271081603112) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15369789603) (lf 1053958868151468096) (lf 15369789603) (lf 15369789603)) (node (lf 3424597) (lf 10737680404) (lf 3424597) (lf 3424597))) (node (node (lf 15235063971) (lf 128656551526424) (lf 15235063971) (lf 15235063971)) (node (lf 14027399367) (lf 1053936877918748716) (lf 14027399367) (lf 14027399367)) (node (lf 16175177957) (lf 8855473093253559795784) (lf 16175177957) (lf 16175177957)) (node (lf 3391869) (lf 7453376406470775062560) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1122439) (lf 100064886784054) (lf 1122439) (lf 1122439)) (node (lf 1062946280693907596) (lf 1080966175620202554) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085524113) (lf 1026932877441138742) (lf 123709085524113) (lf 123709085524113)) (node (lf 25233924212) (lf 9150612004428334268512) (lf 25233924212) (lf 25233924212))) (node (node (lf 5436088337) (lf 1008922874092453972) (lf 5436088337) (lf 5436088337)) (node (lf 105015642742935) (lf 837764092583575592) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853205) (lf 8634031091878768312378) (lf 14832853205) (lf 14832853205)) (node (lf 3408169) (lf 7305658325498614562824) (lf 3408169) (lf 3408169))) (node (node (lf 121506572230797) (lf 981879282806915096) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042021443) (lf 1080980466318344232) (lf 55531042021443) (lf 55531042021443)) (node (lf 125909316706469) (lf 1035951066443415616) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375457) (lf 6051252714582900473878) (lf 3375457) (lf 3375457))) (node (node (lf 11611185285) (lf 1080983764853276696) (lf 11611185285) (lf 11611185285)) (node (lf 129207314784459) (lf 1026932876770050092) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194343) (lf 131955086458966) (lf 16175194343) (lf 16175194343)) (node (lf 9060024344) (lf 93469628776486) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 221195) (lf 13690732551) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 981894680399265864) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 8634058111277509328950) (lf 14698569923) (lf 14698569923)) (node (lf 16577716415) (lf 9127813128) (lf 16577716415) (lf 16577716415))) (node (node (lf 10403111059) (lf 1080987064931844192) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276715) (lf 1026920777309929512) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913153249393488019486) (lf 9150593969139103825978) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3424567) (lf 130851011411976) (lf 3424567) (lf 3424567))) (node (node (lf 10805829787) (lf 102258876825624) (lf 10805829787) (lf 10805829787)) (node (lf 125907571875973) (lf 1117019159478976552) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143297191) (lf 1008918480139583560) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539303) (lf 93468555034646) (lf 3539303) (lf 3539303))) (node (node (lf 1035927981531652230) (lf 102265050841128) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724033677) (lf 1053936877918928940) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792527724592) (lf 1080990368097239142) (lf 1657386792527724592) (lf 1657386792527724592)) (node (lf 123154362794008) (lf 855785096081817648) (lf 123154362794008) (lf 123154362794008))))) (node (node (node (node (lf 1597575) (lf 126454307315814) (lf 114362363281476) (lf 1597575)) (node (lf 129205167038635) (lf 1026915283510263852) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448519) (lf 7379535399074901999670) (lf 14027448519) (lf 14027448519)) (node (lf 111830139851395718072385586) (lf 9150611997831264501844) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7526974222789667537028) (lf 954873081225707592) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 1035944472997576788) (lf 1466419) (lf 1466419)) (node (lf 16711950549) (lf 954865381221597242) (lf 16711950549) (lf 16711950549)) (node (lf 3195149) (lf 6051162634893771505672) (lf 3195149) (lf 3195149))) (node (node (lf 819742003734659206) (lf 10469687320) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819325111) (lf 119852807749672) (lf 12819325111) (lf 12819325111)) (node (lf 15101304993) (lf 13690912832) (lf 15101304993) (lf 15101304993)) (node (lf 3342661) (lf 114358605185036) (lf 3342661) (lf 3342661))) (node (node (lf 88521290514576) (lf 109956934729752) (lf 88521290514576) (lf 88521290514576)) (node (lf 127007486189767) (lf 8486340038001930223660) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071985919098699946) (lf 8634058121173113978952) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3539315) (lf 6494001599448057430048) (lf 3539315) (lf 3539315)))) (node (node (node (lf 9463472261) (lf 94567060209708) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307651620) (lf 1080963976596946998) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912858317001) (lf 918844287360761910) (lf 114912858317001) (lf 114912858317001)) (node (lf 7986798647) (lf 8412724223781565628506) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433759) (lf 123158993305611) (lf 1433759) (lf 1433759)) (node (lf 1499191) (lf 1053965468576858208) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 9150485882748046737466) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424537) (lf 6125039683181291503624) (lf 3424537) (lf 3424537))) (node (node (lf 102814874558611) (lf 123151745089560) (lf 102814874558611) (lf 102814874558611)) (node (lf 13356277955) (lf 13690912808) (lf 13356277955) (lf 13356277955)) (node (lf 15772442819) (lf 123151745466432) (lf 15772442819) (lf 15772442819)) (node (lf 3359063) (lf 891803990382395412) (lf 3359063) (lf 3359063))) (node (node (lf 12013887651) (lf 981901273039798296) (lf 12013887651) (lf 12013887651)) (node (lf 114912455598217) (lf 7822320301741961707564) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676909) (lf 9150666034429723279432) (lf 15906676909) (lf 15906676909)) (node (lf 3506557) (lf 114359947362336) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1122313) (lf 1008906381149601846) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 116558702215232) (lf 3288719399) (lf 3288719399)) (node (lf 8265082710607389065360) (lf 8043735279319965663286) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1007707) (lf 9150639026026098540640) (lf 1007707) (lf 1007707))) (node (node (lf 14026940557) (lf 123154362794070) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651826838) (lf 94563771711528) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305037) (lf 1008908577555529786) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 7305676339897124077576) (lf 3195179) (lf 3195179))) (node (node (lf 120956816408716) (lf 1080958476085461016) (lf 120956816408716) (lf 120956816408716)) (node (lf 11953940559313576148996) (lf 136347495612456) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 125909249589412) (lf 1035953265466703936) (lf 125909249589412) (lf 125909249589412)) (node (lf 3514795) (lf 7305631311597431685142) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 1080987063388209176) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 1117004869317623852) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 1035947774753685594) (lf 16040943823) (lf 16040943823)) (node (lf 100059182202887) (lf 936849888703545382) (lf 100059182202887) (lf 100059182202887)))) (node (node (node (lf 1269899) (lf 9060401216) (lf 1269899) (lf 1269899)) (node (lf 62125695688745) (lf 1053952274437324872) (lf 62125695688745) (lf 62125695688745)) (node (lf 46734814781461) (lf 8486511180285328752694) (lf 46734814781461) (lf 46734814781461)) (node (lf 16510599358) (lf 882787998591647766) (lf 16510599358) (lf 16510599358))) (node (node (lf 14161240211) (lf 1080989263955099748) (lf 14161240211) (lf 14161240211)) (node (lf 104466155454634) (lf 1116992771199516712) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101321423) (lf 9150611983537613340730) (lf 15101321423) (lf 15101321423)) (node (lf 3440955) (lf 6124994649384040972300) (lf 3440955) (lf 3440955))) (node (node (lf 10671579287) (lf 981886979388424216) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 6863008545114027376684) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108012517094375590) (lf 1080976074177642568) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457387) (lf 936849887629803542) (lf 3457387) (lf 3457387))) (node (node (lf 26940786663433) (lf 116558702215208) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 8634058105779951190060) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057660081) (lf 1117024662674407536) (lf 132507057660081) (lf 132507057660081)) (node (lf 128651921014808) (lf 108863462883376) (lf 128651921014808) (lf 128651921014808))))) (node (node (node (node (lf 1335443) (lf 9060220968) (lf 114362497499206) (lf 1335443)) (node (lf 8633913991695816810634) (lf 1116987276057837612) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966972619) (lf 8412553067204515938358) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 1008926169741606998) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 981894675969933323) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1532083) (lf 119857237147734) (lf 1532083) (lf 1532083)) (node (lf 15034122440) (lf 1035930175722225722) (lf 15034122440) (lf 15034122440)) (node (lf 3162383) (lf 76974940848136) (lf 3162383) (lf 3162383))) (node (node (lf 18143619751945) (lf 128653330300952) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819292319) (lf 131948912050216) (lf 12819292319) (lf 12819292319)) (node (lf 6913040483) (lf 126457528238144) (lf 6913040483) (lf 6913040483)) (node (lf 3162443) (lf 891795194289242132) (lf 3162443) (lf 3162443))) (node (node (lf 123156108132496) (lf 1080973869248479256) (lf 123156108132496) (lf 123156108132496)) (node (lf 1035941177349128326) (lf 900814488306450476) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742765) (lf 8486511190180933402696) (lf 7315742765) (lf 7315742765)) (node (lf 3424633) (lf 828759099197227040) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221601413) (lf 954857688062918700) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 112162669559866) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178595529) (lf 8265042165009354391606) (lf 132505178595529) (lf 132505178595529)) (node (lf 16712130743) (lf 9150612001129799385178) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 128656551526407) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 1080989265364385892) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253867162) (lf 1026932877709574202) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293467) (lf 8191075019440519381000) (lf 3293467) (lf 3293467))) (node (node (lf 120409073868947) (lf 131948911853592) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624729795) (lf 128656551526440) (lf 13624729795) (lf 13624729795)) (node (lf 59930162520133) (lf 131948912230464) (lf 59930162520133) (lf 59930162520133)) (node (lf 3359067) (lf 11811553300) (lf 3359067) (lf 3359067))) (node (node (lf 55528357404707) (lf 119852807929880) (lf 55528357404707) (lf 55528357404707)) (node (lf 1663051) (lf 8412616112101741101100) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 1026937276964044884) (lf 62129856929895) (lf 62129856929895)) (node (lf 10470088715) (lf 91270471270436) (lf 10470088715) (lf 10470088715)))) (node (node (node (lf 79791760533807327459983364) (lf 900822189115768890) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449600047) (lf 125354795368512) (lf 7449600047) (lf 7449600047)) (node (lf 8855446076609772716176) (lf 8634031089679745056822) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1007677) (lf 9150639028225121796196) (lf 1007677) (lf 1007677))) (node (node (lf 11879587985) (lf 1053962168632688730) (lf 11879587985) (lf 11879587985)) (node (lf 1531963) (lf 1053936877918584872) (lf 1531963) (lf 1531963)) (node (lf 14832738461) (lf 8412697184591615311930) (lf 14832738461) (lf 14832738461)) (node (lf 3391789) (lf 96766150443016) (lf 3391789) (lf 3391789))) (node (node (lf 2214846487) (lf 112162400288792) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289283) (lf 1080983764853276712) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 1080990361923141696) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424613) (lf 6125057705276382412822) (lf 3424613) (lf 3424613))) (node (node (lf 56628540153895) (lf 1080989262411497496) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724082885) (lf 8412670155297269645356) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855513644349823500462) (lf 1026943874033811552) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 4295163911) (lf 108862791794726) (lf 4295163911) (lf 4295163911)))) (node (node (node (lf 9887652990688889487364) (lf 125353654517824) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416572945) (lf 13691486294) (lf 35737416572945) (lf 35737416572945)) (node (lf 12544308438262509764628) (lf 8486529194683838267446) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3195139) (lf 792721503602212896) (lf 3195139) (lf 3195139))) (node (node (lf 1243006692703223812) (lf 1080992562758418538) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 855786745484361882) (lf 954865381221548072) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1008928926708908190) (lf 9150666026733141884986) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244351) (lf 7231799293808627335180) (lf 3244351) (lf 3244351))) (node (node (lf 14966579351) (lf 1053944574500093976) (lf 14966579351) (lf 14966579351)) (node (lf 8412670170696942895236) (lf 7822239236948668891180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076604459) (lf 8412670170690432434248) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342703) (lf 107762206408726) (lf 3342703) (lf 3342703))) (node (node (lf 1333091880732508168) (lf 128653330300968) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8707854109071898132620) (lf 8486511174787770613804) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507124760752) (lf 1117009263874195540) (lf 132507124760752) (lf 132507124760752)) (node (lf 10470088744) (lf 130853695766576) (lf 10470088744) (lf 10470088744)))))) (node (node (node (node (node (lf 1106053) (lf 10470121536) (lf 13960151120) (lf 1106053)) (node (lf 58827831877675) (lf 94568469495852) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 9150611975841031946284) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 8412724220483030745172) (lf 974899) (lf 974899))) (node (node (lf 112710479126669) (lf 131950455947328) (lf 112710479126669) (lf 112710479126669)) (node (lf 132503030849709) (lf 128656551936106) (lf 132503030849709) (lf 132503030849709)) (node (lf 65427317907527) (lf 8855473083357955145782) (lf 65427317907527) (lf 65427317907527)) (node (lf 3547567) (lf 101166881923120) (lf 3547567) (lf 3547567))) (node (node (lf 84022336846697872777953286) (lf 94568469331992) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 1053944574500093992) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348640) (lf 1008916274136809536) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3408193) (lf 90169349013516) (lf 3408193) (lf 3408193))) (node (node (lf 35736342700049) (lf 116553870213144) (lf 35736342700049) (lf 35736342700049)) (node (lf 47834058006599) (lf 9150404810258172526636) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411962059) (lf 1026930672914841672) (lf 131407411962059) (lf 131407411962059)) (node (lf 3482023) (lf 114359276273686) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 9060401192) (lf 1409359877) (lf 1409359877)) (node (lf 33538393350187) (lf 954863187030343734) (lf 33538393350187) (lf 33538393350187)) (node (lf 1712209) (lf 954863182198341686) (lf 1712209) (lf 1712209)) (node (lf 958565) (lf 1035953265466703958) (lf 958565) (lf 958565))) (node (node (lf 1695889) (lf 1117002667811340360) (lf 1695889) (lf 1695889)) (node (lf 12550824083) (lf 1008926173768187994) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 900822185827434554) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 5903633718300100444168) (lf 3178773) (lf 3178773))) (node (node (lf 50031738740763) (lf 102258474024984) (lf 50031738740763) (lf 50031738740763)) (node (lf 1441187619047702560) (lf 981894675969933352) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15504023779) (lf 981901273039798336) (lf 15504023779) (lf 15504023779)) (node (lf 3342673) (lf 101165807435796) (lf 3342673) (lf 3342673))) (node (node (lf 11208532131) (lf 123158993305624) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 1008900880973955116) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726117) (lf 8855464086054305038408) (lf 15906726117) (lf 15906726117)) (node (lf 3187075) (lf 999900283084193824) (lf 3187075) (lf 3187075)))) (node (node (node (lf 188423) (lf 1053936879865249836) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 1026922980091658298) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556881) (lf 954875283403079734) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307161204) (lf 8486529217773582450784) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 2214731785) (lf 136353133191288) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091751) (lf 1117021360918298730) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241869909) (lf 8043735281518988918842) (lf 6241869909) (lf 6241869909)) (node (lf 3162407) (lf 90169080578056) (lf 3162407) (lf 3162407))) (node (node (lf 8043618172539877081226) (lf 900814488306286616) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8338874188302428700867) (lf 1008922871206674472) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 1080983764853276736) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162463) (lf 14898937876) (lf 3162463) (lf 3162463))) (node (node (lf 11611185315) (lf 1008926169741606936) (lf 11611185315) (lf 11611185315)) (node (lf 129206509478091) (lf 112161729462316) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192090855) (lf 119860458373206) (lf 132507192090855) (lf 132507192090855)) (node (lf 10470088728) (lf 114360215797796) (lf 10470088728) (lf 10470088728)))) (node (node (node (lf 109960357789828) (lf 1008908580441292858) (lf 109960357789828) (lf 109960357789828)) (node (lf 11745452199) (lf 112163609083976) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 1080963973643943990) (lf 14698586323) (lf 14698586323)) (node (lf 1941725) (lf 792708309462679560) (lf 1941725) (lf 1941725))) (node (node (lf 1543675923) (lf 1053965465221332999) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665754) (lf 112162400288808) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001999) (lf 8486511182484352008250) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195187) (lf 111059801817096) (lf 3195187) (lf 3195187))) (node (node (lf 6375596059) (lf 1053942375476805656) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342661) (lf 1117015860944044072) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143526567) (lf 954875284611039304) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408231) (lf 6494001593950499291158) (lf 3408231) (lf 3408231))) (node (node (lf 819750800901554310) (lf 1117024657037197336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849485) (lf 981879282807259180) (lf 121509793849485) (lf 121509793849485)) (node (lf 1657386792662171696) (lf 1053967670821339236) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 116557292929048) (lf 96768432144426) (lf 116557292929048) (lf 116557292929048))))) (node (node (node (node (lf 1597573) (lf 116558702633044) (lf 108864402407486) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 94568469676076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 9150638997438796218412) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 9150593983432754987092) (lf 811091) (lf 811091))) (node (node (lf 112711552835717) (lf 112163608911944) (lf 112711552835717) (lf 112711552835717)) (node (lf 1080961229026328720) (lf 981901277469032532) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12618104422856248672278) (lf 9150666024534118629430) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227913) (lf 1507445) (lf 3227913) (lf 3227913))) (node (node (lf 86871553228934) (lf 109961632350232) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356211759) (lf 13690732584) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321425) (lf 1080973869248479296) (lf 15101321425) (lf 15101321425)) (node (lf 3522881) (lf 12349177868) (lf 3522881) (lf 3522881))) (node (node (lf 10625756950164884619280) (lf 131948912050200) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 98530627489893313900199942) (lf 8043618180232095678508) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071986469458690218) (lf 8265123239698251857992) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3424627) (lf 7305793443383040573466) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630618117) (lf 126452897726504) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 1026920781068402742) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502259728) (lf 1053942375476887606) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147479) (lf 1117019159478976598) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302663) (lf 119860458774618) (lf 1302663) (lf 1302663)) (node (lf 12349489316) (lf 1117012564825276506) (lf 12349489316) (lf 12349489316)) (node (lf 104576584825608357357961242) (lf 8486403096093294919738) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211543) (lf 8191029983444245594120) (lf 3211543) (lf 3211543))) (node (node (lf 87421711769747) (lf 116553870016536) (lf 87421711769747) (lf 87421711769747)) (node (lf 1597507) (lf 1080973869248479272) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 1080980466318344256) (lf 15772475619) (lf 15772475619)) (node (lf 3473749) (lf 765702099425329172) (lf 3473749) (lf 3473749))) (node (node (lf 11476983971) (lf 131955086458904) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614601) (lf 1080958476085624876) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175177933) (lf 9150620998433449492552) (lf 16175177933) (lf 16175177933)) (node (lf 3416479) (lf 7674737335355692335136) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1237127) (lf 900819985864507399) (lf 1237127) (lf 1237127)) (node (lf 1062944631225090188) (lf 1116994972639232058) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178546321) (lf 1053954475205410870) (lf 132505178546321) (lf 132505178546321)) (node (lf 16712130745) (lf 8855473106447699329120) (lf 16712130745) (lf 16712130745))) (node (node (lf 9731940489) (lf 1026937272333533268) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 94562295316520) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853197) (lf 8855392020763685584954) (lf 14832853197) (lf 14832853197)) (node (lf 3424553) (lf 8191102041038283653128) (lf 3424553) (lf 3424553))) (node (node (lf 87971467575436) (lf 1008900880973791256) (lf 87971467575436) (lf 87971467575436)) (node (lf 55531042054213) (lf 1117009263874179112) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497435301) (lf 1053965465221333056) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408225) (lf 6493974572352735019030) (lf 3408225) (lf 3408225))) (node (node (lf 15369347237) (lf 1026943867054456856) (lf 15369347237) (lf 15369347237)) (node (lf 129207314800843) (lf 1035940076024807468) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 136353133035606) (lf 16175194319) (lf 16175194319)) (node (lf 2684551179) (lf 828759099599880230) (lf 2684551179) (lf 2684551179)))) (node (node (node (lf 352267) (lf 13691314240) (lf 352267) (lf 352267)) (node (lf 16040452263) (lf 1008916278163537992) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 8855419040162426601526) (lf 14698569875) (lf 14698569875)) (node (lf 16040845503) (lf 720658412006014998) (lf 16040845503) (lf 16040845503))) (node (node (lf 12013723795) (lf 1117015861950873696) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276699) (lf 1035927976698888232) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195727) (lf 8486529196882861523002) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522871) (lf 9395404812) (lf 3522871) (lf 3522871))) (node (node (lf 10805829783) (lf 900822184887795736) (lf 10805829783) (lf 10805829783)) (node (lf 125908377247941) (lf 1080992560946429992) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846534) (lf 1026932878649098312) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359083) (lf 828759098526138390) (lf 3359083) (lf 3359083))) (node (node (lf 8486322024707295297670) (lf 10469507112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301325) (lf 1080958476085805100) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192107217) (lf 1117019165116268646) (lf 132507192107217) (lf 132507192107217)) (node (lf 123154631229464) (lf 12349472816) (lf 123154631229464) (lf 123154631229464))))) (node (node (node (node (lf 1204363) (lf 136349911965816) (lf 122058944790596) (lf 1204363)) (node (lf 129205167022243) (lf 1035922482765021228) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966989007) (lf 918836590779252790) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 8855491114249139077204) (lf 2023651) (lf 2023651))) (node (node (lf 7527046280383705464964) (lf 109960223178824) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 1053958871507091540) (lf 3959873587) (lf 3959873587)) (node (lf 16711852233) (lf 981886979388473402) (lf 16711852233) (lf 16711852233)) (node (lf 3244301) (lf 6272523563778688778248) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768341) (lf 123155772080152) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819325103) (lf 123151745286184) (lf 12819325103) (lf 12819325103)) (node (lf 15101206689) (lf 119860458373184) (lf 15101206689) (lf 15101206689)) (node (lf 3162439) (lf 122055186694156) (lf 3162439) (lf 3162439))) (node (node (lf 1008894837821505680) (lf 1008916274136809496) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 927851487757353094) (lf 8633913990591875072044) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1941613) (lf 8855419050058031251528) (lf 1941613) (lf 1941613)) (node (lf 3252619) (lf 828753601639006240) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074084997) (lf 900814492534374444) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307651596) (lf 1116992773615976502) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123709085573325) (lf 7822320307239519846454) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986667575) (lf 8486511200076538052698) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695903) (lf 123158993657952) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 1080987066341130336) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 954875283671515194) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490073) (lf 6493974564656153624584) (lf 3490073) (lf 3490073))) (node (node (lf 120407060603027) (lf 125351036780568) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 119860458373160) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 125351037157440) (lf 15772442787) (lf 15772442787)) (node (lf 3408215) (lf 999890383049900052) (lf 3408215) (lf 3408215))) (node (node (lf 15235113123) (lf 1008922871206674456) (lf 15235113123) (lf 15235113123)) (node (lf 13490495625) (lf 900814489246040108) (lf 13490495625) (lf 13490495625)) (node (lf 15906480301) (lf 116561923457108) (lf 15906480301) (lf 15906480301)) (node (lf 3539325) (lf 122056528871456) (lf 3539325) (lf 3539325)))) (node (node (node (lf 40134926016521) (lf 1053942377423388726) (lf 40134926016521) (lf 40134926016521)) (node (lf 3154468903) (lf 10469687360) (lf 3154468903) (lf 3154468903)) (node (lf 8855378520966094717072) (lf 8265096208204882935862) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1007675) (lf 9150666047623862812768) (lf 1007675) (lf 1007675))) (node (node (lf 10805715081) (lf 126452897726550) (lf 10805715081) (lf 10805715081)) (node (lf 9076653868811560468630) (lf 981879282806915112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 1080966172667199546) (lf 15101304989) (lf 15101304989)) (node (lf 3260715) (lf 93467615510536) (lf 3260715) (lf 3260715))) (node (node (lf 120957017759884) (lf 1116987273641295896) (lf 120957017759884) (lf 120957017759884)) (node (lf 112713432342723) (lf 1008926169741606952) (lf 112713432342723) (lf 112713432342723)) (node (lf 1062975421309026468) (lf 1053967664244621376) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3539297) (lf 7674566193072293806102) (lf 3539297) (lf 3539297))) (node (node (lf 30239321546787) (lf 1117015860944044056) (lf 30239321546787) (lf 30239321546787)) (node (lf 8634058124478226456714) (lf 954857684774584364) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040943791) (lf 1053962173263200346) (lf 16040943791) (lf 16040943791)) (node (lf 100064618266648) (lf 999900283486847014) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 1400971) (lf 119855827861568) (lf 1400971) (lf 1400971)) (node (lf 35737416605737) (lf 1080973872201597000) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308438262509879364) (lf 8634085132875273601078) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 15973728446) (lf 10067288086) (lf 15973728446) (lf 15973728446))) (node (node (lf 945853788618670227) (lf 1080989264223535204) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 104466155454618) (lf 102258876825640) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101321375) (lf 8634112156672061128762) (lf 15101321375) (lf 15101321375)) (node (lf 3473723) (lf 6272568601973985820684) (lf 3473723) (lf 3473723))) (node (node (lf 12819095707) (lf 1008908577555300376) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167502018) (lf 819749694476828716) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720617126) (lf 1117004871196672072) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506539) (lf 12349259798) (lf 3506539) (lf 3506539))) (node (node (lf 26940786647049) (lf 119857237147688) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898132676) (lf 8855419034664868462636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507124990160) (lf 1008922871206690900) (lf 132507124990160) (lf 132507124990160)) (node (lf 128652189450264) (lf 111062486171696) (lf 128652189450264) (lf 128652189450264))))) (node (node (node (node (lf 1597587) (lf 9328656424) (lf 122059079008326) (lf 1597587)) (node (lf 8633913990596238000266) (lf 837769596718497846) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714443) (lf 8633913996089433210934) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 1053962166686400598) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 1008916276754251848) (lf 1187979) (lf 1187979)) (node (lf 1466531) (lf 125354795368534) (lf 1466531) (lf 1466531)) (node (lf 16644833492) (lf 1080966172667019322) (lf 16644833492) (lf 16644833492)) (node (lf 3211535) (lf 792708304429285384) (lf 3211535) (lf 3211535))) (node (node (lf 1261025489527685140) (lf 131951865233432) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 860289795624386718) (lf 136347495432232) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181475939) (lf 128656551526464) (lf 7181475939) (lf 7181475939)) (node (lf 3195211) (lf 999881586956746772) (lf 3195211) (lf 3195211))) (node (node (lf 123156108116112) (lf 1117002666804314136) (lf 123156108116112) (lf 123156108116112)) (node (lf 1646665) (lf 112161729282092) (lf 1646665) (lf 1646665)) (node (lf 7584194661) (lf 8634085142770878251080) (lf 7584194661) (lf 7584194661)) (node (lf 3449251) (lf 7305703374689027883040) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 94567060389932) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 954865386053599290) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085556937) (lf 8412616117599299239990) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023655) (lf 9150621008329054142554) (lf 2023655) (lf 2023655))) (node (node (lf 1140957193) (lf 128656551764074) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503480342) (lf 1117018062383415396) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 999920078253801626) (lf 1053954475473846330) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178785) (lf 87970057289736) (lf 3178785) (lf 3178785))) (node (node (lf 6862900449933387776138) (lf 136347495235608) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161600707) (lf 131955086458920) (lf 14161600707) (lf 14161600707)) (node (lf 55531981545509) (lf 136347495612480) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391835) (lf 1507348) (lf 3391835) (lf 3391835))) (node (node (lf 24741763391493) (lf 123151745466392) (lf 24741763391493) (lf 24741763391493)) (node (lf 58829979639883) (lf 8633977040986658373676) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856929871) (lf 1035944476218802260) (lf 62129856929871) (lf 62129856929871)) (node (lf 9060024331) (lf 93469494558756) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 79791760605864921497911300) (lf 900822189384204346) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702699) (lf 126454307012672) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 8855392018564662329398) (lf 1728595) (lf 1728595)) (node (lf 893021) (lf 9150666049822886068324) (lf 893021) (lf 893021))) (node (node (lf 14027071633) (lf 1080983766396960858) (lf 14027071633) (lf 14027071633)) (node (lf 34638710399003) (lf 1080958476085461032) (lf 34638710399003) (lf 34638710399003)) (node (lf 8265136760400524181660) (lf 8634058113476532584506) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3440941) (lf 12349145096) (lf 3440941) (lf 3440941))) (node (node (lf 4228128799) (lf 981884780365135896) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311491) (lf 1026943867054456872) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400242012121219142) (lf 1117019159478976576) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457381) (lf 6272631657866327261206) (lf 3457381) (lf 3457381))) (node (node (lf 30239724199971) (lf 1053968763756265496) (lf 30239724199971) (lf 30239724199971)) (node (lf 121510062301387) (lf 8486457131592242069548) (lf 121510062301387) (lf 121510062301387)) (node (lf 1974385) (lf 1035951073288568928) (lf 1974385) (lf 1974385)) (node (lf 9060220952) (lf 114360350015526) (lf 9060220952) (lf 9060220952)))) (node (node (node (lf 1206973497100812292) (lf 126452897726528) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 62126769446953) (lf 119860458913882) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832804051) (lf 8634103147273783115830) (lf 14832804051) (lf 14832804051)) (node (lf 3227907) (lf 10738376736) (lf 3227907) (lf 3227907))) (node (node (lf 1243039678052057092) (lf 1117021359509012586) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4362575931) (lf 102260353220648) (lf 4362575931) (lf 4362575931)) (node (lf 1843297) (lf 112163608395840) (lf 1843297) (lf 1843297)) (node (lf 3277119) (lf 82472767504396) (lf 3277119) (lf 3277119))) (node (node (lf 14966841503) (lf 1080966172666970136) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172895966150788) (lf 8264961094718503436332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 109412288176133265261609034) (lf 8634031099575349706824) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375473) (lf 7674737329858134196246) (lf 3375473) (lf 3375473))) (node (node (lf 1333091880732491784) (lf 131951865233448) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8707854107422429315212) (lf 8634085127377715462188) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506990543024) (lf 8412697198885266473044) (lf 132506990543024) (lf 132506990543024)) (node (lf 100066027552775) (lf 12752191550) (lf 100066027552775) (lf 100066027552775)))))))
set_option maxRecDepth 524288 in
private def p31160 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c9a38ac7030e290a663d482988cfb1ea433e46c58f521b12332c7b70cc91eae3da86648f2b1eb433247938f5619923c8c7b30cc91e2e3d886648c2b1e5430a46fb8f261852373c7910c2919fe3c58614860b1bec18242998dce0a62002c67f000919f633e80048cf719ec00250e980a243a2878c65521e1423e03b908ea10f01dc843508980ee422283cc51120f10ebe02983ae87a701e41e9409b80e6026a04bc073012d079e02881e687ab01e41ea43d980f20f620f7c05103dd07ae02881ea83d301440f441ed80a207b2110c0770441086603b8218843701dc10d421d80ee0872822c0772089087e03b821e822b013c08a4069809a01a204ac0730129024e0398092813301cc04c410f809e043a032c04d00c940de03a9036828301d40a0413f80ea04fa0a2c07502890e6602983988737014c1cd506b867a41aa82dc03720b5018e01c8062a23714d40114111809e0442370c7870dc1438606490e0a23305bc089c04f0225445e2d986688dfb00d4067905e86271bf418946a38d460c4a3a4c5150cd10e76029839c8e0316ac12646d78b9219da35dc6d70d751bf63a487008d970c4c36587970df9445630c8674a0ef00dc83b511388820fda888c6930d731e9c35c510f81ce045c083510d834e074a823c077208d442e026803700c9418601b9060a213038434fc4170175027604e869f0e3f1ea438f43d780f20f5a883c28901750f6e03c83daa20b0e9c2175103814e0a42350c09d0d421a3c02f46a58d4a02723c6c045023604223bdc68f0e491a7634e809c8d471a8c04e46ff8f5e1e3430a4029808a07cc014805a8d471a8c3bd86fea1a7001404e90d30cf94406027817d021d43fe34f809ca0af027421790570d3943f613285f68d53009c02280c700ba1aa407e50fba1da0cb287cc0d3051543de1ad9050a1ab069c86a50f5808a02fc03e805d21e71a3c34b50f1898a119427184aea1830144860420d80de0832877c30304ee0cb2379c7af0de51b5e3bd86d68db31c9c381869a8d331b643a486988483034c120828aa1bf01cc069824121bd43b63ce8708a1d706e415850e984c2079a324c64921cf19943cd87af0f591b463c386d08c97189423184c70c95430613090c08e7f1ebc39f470584fe0c92378c6f10f721c123cec79f0f391cae3d7872a8d130c9434486f08d531aa43d4868ca1cb106405d50d9819e4362086c04f02f60b2408650e38f2e1b2a347c7970d1d438602481f521c11b963dc86f08dab037c28b819c850b1b543728284a1c3009c02d46958f521a52824c6150cca41243c550c98c2a43243ac50df8076024a86ec15b21b7027403f869d0f4e1a4a86cc073006a024a86bc6a101391b963d486e48d671acc04e46b18f2e1ac2359c6a30d66041a356c7a70d59431602d809d218a1a2a86ac26d00a20b1c0f346c78f4e1b1a38bc7a70e2d434e3d4869e8d7f1afc0c7418d831a027486286be828701d40a150d181460a2a867c18d219b03f436090cb8f521aa2864c7b90f15431e03b90c6a0d301e48344061806a01823b8c7af0ee1431e134821c828f01d40768146a18b1e9c34e50c380a209b4860c1a703cd019e02680668f0b179c341c6830f090ed601c83b48ddf01d40a346878b9a19ca342c6870ddd06ce0d881b30c45192e23c87310c961a143d147058e0a0c9a85fc087080142f63168646a13f427c37846818f3a1a043848324a17718cc1c4848ca1730a6c15650b78ea61a143868326a16b198c19350b3a0da008a344c6890e093e560ee8f94a16309fc60250af835200ec0e950ad8e0a1ba63dc86e8a1571cac3d7874ea153133c33450a788c24232852c10505791e3e3c78614a14711242fd472d8f3e1cb2850c6390ce51ade34286b68e7b1ee439e509f8f721e6284ec0dd0515426e24690998e521cd63dc8734a12f0bdc17c82a5043542563119093803a007c29c509189ba021c0c98152a11f06dc135821aa11b18dc845c105091d4226134821885070a0c0c3832ca10f099c10d508589b216cc1b783f6a107133c1e683f6a103191c282845d8f3a1e7c3a8445388a6029c22e507f8c52118423b507d8016007c1bc41ab835606a417d507b85ee0bec03b81a904d2086a83cc42120c541de02680d900c1415619e9054a0eb01e420d833d07b50e5e02983968e371c6c359c77b0d6541ce14e82aaa0e302b40598022a0df19943ae879f0f6141b60d581ad0c4541ae029841b072d41a620e83daa0cf17dc2ff8265084a02ea832c4d507f9418e0b984fca0c3035c82fc04d00c1018e06b804d076e018a3a3c7a70e8d067e26a84008333067c0518198a0bb16dc334505b809a0364032505981ba0a3a82bc7a70e41415603c841b07a50ed602680db076a018a1d7c415075e0e5a829c665064a1eb43d78706a0a307440e58022a09f16dc826c4dd0cd1412e25686650e7a41263dc87aaa08f09ac10e5045835e0862821c6250c92150c820c79b0eb71ebc3ad503f846a199437087870f6540f62db903b89aa19a2226c4c5095d10ee21d844d017540e6312862f0c9540de07a8140a06b187430c85750ade09bc0f3464d8c4a1932819c6250c62192a818ca6305fe2932817ca630606286a816c46908d6008a815c59d16dd40a62d0827b0bd9409e32b829706120bfc172502584f6168411a502383ba07e2323c6250c8d) (ReplayFast.packedGroup 6 0x1374463524789c212ba922c42724871e4434185e4a48316ac334523f8b3a081c17585810def1dd437b47858f0a1e4291ec24d0156027c148523b839e093a8d4d1a90b01489632b83012449230e3c885e98d0617a245dc8c3204222ea8a1c07900ee450a91cc61f056123f628f854291ef195c91248f391e6167c2cd88fc91e723cc2cc88f6a46f0c94384879d0c9948ce3189232a46b1bcc3755233857a191c918c6850f4948be3418790a45b473423b522b8c4a191c3cd92298eb61c743048542a44f099c0d781e8a44b167410387930dca0b92911c1b5036e188a910c623036e0bea90fc1a703d14876038840d0d39486e06e817101754866211839aa42f097c11d921583520862909cf0f005a3cfa908c59f23c5483e28f9042a41b1524905d0410c8d48261818326a40f147c2a35205807e44c245cd1f5017601d417d488f911e0d3c45c52038c4a439e819830321cd4806181827b20a547fe2f386998d061e8215fc5950b520f4a15cc2b90c0e0afa106c22900fa1a6410651fd8ada07ba8fdc263063d47e6131828aa3ef1d4c3d551f580ee09a405d51f384da079a8f8c0f30ddd47be01f8022a3db14c48f5c6430c4547a60ba80ed0229479e0bb82f104d20c7a149c24501a6025a146c293014a0a328f2c4dd0122055a8f1c51d0a8547862308478a3bf1d943ac51dd89a619a28edc63d0ca1476616c82d0a3af169433447738eaa1dca1c0c5ad0bfd0dde1bb800f070147563c886830bd9474e06a8096a3a30cdc1bc51cf8c3e155a8e6c7310f55472e2628506a39304e486e51c78e561d6c2a0860f08ed47162338484a387073c15851c1853a0ac28dfc13902a90ce630e85530aa200fc19c8378a37b0dbc2ab51bb842a0bea8dcc5290b1946de26783cd097546d626891b3827212f28d8c52d004546be39887a30c8d46b603680710962118c3a0872d08f146ae296852b004546a63b78792a34f11dc1a4815708020604213850aa34b119c25d51a3899619a28d0c4d50f51441e14391068963131c258519f8ba2173c05d819108a214628cec5d1017543b63238193a1da0c9a0c8c193032202ea8cdc5a70cd146662cb8668a32f08542c75195898619a28c9c6650c06191a8c8c5290aa5463e14e82f4a31b06a410d518b8cda0bda8c4d0f10e82461e3ce8646a30b105c22880baa307147c2c15181883e1772258c463096145fe03980d1017545f626784c0a2f70cd41d583968dcf1dac3735179807a02528bbc3d707b60cdc0cf469f82e6037c34f5175805a011c060807d0f1a1ab434951738a5e16328b8c4d702ad45be20c85dca2db16dc1ff516b896e40da0b4c169056e041a895c1d3053e0ab288dc0c5005e01f2810c5a72255406e09f814301ea12ea171c03d05c5406629b911a8ad315a42038411203115a68108405203515962b285690c4545a62f98290a2cf14e4311516589b619a28b1c3b900d145863208670a2bf0d0419f8622a2bb0c4c1bc515b8b9e19c28acc29b0555455e34584070d3945560be8114a2a716a42c95151a15a0c928a7c93b229b16a4826514b8baa19c28a4c00b20bd451e2948550a28b16948a1c5c90b2145061f78668a27f02d40ca513d8bea19a289dc17f063d44e626c8668a26f16bc334510984c605fc88451358b5e4132899c52f0b25018602680608d83063c03f86950d8144c6189837ca25f10841ce512d88420e6a895c5290b2544a63558696a24f0edc03351258e7a1d342825123882a0e5a890c2a90c45447e1238668a23b0cd41bc510f80420dea882c5b307ed43d683681d28d7f1a7435f50cda19a063a3dcc7b9063d437614e82faa04b1a3c02f4fad880a3eb23dcc2710ce10e4619883908f6f1c3c33247b5889617fa3d9c42301751ec6016807c8f5f11042ff428584a60a1410747ad8b3e1c72390c721085d1ea62d486688f4f16cc826473b8e761bea3cfc2c90d7305ec089412b81d6056c34b86930d621ae4083812b056a0b7418f46bd81aa0fb404b433b8cca1c3c193419b89aa066a189c33b0672188a171c3f5012d0b563d587530a090b3e346869500fd0966167861b05a90596074816504b20b8c09583130d791e5e06090dc8f2b032c88246a981d21aa23c7c06b21e91e360ae910e80c30364030478782ba1e3202fc04500bd016e022805a80bb011402e45838ca6160a2c0c6530b0115fe329857e895b195425645458c4e15122a3c6270a8d04ae036812a83c701240f1420f80de083a096c06d02590e46025839080fb01ac03e43c180e20f021c7c04b071d042e023810a8213011c0844107808e041a03fc06b00fd0206035808088f718a423d447d8c5211f223cc62908f10b9632b82e48963195425844af8caa12ba226c65508990bae32b82ea85d3195c17442e78cae0b9a23bc62908ed1df618190248a93189c2a445418c4e15022a1c6270a851da63cf878e8ebb1e7c3b447398f3e1ce2376c79f0dd91b3e3cf86ce8d6b1e7c35a47558f3e1d7238ec7af0f291b763d786dc800b1e5c00246ab8f2e1aaa34ec7a70d3919ee3d3867a8e231e9c38e470f8e221c3a37cc7110df11b8e38886e28da71c4436947538eaa1d4a3a2c7550e891cee3aa873a8e631d5439847758f0e1dd23b5c7870ed51d7e3c3875e8cff1ee433f476f8f721dba3b2c7b90ec91c0e381877c8e971c0c3a547278e06)) (q (ReplayFast.packedGroup 6 0x14c9869309104e20bc97583891f614c2605780a1033a0164970818922d22394029804d26114c36029804d103a21d443f805926130e2477252f986424c2497c930b8fca41343e353098642109c029804d0fda1f8c24b83bb0fd21f9c1a48461099211dc397875f0f8e1f34029804d084e0eec1a487df0162028402887e506ca1fc489a82910ff209fc2cf8fd31dba07cc2a453078b5a154293ec5a324f94c1697b8850a5f34be42d787e49e4f013c0268f26a607167c937530180a6013480f92ff874a3baa97ec5b50cd14bee97587cca5f31fb421587f8a5ef18f416c82d2a5eb215447281dd10551fce3e687f30fad4bce2d485dca5e313643d44f279e363c9c750804f009a4bbe08b8eaa9e4f013c78d804d1d713c6e793811b023a3c6a793cf2702323d42976c5a707a93af608c8f749d5f02cc050845b0b5e1152751c04f009a3abc75e81171d454bae415818910394ba60f88edca5cf134409c8150a5c721540c4884aa5c3013475f52d98236047479052d7913e1f8c0c4886aa2d323540c488748a13014c02885cd0aed0c86190850890374b241be47f383ba1fca408c3e90cd1142605980a11036142497088110f8e4b5c3f180b10142014c0288015000e4b648b48fdf203a07d41d18ff9202a0a2c121866909b613741bc4811809a062444f881100b23ba405980a125ad4b8605980a110d61f7c02c880522d24b5e22d913508a945a60268ee88a1302bc050819d016601347da845b22d2142443592d70fbd45a697087ec8a133ed428487570e1e45a2970c04d113e4b5e02c8ebea2d301440268ebf1f324b8c0fa832b0be6426618390a0903702bc050819d0f9a20ac40e81891f6a0284059845b08aa16bc82687fc864349cc24b83210f9a209c415882508c220740c485090ea21ce484682d910350c8684c82d925ae45a419052d78c7202cc05880af214219c418f92e109f90c8616c92e700a2013c02692d71d623bac76e8ed10cde3b8419082b710954b5e02892d70cde3fec0fa8fe0a5af013c97481f51ee23fc408d92d6a5d301440278f691fa63f6c08d83210fbd4b9e05780a1033a02cc0588fb709fa4b8418f90a122d24b8e028804d258545a605880a122d14b0e9618ebea5c30a741588639016602c4050805300a24b84337857725c619a425984cf08b20bec2fc92e584760a2a971c00700264b8c31184b705f608fc0e985a720f54b8e00a80070026152c0e985ab0a714b8631c90a105ea0bdc25984b70cd2188c11f8585211d4b7e2688668a5bb0144027831505460b5a84cc053009a0eec16c9098a5b71f9c465818910e542661a492db104e20ac412881b25a618dc2648461091e426423b52db8c7202c405092d925b64b742d685ff039e0a2a96ec0150022001c009837f0b5e19a415485f7099e17242e6847122cd4b6e05880a100a201347748fdf03ea0a447fc52d980a201347748fdf03e63f1a96bc2b70fad4b563f987e307121fa2969c7cd104e041440d4fc183ea07cc7e052d18b6a073c967d1cf05550b4e028804f05360b4a966c5b50ab14b2e0f98ee8a593014c02892c78a4e15d2962c7350e994af68568326a04b088415182f6895705d40874167818a059c255807f22224af2392c42f204a1c92893c039224d4b0e7d181f51f314b0605b80a703394afe19b83d2a57b03a409652bb8c8219ca95cc4b70ddd4ade0d981e6841b094c10652b581a2052404952b3868a188a94ac0f1022938b60c48c6783261932551c72d0e11236e20f8587068a0f520f2c62d0c5e18c43158c6711b2236c71681e51c4213c433a867106360c7495941e58c5a18bc716863118ce079418d831d256a13d446d88d901763734551808725294ad646d88d90c5619c4959c5d90176373455184471c6306449514cd78f221dd42bf41e58c5e181431586070c6218b469e8e2d11b6236463386750ce613dc27a85bb0bb6174c05d8e3119ae0a8c25388db11b20bd40f28dcca5631dd43a141e58176111c0f2821b011216dc95841e5803a0794957c10f05ad38c671882ff1b9a4acc2db8bef255e48fa959c4471c62129c957923f17de0224958d17720c94abe092909115454ab63cd875b0a814aae2e692a98c7e19c2953c34f254b147c2a052a389ae1462950c34f238d4a7e30784750a8d4a763338150a5370f341ff52998a4e15428e8c5530aa200fc8e8529785420ac294ac19122e14a4e2db809104990d6e1ad836d00454a462d18303038209dc11c528f807a026a899c07900ee44ca946c1051eed4a2e3b186d303f14a263aa8782a50f07747ec4fed9ede3f3c15b8feca50b17342fb52838e521cd424752818c6a148c82446878c7e1a1a92dc62b24b549fe2a9861f055549f60e08548a4f714743139048a4f3177433852778c76194293ac01903cd49ce31c8650a4e31884156526fa3ee141a92bc4d524ad49b62dd8676a28716948a146fb8df649ae3988476a4d3191424f52678b5a19a2932c4dd07f9498e28e855ea4c31c743cd864ca4bf14bc2e98594a4bb16ec92dc3070ce5495e2d79256a47701cc03b85b524754966039807509b60552928c4cb24a1495e03c8073088a0ff292ac63124a71894324525180f201d427884be917701e403b859d0b4622ea925c07900ea133492550a58c6e4292927c46308f14936039807502a9492e23384c0a493) (ReplayFast.packedGroup 6 0x206c96a41df873e069408b81d98ff612840ec806f02560e7c02980510fd20dbc96a848b0fe215cc2dd86470f421a0c28487f90b3e17920ecc12b073e0054003837b25aa065e31f92c880df069403781170fca0e7c0d2806f022e203c3f69329019a057409583a5009a065c0cdc02d0d81065e33483f51d3901be037812b074a01340cd81971d3a0fd47574197873e04ac1d2804d002a001c1bd8e9d0142001c04b85b51d5d01be09583a5034a039c016819703b24b84288806f009a4bfc24488aa80df1444062807b00d610141d28427016201440268043002641942db85a904363b447738ed725fe0ccc12b806f02d643fa0ecd31303370e949704197873e066c09592d7032d066e0598015000e0f94976837a832f0e7c1d29323002a01ec0cb800706420de20cbc39f264600540038379084e02bc050819b20ca13740cb92e083370054003837926460ff20c7d1f70a15042625c814080b7057407381090d62016a084cf13202d041e3a9870c805306940148f27009a04ac1cf804f020e3aac1d183a51ee63af405980a12662145c4088454820f00a40d2811922d1016e361818e805301340148ede80af00b403580e702ba4cdc06086970d261ac4002869d03be041a014c02900ae1f32014c12b074a401c0299311073e042409581a50166028402980511fb243847f78029200a0f7422b85f30ae64b52014c12b021206940288fd921c23fbc0148fc5009e3ddc073802700b60e7c021807108160ccc1a586af03363ea43c6815d1e22076486b419b8166028428b845508b6066c89e434b80a23f6405880a1008601bc9728fe8821304ac1d281a5004e0e7c05980b10142014c028804f0086004c345868d0e221a549888fd91eee401c084851701ce11541ee83ed200a3c3c2058333078201f4037857b0446086c7f4432187c619a2084c321034a013c3dd868b0d5a1a3409583a5004e01440218fa51eea3f543c6815d01ce04241c28387069619f2190c1a5009e0e7c346869502560e9401380b301420fac2bb845507da3bec3c384e10642128a77dcf51266e3bea3c3c1a50f761a2c356812b01ce1e1c7d38f1382d612240844787834a039c34586ad0d1a009c095805100861e1c3c6815d070a12241c3867d1fae0d2e0ef869c82570e7c0d2932502563e3c789834b02321eec98985110232014c02880431fba40747fa901f04aa032c870816b22ad3ec613d830306593e3e05980af01424cc428b8197209a1152789ceaf073e014c9988f131ef3404c1d3901c9e2702c40508015000e4c0414785b70b6a0dea0cdc0af014213740cd4eaf8e924c4a095c12b00a63ec2095c12b101e4c940d2811d018e009c1a580e702ba4332407c4ff25f104ae095805320391ef626d84a48d1f133c1fe434b809e014c7c1412ba64a069408e8027073e02cc05780a100a6004499c845508b64cec75790f309b2137426783e902821ef4407812b06961a3c34b93371e251a3e08e80c7004e014c02780430d1e016c7c18f118d62039c3c681d7000904ae05880af00a6013c7888f791f1e4cdc073812b0d2e40343588168a1e7014c89e811d004e3c4c7fa933721e64382757c0b301420e7c757914108a94cee02980511fb94ce699c839f112f144c44b5339a64a069408e91710f8d4be628092f880df01bc0d0867ca66f030403f5329802a001c269932882cf00c40b353358c3a1212993cee307423ba244bc669016602841f8932708ad06960d28896a66701440268ed08aef144c33441a5834a15da998c5171d5d3d063d0864c834b0e8c0d28f40a65f046c7be474b89121fa20d2c1a5073e02cc050804f0aee1d2c44b83a51e423d1424484550a2e1fa408d8f2c9d4f013c026816102d63a9a3a5d32f073e1d2c7a2532f8aee01341d28ea489db13b4352532d840e409a3a5c3e907d619a2276c74b09d94cae244882687d702cc05083eb2602115a994c4d506f14c9e003931523a54b7632092dca64b01340298ee4a49f131c9275323802a001c1be85b306f14c562d88668834b15dc1cf80b30142225c1d283a31e8a3d047a3850f2629068e0d281a30cfd4c86323931f8cfe1e6298eceaf0cd14c6e28f859b0a854c662938552a5d34ba4768479780da1e5a98bc51d0a814c5622a8eaf102115de0298f428ae715dc30b8572a62702bc050819ca62340041d19002a6130f342c653058b6e02442005301802a001c2d785ad06f5142631f8508a5f30e7c42984a2a5c7133433452d7890619a2941c75b0e6d45a60268ede912f01347524853a5f24c048b48897020a214c24b930490a745a497c8897020a4c2408c811b0642109c029804d093a0eec1a4928325ae4bdc42952d788c211ec395874f21554a0e97b8854a15713242834897a6124be48b4811902364c04190842700a6013444b88d5092e0eec46483490992141c855847ca2d34c2498080af01424be40ce8321084e014c02692e3261a4b5c08e849707764b6c1a491690c6e1184941847aa61b013c7ad52e3815e028497c819d009e4b8c7ad5309a61e02bc05092f9033a0134984810522d23afa984c0af0142067497092f925c74bdc9715301815e028497c819d0642014c028804f260218e498692e122d24c3c08292e3261215d42bb861f0cde0b5a987c04f009a3ac2986c053009e0e947c1811b1f614c2605780a1033a))) (q (q (ReplayFast.packedGroup 6 0x16745ea53bf8b3a16645c253698aa24da42ac53bd8b32167460053bb8aea15c49dcc423072d4b962d992e4a55f18f415182f505ee122c0988135255d1b7e36f8709064a0cb4183818105ea055c100807b046d1df613d86df0e121df411c820100f60bd40ab830703020ca29dbc2a3062a0bda9dac2a3062a0bd29b9c65526e54ece2dd85e6a76343641dd53af860e414a9d6c62d0c6232129d5ce630b42303a9d4c4c9098a3802358c63f0d614e969d28df0a74f1d0439c908ca74b16845e853a38e721d029d0d3a10b42167c60153a19cb6168c6064aad898a2ab29cfc46509594e766ed84c51bc94e6e2998622a7332ae42628aaea72f122c17a418f8606063a9cac2fb05ee09a410d53938b5e44e29c8ca59098a296a9c7c34909094e362d69298a7170d2489e5389899a119c9c3c03f09094e1613b9052a70716b42fb4c5598aa131462b538197b213145ed537f88ca2f5a9beca8f098a2a42340c6810c8d482e2cd920b25494dee1a79379a4d64a928b4c34f22d249ae93587609c47118471150bf89ba42fa02bc04900ad4d2e1a78d7287af4d2c1eb5377898e132471c4aa7898e13245535375807e0df29b9c46324594dc60e09042a6df0c0c3d5536d898e13246e8536b889617f209dc13b0632445425e51b18a3a18b482143738ab2154c1b991b0a1fb43f42ff418f8312063a9b4c61f20f54d9e38790eea45b18a49165365888a14629b1c4410bed4d8631c8670a6bf00ec04d500d89a24032959c34325654d5e2cd9356a69702e4053934aa6bb112c2fb535b84e6109c2ff53599bce168c5e853578b3a2f329a5c28b26954d5653d84c91501025601d8094a6a709cc125535183e20c929a7c59b1bd54d361838676a697104c20f85faa69311bc09e84bca68f104c1ea5345862a190433a51cda39a11f29a1c33d08360f529a0c6530a3e166c99fd06f0a85335e329851f0b36335a99bc0a3266d4cf6271926ea6770414919533987b6104c20053378282029c00f83daa66313641b88484a6531d5495248a78052229a435c02910d519263178648a64f097c1105325820e0cb2991c59f24c1469e8d3864ca6430d948a0531d888602ea87dd0fb0c8d460e2cd9182a623109c8a0530f868a0f6a97cc31525f1469e26e879b0f461cac3a991a6a60b441c2fd5301884e179297fc6530a4618b499052f98c8219e2976c41f04d64bb2979c63f0af13e3e2dd8f8ea5db088401083daa5cb0d9494c52e182ea03b40a052d58a4e4b5296bc0e105214b5631d856ea57318e48ad52a7a0be0eea3a6c73d0e991176285845d0c994a6e1a7907ea35f46bc23b4193832640ca91fc44106ca0eea90dc7730a85481e2cc8e5ea3fb097c14851f784d617f28dcc029101522560148894a36718bc8c351ad84d617e28c8c6390ce923c6731859f1cb91c9639285990b3623d2392c8f10b3e23ea106c0cb0e49066e060819a8187030c106516b860248fa3ddc4270f7545a62cd92a6a2c3133c94d501384c6486a3d7c5af0f5d1aa608e86a88f1f00943c74f5389a2404a0d8c1b11ea504260bc8108a2af00b499b514189ba4c1289ec59b240d12ae07684aaa24709bc8fe50ff898e46b2879c5ad232143862d391b88e2305e438850cd82f245aa847c589211d41161339044a02f3f5c80b8096a10f0f5c1ea8467066e121280fc3d707aa00841a191b3043d405e006800f043602e41ea5013827212fa806c139097a188417d4fd7814a029c10d802107a93f56210917a9f4f19442b8856f04da0b1c210917b0aaa3e960d381e69f1f0c1c95d4f7b8f02179a7bcc1c10b46478a130c26103d93dd60e085a303f6478c7b9c75b0d993d4e16181ea9e27069c0f54f118a52169c2a942bf857e163a77ec5ed0d32193277dc29d05ed3af606a8098947f107c135858b0bb9225e51f82ff14a9206e17f8a569023131c53f480fa00a402c2be8fe88fcb1f94407859f1bcd203e6f887e58b32166c6f447bb874a3de23c6c0d905211e1e1a78b208e974a242f3471181ea4ae2361c1a903a51b0623384bc8d63188c18986af8a66008a34ec3352245122e0d7908687d7458418f43dd8b5214d41e5858c870f0a2c2d88290870b03740ca819d05160a440ecc4d72629069601e809282c701b4075816321a504ae0348067014e003c1cb405b816602c42d792f28053016c027802902560e7c0ec83a3074a06941c2931d1f0d0e16027838507d23df21c2c04f1f0d06961cf83a5009e02cc05084551f0d031e26e815680b700a409581a5073e016c0ec83a3004e144c287851709fe013c334889707d63d4c7bd8efd018e04740b086c083b300a4987405b80524c3c0958029009e0e947c34029825607641d183a50052016c80a434b8a1a19a202dc39f1f1e06940ec811902560e7c02d834a86431364242405b834a076408c812b074600a427f850f1f56031c02d41d982560694190811700520e7c0269327084e0762190c12b073e0c841a5c34b09450c86014812b009a4c9c3f4850f09123baa0efc5b3207501be263846308ed00a6037839f034a077c014811903b301347748f8f1d7d00a609581d9005212541a5402980520764327839f02560054003832083b30e7c0ec41df873e077c27f84a303be13fc0d2811702560d2e3a5885283bf069408b802902560e7c00a80070fda077c32784950643) (ReplayFast.packedGroup 6 0x1e9c04e432f8c4a4982152c6830e1506163179188820f02dc22a409da7d202746dd93e9020e027471c936d030a2f2c31492ff1bca346418186491b9106169f488b30c0d02769f482a51b820a946eb8629054a0a7408393e91f4e0ac409a812527ee0ce45e886130cc2347c9e088bf118222f459e905104ee4f1c1978c4f0c62461c384874121de0c94a0984b1030a062c18784e5013a0f02309d3e926da041c152865506720a747d382b1037204949ff8d1e867322fc30342a5820e4fa49b682a506724fa45e243398ca60ce49f49415053a0ac40dc8dc51a262ccc312830304ee199482986e3060e50c411a4339a7d2505414e92671f4e052c30380a1016220943f3883d25b621cc14582771cf643da152c10727d20ce49f2859d08c620e430382a52781181e31c91d4867318a432993e926da0ce43038bc9166e43dc4d246079a2e0ce6329829d020e4fa47d382b1037204949b690e706724ffc5ea864d0f361cfca2642a5853a4fdca16883905490ce614e81071f4e0494691864d0f361cfca2542a5a35e041c9f48fa7026a16b49b682a50aa20ce41a486b10c0e184a9ffc62906061c743c986cd0f361cf4a0984e125564d143268b411bde314c13b9022a1cf0a747d38125285a4fdc2d6863921ce475443783031071475614e8fa7026a4fdc152942aa1cf18a43c993730e7a0d248788551115646ba7d3c5ad280d22d62938fa6916316ec2709360820f439c6f090e71c72041c9d293e926da0b746f188b511622f2c68c8b390c4a0c0c38e87810e0e09ec92990ef23aa179c829863102be102406685c10d45439e08393a527d24ffc6e08dd717a2347c32a862527d24db418190e70f164f1c8c3862f18c94ffe08393a527d24db432993ff0c4a2f2468b90e7272e31229ffc653020e18949d293e926da4ffc5e2943d1a25507e13f8efca7ff041ca0f829d0c9a1e6c395873f00de0d249ff8125289b43c45e3541f820e4e94329941f289a4e5c612544d853a18c481991870f361d04395806f06924ffc092944ba1e23452a0fc62527d24db4a1e4107820e37946e88e3927d24db46dd93a51bc618a42318bcb1a32507c18194498f26414c39e83071df646440929246820f041c6eb8653020e4fa46dc93a527d24db43149442831f18a40c7544797a22cf468f90f713594b1613d830325894ebe31f8672a58b230c8298d218b764262083cd2127d24db45998db709c6041a690d2c512924b149d78d20a8770c1ca18c201231d4ebe3148655274a4fa49b6898504f60c0c9d793daa58b4fa49b692c517aa2d043148655274a43dc69152c58efe50c42318b9f16f62f1c0c484e3211a4b1485554318c5219549d293e926da50ec5879431166950ee14e877f08c618a432a93a521ee309468a84e3211a1cdc395873f00de50eca094d21a7d24db46e18bd3274a26bc31486551a4250c46e65445805222929d7c125275e3bea34cc6990bd9230e13d83031185510e59b8bc9134a43dc68b544184f609e458a536797ee2d744e68d4721ef0c0c0c493670cc90a9614e93f7285a46bc2d682a5260e43dc2a941079a262f144d081890a0e041c87750f7826a43daa1fc2790bcd50f61819260a8770d2409293fea8730c0c929543784f61e12a1ac2d9217150ce39e84aea8630c0c271942f831249baa16c1d1056150ae2d683390562188c29590508e5b1d04396806ea8531384a13c3072321380e4da94091c0609ec5ec5425a82200f40aa542388ca138c846542184f6179a957c34924590db61b685548eff0c5495747658eca1dfaa0fcbcb04f22ce2a0ec27b2839069e0d38574a83b09e458b5369883a0f52152c5ad280e4da415282a706b5502e2e7843d0bed4f2e2938554a78f19549f4936d276e0494098940b274a1eac3a2941309c24f1c9e5541b8b5a4c62a0cc5ad0ab150260c4832ca6db4db4a04541784f60cb2a0acdc10b3a2f129ffd3ff20f64e542ab800d0cce5042a09c463089950460a8815501a2025aa07c00d00420de2a06c71d0caa194c6eb4e398caa194c71c540b862a4d1495d85cf09f950266dd84c51b71501e9ff907b0aa547ae29391eaa7cb375c2ce8bc8a5ff37842ce8bcaa35f14b429593e4913700a444d46138c5219343cd872b08ee01bc264937725fe38da303c6130c0e46baa02c6550ca63802a01d31f2179500613c8234a7ff187c2969394a7fb09dc19253fb8992131c6a047e380521f8a9fcc44907f94fde03a8019272942fe06f90bea7d34fa426d829d05624fd62a78668a7d3136c3d393e8a24b43c42719124a7e7107420f9360a7e3148c2de8580a7d30a74242924d056211a423581d120a2028498993e8a7df013402980a1016611641dd53eda7b20bdc9f5c17102a14fa604b8156a7cf0bdc17c807727bd4f969ef802327c704d49ca5397a76e04d49db93970262043a9f0c0a709f94f7e15282a7004530a632386310c5e30a29eec19d02a54f6e32a87930e7a43c44d153d982a20554068819ca7af19543298e42a7ab19543298c6ca3271e948c953d3898a312299cd33907fd4f4612f821aa79f09ac339539785460c54320939705ad4f3605c84fca7970a8c97c83150c824f2617a908f0c454f1e18a9114a78b0a942968622a74b4e942ce859917a54f0e9e18e410b3a2fda9e1c5990b422fd29d5d3ab0b3a166460853c19be6)) (q (ReplayFast.packedGroup 6 0x35646b08d471e0a34f235ac29d056206e4467818f018641342cb809d0d6a13146828d45174a350c215944111fa4a242f646b58186137414e86b527da04943bf82b1037247a423988cf031e413404e8bc71a121d3469b842b22492f1e2d7828d0b2e30342158bc71739303643988fd1a8a449469d48738ec21d6c3a9878110e52f1e4c18c23161a340c13c8b5b820a3dc25a1c6550ca639024d9c303117f09ec900871d060e1e049d990a0917b07747ba483d81ae055a3d9c27f1f451ad624e818f831e030c826877f013a0a7439693f7119e22fc09a8131092e16bc2cb88bd0c524ea44618115024a18e435a89b30c52049432a883d06921eca4d9c9cb18da2fd45ad8e1f020a39e487b46b59a76351427186b4917b4ea4a0288bc919f0a7406184dd178d230613f8c0c8d63148c31a85bd089b07742b044438172110a21ad0a1084a46421abc1310272230c09a8075209a16bc27e8435232211341ab836708e21ac2226c13100ea137441f844d1171110e18b84fd232110d627e85dd26c1063e061904d0b5e165c3bf809d053a4fdc396818f099222fc09c8131088610d426284c90cc6230c6f3834906c6349c4608e028887137422183f1203d230e31c913c91831c1c3ad92a4831f1cb414e93f701861dfc04e818f117e04e409888c1086b049421a8363137231646ff88ab1bf11d0e9d1848e886b18e421a88d90e8620fc24b88ce9183189c45f8131027204940c7872d053a4fdc32980c3209a16bc2cb809d0f660d8c1a486270ca61dfc4608f9b118643c49948740918726cc5eb90f716851ece31c87b3086b4d8427e80a7086a108420e8dd68f6716ec46c87430f66230c41f84e310a5113604383f8831f1cb414e93f70ca6030c82685970c72027445f8125027204c422690e7031e379c89ec8d926c2211620e84fc831f109c41f87f110f6063c42250e78c5241342d7859709ba0d241fa90e723220c1c89e846108ee48b4394873d21e2350c1818bf2a27b34dc5f592011c51439e27e80a7203f06740ab4de789ba1d0c1fc9361010e13f42108dd6889b22fc0988135027218a4239872d053a4fdc32980c3209a16bc2cb8639013a379c9b085bb089a2364461874306920d5c1b384712382194c0dc906d227a008c3af887710820c0c3c848c3884e20fc46f88771186210246cc41f25660f6a41fc435263911362dd851f024a18a43298639089a138c3d984b1077a1d0c1a4846326f112c625892b10afd1ece2138435088602ec46c883f118621d23a1c4dd07f2021c6eb80530f651136231844d0e861dd42bf83bd0d6b118c226873f0e9e11cc26e86b50a0a0d2421383f9056202340e9906d1edb00842384de78186413445f81390262137427e80a7086a108420e819d1bae0fd40ab4dd789ba0fe404692a6917f0a7406184dd27d91cb618b90a104d6463a35ac72d2825052e35a87088187027414e814b018639dc6e9474d853a34ac6f38d428187052c14e80c31cee375a061c14b0186194c3a68f6d0c4e0a7404e8153117e198c2618bc7053a35ac4d28b371792016413b81c11f4f07fc36786de9edb0a746898de71a2d39de09c84d127d922fe14e88bf2886379e2668bc782724fb23a6c0c308e612720a5c09d0e9a379c313809d0e9a1314253814a8e9b0274061874d02a61dfc2628655053a22fc26d82b127da47a40dc81251eda2f1c7d389a9189a372c0828e76978f1314313851f2682150c1818759178e1cf487850178c4e0c0c9a081c116653f5e189837a8e9b18a40a98fa708c618a4262937b0e993e9e26286551352346c59d90f717991d36262865519fe2ecc4c990f71641054e9ab9358818718e404e80c3092e054c3a6936d280a505445f4f9b984e261c69288ab88ca3e6a3a6c639013a030c24b81530c5213243a6814ba6b2052a41ec4c900de4dcc39483030e7a43c45f6474d813a4d5c32984c90c5218e4061849702a61d34a214153853a4fdc04e813909a23bec9ca82fb06320c5c0068013004206dc245883d06fe13e4337815323ea15c42fe80d9136a0eea3a6c09d26ae194c2648629053a1dfc45593ed024a1d344c2894906064f6a3a6c4631f4e06247eb84e321e21d348554fd7899218a45e390f716693e9e6128d151f37138c9d390f09edb346c68a8f058a3e150c878873d0eb122ae25384c90c5202740618639053a199ca0582b120f637240928131231e3e9c27e831700de4aac1a489b517b2109c2279125115622e25ecc5ff20ee0eea4dad15f0739030e2dc87e50cd2130c26d84d10186501445f414d8c4e4d02061c5b90cd2134426187e50c52030c0a5cdd70caa511a061c6290b7219a426884c30fca194ca21829d0b7219a441c82b10efe37248c790c3037204d40988115029a052c09284c308c618a47d3847900de00c45ec828d05ba030c08b81891ee23bfc4da8f6c81873e8c7828f9901863e6a7d3c7290e621cf48788d150c0e2f1a061c1a10185372617881a9214209ac10d4bd9935226144a48303268126d61148b9e917b38446968be1137622f45a548c19bfe2f646938b45117a26d245fc9a11a262f145998dbd117b189c87b48738bca22c4282469f84de4ada0a9d1d30d3e054a41ec4d1097e407c80b8fd7016e4f7241cc29d0671184e270848e8c0f194c2ce936e813b0a7404e84e582720ce683d82b0813b) (ReplayFast.packedGroup 6 0x111c47f88491202449447c4447867204c4092863f0c7202748268597226a4fdc3368be5181e3044605851f0b7a4de42588349077a111c18b82f5040209ac3a686771b421dda336c3390262049404e93f70c7e18e48268597226a1954313866d05ea080443b8e631aca181c18187450f2212bc3ba84e124da1d3243bc6550c4e21dc181827b0e3a1e4c383873d065a12bc0c084e10cee4a8c135916e8f6f118c2328dfc8cdb18fc31c904d0b2e44d418383170cda1edc21b88df83024a8a3dbc6270f6e21dc6b24841813a1954272844327ee189c19c90eb108223769cb89b290ef358c8928d5e908302748268597226a1cb4889801304360bd418384990052511441b920110d508c62728d21226a38ec3138e29002602c446e884110ee237c10d86530461348631c863f27ae390c6908bf91c7e44962de82269c5302749fb844309ca189c19c90eb222638a472182b103724d02889c13109ca4fdc04e872d056241b40e9800f007e111c9f983daa1d704c430c8471002a0c4c1a18447062e4f3c17a444789ae10dc1fc8149010e4a8c27a80ba886f111c21b80baa1cf1894324409d853a0272635c4c718d51abe29886aea12f16bc1b19112a08304e417b501f8c623dca7d3c35d09093e6e01f837b1eeb00840e94f738a3e166c9b84f059bae150a5a2c4c9168938ee9e1913527c938e69cb82da9c6b166c907409da72e0ab404e82da9c5335241818bf89c4b1b743834dff8b46166c607468184f61a026fcc5cd255617e488485f69bcf06e45af4dd78ebe3d026e8d1351a3d36863a29246844f168c31382270e3a1e4c9a087810ede179c112874c9a43391489a8dda845b359489a8d22844f089c3c0875b0ee223f4116874c96bf2d7c3264c6f840216ec2c04be9840208d25afd04111f9271e3ad90eb11f926ce16d82ac8f6f0c0c3db920891c718dc46148cf85b641ca461c1050dbd1d0e1a78d748dbf1d0c2574357869e35b2061c7630da6408a04ec357018602746ee80c3013a0d5c6a58bfb1c92167426e91371c9609ec4678e3511c6381c26e91371c9609ec181829d092e273c1588d9b03721b7c5af86cf1185238e181859d0ca618a426384632891233e1ab80c3013a04e426e88e3119d230e02c81fe86af030c1ab8bff1a9e0c0c4e9829d0b461dfc63b88c309b637e4712813902620ac431b8105086a06e41838b6304ee1b7c3aa86ed057a18442a148c386ae030c70588c3226a3782461c3570186353c3bf8bff0b46189c72988c31c724ddc4d948c39a9e2ffc729827b18ee274c14e813920f638946378105051a2d8c0e08f608e97166c13f874b11f921ce3b1875b0e1e1e0419288399a42179a221c01d27c50d5e0618dff06ae20e4098843509ba130c183859b0c4e34644618bca86af20e46ff8131086a0bbc1ab877f23d2030c15881b9088634645e5859b06062ce413b88730dbd230e181865320a609dc59c4443856206e489b8497051a110c5d38b7f17d230044a78ad90efb041471444438b36110c181877d16ca27546d0827700b23e9a3bec3030b361df2221cc2b1a6a35444c4941d16b510d68c8843509f90d5e3348839024a37fc061809d06ae4db42dc8dbb1796166c32986271a320c0c30387910e8a1d7c6e88463095e2ce42708f792556377a1abcdff107204c414e88c30886030c24e835717e22f6c2638f74919702340634357818637fc41c813108860a7446191371bae1dfc8f4828d06ae232c6f384c71c3a31ac4e38e3b28822d6a6f3d1370262110c2cd86530c4e1e443af8de711da2d9478281c12715379e32986270b361e443af8131088601d496284271bce0d2495248cb8b36189c43c8d411e0a131c1a4818e86af04c414e88c30cd2110c46583571e0a029c1fa901e9baf198c6eb8f9b06062fc42318f731eeb2fc423188431ee93e6e6eb86631a82118c7b98d4108c621e47bac59b1e0a0d249bc4f738b36198c6eb9379069e2eec1818d069e0b01d441f8de69bf3136c6fc4e738eaa4842738c737091d38a613f8f709c0709dc5a34dff89a204e46fcc29d27d9375e5ed83031a513726092815098df47a4088801d054e4e525fac51d0dfd08c617a83072401089e28f85e7044e08c490d874c97e709ec181940897d71c743839416978f4e842cc859d0b3630125a1c4c92701233e0a893d9016a05c484b474d8a3e160235ad2212729063e329906f2549052e37187628187233c0c780c3209a16bc2cb84dd0efe027414e82b127da47a40dc8dc9024a0a348c783070d6a1d345a1814b098a2fac3138c0516d6320471489dd04ee2f1a0a5ce2117ee27345ae8d9718de04140c4805921de052c0904beba6ce2fac5f7895511562e125f5c30320a61eac13b874521e22d4a3a6c77f0e9a2fac2628d911bae2fca5f5cbf50856375c5f9912517d5375e2158d3b860630325facd91177a2cac61f89991b0e195413d90f7178f0414738474d8efe1d3433184c5178e10ac6068ad717ea253402c827f11fa3dcc0ff4c0d84f640a41528324978f2ee46ca877d8efa21ce3aa88fc8e9b1d342158bc7181a21cc89288fd17d930362158bf510e623f25e3c627060609ec4d993411ce619549ea8e1f020a272a3a6c74d176e2ee47828bbe8e9b189c18189b3268219546ca46b58186137414e93ed024a0ac40dc88cf209a16bc2cb809d0d6a)))) (q (q (q (ReplayFast.packedGroup 6 0x4642606cc4f088a322c9d3885710b210dc27b8c2f23220c6460f82ff060e109c6068b83146616dc19c45eb985e4e9c31c8c4f088a322c213850f0ce216ec9bf85eaa74f313c22284d5084e4dce6468c6520721e843419373185d4e8e2cb8338a74318fc2ed86728d331a64323539784fe414a9cad2ab0b9a1a1c88485f8a71737e43435373991640a482e8b82a6e30a841565105a1da1cac39f936f0a3213842788c6d098e01bc2568349069e0ef4627910518fd4dbe26a8c4ea6b313dc28c50ed8a224dbc338867504e2216442b937121da323428a8511092a31743149373191630bc9b7867502e219c4138831f060e029c20f81951ea631b49ea8669098e165c9009359170543b6519937319164dbc28886750ce209c461783070b76060442c88570322176464290bd21da1e8433086830bce4dfe13f8af0a6f706e42a4537985fe1cb460f50eda75a43b29b9d36f10b2215c28886710cea456c1389371832228ca9b7cc2f0a2a18fc6428639191a4dbc64593151706060485e87a50e1e43bc578536f8c723234617862b0a2a060432387a50e1e3ec49b3cb830cd24d662db8c4e86530c0c13d8328a33b173c8ce535789e214629a0cdf30b3237d2994c03900cd475603a807323a90ffe039807907fd4c7603a8079098123e603a8073013e02a447c52ff86120c92977c0cf012d4b6e29583610aa13ae675c8d16a563047408b8ea88ad715ac31152899ace13246b646438c8615d2699c3751a654a0e233846b0ddd49b60b686eea4cb05c40a75261804604d49f34fbb83a23eea78dc20704693ae62638d129d433c6c75c92ef1d41491e1b08469090948862e3858ea43743242fe520f80ea01dc17d52098b5a154a8eac09f01524f7280bc079202d46be0bf82f6a33f04d40aa5189974213245d351778992142a8b7c4c91a2544f604f80ab0515234609b88d0a19302e4864511384be0862083c0a3020d43ae01f855091ff0a8447f50d1816a4342864c0a70515422e14e82aca0cb05dc3775017866e008a2b4cb4703ba3822206c40d0ad10d0e1a183d29fe30c0c9fe4fdb84da07a27e8c12f02a205bc07b4fcf8dde0542711c4c924493816268846f026e38149b484c09c0b134447e84bd07aa04dc83847b78f6e388c7024fc1826612f27ddce3905593d9e013805c9db31dbc2c04ecb866a38e2762c18921dd303e6078ec51f823eea71fc0f10c45172e2c985cb043138ee91c85529c730a7c15080229a670d846db46bd807a1af2607cd33181d115620b84549c533f442448f669c433fc477081f51fb5387675884891dc938067b884891fe937f601488209b8f09bc0f44bed97da4f626dcc2b305620a6c16d4db7a52e0ac414f80229b4311dc03784611c3934ce0fb81f11d95064e18482ff0325349676f8fef03ea3f62690c1cf04a131260489264981f3f3c7e08ed8981718ec2ba4bed82e605425e4c4dd22d923fe377814e91fb134425d48f9833a053a471c82b10aa4a1c47248dd832202ec042917091a311bc25e48c5885635aa461c1cf0aad22b623683d487870f0c83248a987fa0f0e8bb83c320d11b7e23184c70dbd226e6818c23020a260a41bc029106d160e1008582912b04e42604583877a160a2f7c5ef0ce1223e19a839890ef147c2bf4115822a0a74156809d092a38e2424c46308c238823bbc4c71891045614e87770229211e16d82aa9083118c2308d328eff189c9914777a72e19144d94115853a04523a2c1c10e951b7ea19879289df131c2308dc911c5052e0a5823889cb027419cc4d70cd108b69fb809d02724e54848801301760f142778f52822b13941168339022a110e6ed84c71b89045609884e508864fdc3bf8115013a18e426b86690b721dfc32f86df098e37045e28c47115236dc31b84b108ca13844d08b33020a0704247928311f91b7e04e849906ee1dfc6dc866d1892371c4d281051ef90ce611688dd09ca027422193f7067243ac36f84991136131c44a46df8c72444a303d0c9242104c618c813105ed111e1a78d7684630c5c2e88672845b08c40a9809d09ae111c31c86690b722f542ef84e50c724f5c31f8627045a37bc18187910ebe3de45a0444784621ddc2238bd50eee08c42238df30eee08c422387b7013a4fdc31384d71a462314303866906721d142dc812502622122223c09d09ae19a42dc84990efe0ce4098812527ee1b7c2238841108e2e0c5f684b10c6e254c27088c29083111c0a98bc526f62eca36fc339026204949fb86df1082118c2328dfa9083027426b86690b7212643bf865502a621049a5922d08ee0c0c3978b1b0ebe49f2420cdfb11a23174258863709c2230c4dd46df8dbe118c2328db68dbf027426b86690b72126419c8131024a1dfc32a815327ee189c36f88410606181c9168745111e212625784e1096121060a9937b19fd1b7e36f84e1115212c236fc4af0e8a181c6138d250c6e1b7c08289868eef08c42728ddb09ca2f2427288ad067204c404e84d70cd216e49fb84b109c213943bb88411c3e1184700484189ca345c80b84611b8d1dde04e84990efe054c27286270eee1974301865327aa503470f89cb0e6e422a3bbc15309ca1ddc6a28e0126960c0c916477789ca345c181815309ca405c916866d869e35aa258c4d7233e19c2223c46326fd08c611891350caa210431c863f0f6e) (ReplayFast.packedGroup 6 0x3ddc15b8ffe85e70bcc86693c8a74f14bc9cac5d30b1d4d4e17f8309204e0c941009352a6fb09fc9bcc30926df195c17f9052a3eb070498d4917a3ea245c82689a6a6d306e483951f5934e16dc4a785a913a64dbc4ea91f526d2273c49a81c104f24c6c3b186e31e3625dc04e89169e370c0478d525da4ba0c92165c6230af206cc16553738ba615ba887c00d221d0b2e13682cb03cd4dbe3f78197271616bc4d34dd78382375c98d51f5a6d2273c3f781970b2e168c2cd859f129e269c4e989d50a5e174c2e388c325561a1c1e3817f23ea441c8515369934e149c2d9855106de4b9424e5367853e0aaa9adc28d26af16d40e79318a60716d42a943fba1420fec9b052f78b9a16b49ca85f69ea70f347a951af82f246ba974c63f0ba615c23f6c1dd0fd93b1e7de92e91d8d3ef67de81f503e63f0a7decfbd03ee3f4a756c37f09260dea025c045008e012c75652f583e23b42977d36122124282976c4cb09ae050201ac03525dd426e01d91d285f341fc230909a821316ac10a82f905ea187c07981090b2542ce29790b2a56316cc2ac52a589b612122e3c5c722e51a960af80cd0d4910962ee84250ce94a161358220a50318d40ee8560882b10541cd4689a04e0c243444fc59f8a3fbc0f88fd8a4eb49d405d4f0983ea3c22937d223043148a60bb82f120353d0e7a283a51e85488620e92be8d3b488c84443a987521a7202ec02500b9472e2d0859f177946f692991b38c6218bc61c5199814602dc22b518b80164412173c29705cd458e0bc813e9d3f05f408948e591ca4ac474f51619362373c0828c52a20b007c1bd47158e2a1a6a870c0db22c540562d5833884cf2acc48d818914bd06be0d7826703cd3ff69ec8fa182de054220dc0d70339019608981110146002c032433d88360cf41ce4f9f94ae062448a48e18b4e23827acc3cd22f912f626584f109793cae13781ec9e3f138c8e54ea788964a12751c59f0c4e48ac3028603267d0d1630e84bd09820d149b44c0b8e661cac387874f065a4d6c28548ef883a0f4a373c6e70abd23b601f901691d31c74937870709c2509c193455d8aba400a40cc5af0b6e0a32350c0450d410e3e0d981ea866701dc0398249103108762058333071d03a6074815b025906de10e8219036e1632472c11d02363c62471cfa11f3e12247a748e18a52163a46ac5c90bf1230e2e4858e8d83133436048b38192017a44fc52f232d21e60278ea310f23cac08d8f1e90f3046408e8f5890cb186c30c8139231646d242ac0b3016216ac2d885dc90574c5404e47ed852e0aea1d1c3a320291f161b4930683b7046408b8ebe832f20ac0ed88ef25ee065c0ed88ef11aa214c27088550fda041438f92ab25e91c7e028804f1ed1158614b8309057513b62cd875b0ee2478c3a681b90402092a13ec5c921c1076e0cb8029113e02c405081db05161ebc45941db8e3e239431686470f4a1c3c3d0876b10f2065c3e2805300a2013c0268043118616ec2e488e90a4615842af92f503b64b74320886505fe0a6c16b83070cde0c94193827d03ea06047758ea71c3a104427648c3832e16c438f88e50c5a191432387a50e1e21e402885f904e6230c16d88e291874b7495d8865060e45823bec1051ed11c7e284819791da02c4050804f032e215446a87ed10f20a443be419791da065c4708ffd0b764bdc477910510f1065e0cb871e9087149c029805118151c7e42188ef00a2013c97b885525ea1fb438f8f68908723b44728ffd016602c42ee85bb0c5a00a4323889f0f421a0c43c827f0bce165c2d0859f108622cc47083650a52230a38fc10511a90f0638f83c0a32f16ac8cb4ffd80a2014c2b988ed10f209fc05080b10522239402980511ffa3fd42ae8fd2a30f0d2421383baa2c30bfc19251058b3e193413f91fea1db16b41b49298a17715b46e3440d89c21032859c5a524412f260488bc890ef166c43b489589a222523a6c59b0e99425e26c9096954f2a9c9be4dc98b164bb2642c59b254931b62d991bc98cb16a48b047b181821ec2468c4d111a1307e3299280916b189c98146b3808e1aca1fdc63b11690fe61fd866707f10e9e1d3802b00b9216601b90b290af189c91445eb90b2198c87685eb181a31b442b8c8d1466135c95184e118ca18bc23291870e8222a66e484ae90b34dbc51988590cd2313c3d385b7022a31fa42cc857191a307c42c8c5d09a631948d988a90cbe313c51985eb21da134c2498c410a3213dc6068c6d18ca119442b8c8d0c5e138481c87990e6a123433485af0b664dcc63f81510742483437781b9252d22a632b86251151216687685eb181a21646364c0d89964d5a454d1990f15216660f885909c2215c64686570c4a43b451984d702a219a409285970dbd21662f590ed26de146242bcc2f26de215c181936690af28cc606849518ba17ac876936f0a3213c442c84f710ae13d405d8c4f27aa31b42708629010e22a42cb9091024a1b7a606cc0d0bb632149bf8c6509e231b423284e10bd6126424a8c4118ba441439b90ba981b4dfc63284f118da119427080b90c7217ac850826d093212546208c5d220a1cdc85d8c850f1315cc2b88531072d17ae627843f088a31046458c65274e30bc2f587830f121ce43878c0d26f24dfc27084f118da119485d8c850bb6428457883070e094dfe31c867104e2)) (q (ReplayFast.packedGroup 6 0x50ca7b5c5d3057d13067b584c0a5eb1684a1052e98a5e520a8b1d14d29290ade12d82b687930f248b14f1b8b3a3c6a702c1f725e914ee00e8e04822b14ec08a4df99bf21a1a857c5b7215108f611e90ae851f03841474fa789b23e9a8d2c52f25d1017605f805c918716944615147899a46922e3c5a7228d05d62d285c6828f05d40a343ed81aa0fb242cc04d10b1192631486488df718a437d45cb8b4a172a113c653044d464e312919282c7011c0b14057822e015a702c00b1c09449632991249bf314246fc4b4389fe2d0a09dc4fb0275211619a833f090912e625c884484db09b40f6549fa55651bc343445d923a0624530432386461172a4ec4d920b9526e13984270bd920ae268882aa93316c48b2549786125232a4ad04f0139524e31a87eca79316b49e4515b8b46494a27cc4f922b5524631d92d5258e4c641378fa4a91f0624855548d852e42928ffd1ff0c8d22a623188a8a9171474226536589aa4d92a44c1dd1fb94e26233938921e9521e2789360a8031684a00548589f6521425f84bb02ee186433c52f9817613e42ea92f9290b199ca2052f9897e12ec80d86190c3a4be433c91e70b29520e2e991730b2a16ac822548189a204e4a08547f8c4e18a46be45338a5e14cc110547d893e112c2504f5f839e36e277bc365260d3bce7af8ef31ded51ee06e819ca8f3130c89b515985b24562a3bc27f1fdd51d62d99138a15b42b415d45578b4e155a38ac657052e1bfa1a9c02f06a61c5403f5473a89218747ac47438e86370a30ac51d0c661852958c63f09ea17643384a3986ca4ac2502ca39140e0bfc5024a3986060c0451c4ecb80a63b2a8e6c62923993dae09f814502f212ea3c3c78716753d7e03d8ef31ebe08cc7b55471a2be0e5aa37c26d227544fe052913e86e70074010940f06e60df23c3c787166502660688098a8db100426783db07f151ae31f86748f731ee433a546999560624648441388260f4a862c03b02a9011602281f504aa4312a33c20727e151963c586090a8112be3f684af08991bde2c086f705c9518e8af8398a39f073c3338d33239e0ac2890d1210ca13f06237846d20a123164628dd889e713cc7e053098b524c221eec0210432087c13583dca8c30f348a245378a6e5122976c01d0016074a965c03700cd052e0a585429fc74bb43344fe18b5e40ea7e5c1d123813bb67f18fcb03e63bb27e4cfe11f263f242808fc69fc34b2ca3081f31f3214047f054619d7e140477552cba5963f7aa2fc5c90ce5517691c855486db149c1b6545b80b23b7a7dfc1cd23810a9613d8329054a179a785cfbf1e1a3c1c1128f0a833f10fc0cf484582f22112a2cc1790ddd163e6e3858ea8af12ac16854558b6216dc22b53f18b324fc2a29c13505f608f40a7537b86924deaa28c3b520ee17faa27c5ab042a164aa26c0230a6e085ca24544ba7124702a24c3cd22a5511e0e682b0a887511c011408d811a510ca23d02d06ba4a9285fc0a1217e037c47683fca88b035404946df8c521b7a624c5b718911b6e2d085bd0a461b6a7dfcfbf1fce08bc7e14fbf846608a47df526582ee4992147c2650be60a3a83ac3f90b6e41d42678400a88701cc0469260856f0adc0f1521d855247ba1c8c40507420e422abc5290aad43962d582508e37058490e456b81c2439210ec4170a1e13f2085c10b0e3608722b3c5670ad5510633886170b1922ce0fa88b2a1cb0994872543d85fe1a22a19d223044138fe26984848847108c1ce40ef81de38faa18c04d01b202ea1d7d15f075d47be18991ee81db03b4880542b810a055a77cc0bb233a456c20b85fa99bf194c66f4ef39de608bc1128ef89de73bcc1148f609f8313447e04cdf8caa195c66f542789ba0fdaa0bc4f522b51c8e01f837e878310c41e08722a82b1b642184f0985f605dc17a4e9d9e1a3c2474e5413a1c23b1aa04d4091209503626489f4a81327e40c489eea80f3cf475281f51e7103ce079813ea80b13244d053ff85fe28ea992c189264a141a9fec30314114fde1d283a11dc54fce06c8068a3a347441bb53c18b4a450c2e493c126c217dc270850f10a54e6e2d685270b9a18fc9cd856e91ef0bfc14b830911ed3f961038fe4a2670c04103827b0d110ffe2d983fea13f40cc84f902691e7165c89988f287ff13641b783fe916f195432b8862915f22dc26288aea7d307949295249a49247529f3c07300ee1c029b1c5af26c53cc611782291e614e6e056801b0b9a17dc225839699af189c66b4ed98c36187c2b746db9e36081c76c86daa403168490050dd840e1a22761c6e5204d3a660398075029e02a404f819d09ae493274bc0ad0152492c24a84fc9d2b3a5c7618e95044a3a62761c229045e3b0a769c0ab01520c7a760c07700ea437274bce971d8208cc76953738c7e14bc9b943738b660dca99ac5b30aa131b626c836f266a31b28bec63f2735458e00f846d22fa458c25d53e59536132455c53e389922a4a9eec07700f240820e4c52d039231b2556caad15694f6e329859924a54f5e2cf85e6a7ab035c88553cf895e0ae2906c59f241912be342876c85bf0b7c2574717922e2742389c7170e250fb61f69178874f032c1d3418f8b36063a9e4c44f0bfd4f1e10a821703a5113631a844ca78316942e493c10bed4f0e2d6938327834bbc2fc53b39e5609842fc53ad9fb2) (ReplayFast.packedGroup 6 0x10441c688d309e23e2202fc053009e3c72001c62d0c8e1e6439a864b11920e3427484908003065c00091710ff900060cb8dfd092620c4008862d0c8e1e94387879b0e56017c00080030056048412d8255064a198c23e8824824320c432282250086435c8718ed903c5017e6fe8197092620c431686470f321cd4014805f0d161a343a386c502421a843e087c321fe1184275848e824320c4008862d0c8e1e9438780b1009e096c12a81e1064a0c0c0e28f6304823c6208fc8310c5a191c3d186b7005202bc0508053009e047c090802710663d540ce86d50a2213fc7bf8f81080e0832419c8310c5a191c3d186b7023e04840138029015e0284027930d033a1b5427f8f87080a0832038c07100da3d22418c8331bfa126424b92fb015e02840ce8225009e127c16c92d31eb520b6183864105ad208631084848e4b025c0a745098052208411280af0142013c392819d0a120b6496987cd25d63d6a284c50910651c9628484991065142641380291042014402985730b7640e43d086830f361d6c284901d0c7e4b242ba87250a3620c44168053009a15048c385e4903b166482447e78c5a16642de91fe8faf02443e3c5b704a115762da833885a70dfc9f74259860e16ec9d7422585a6157412c87e7092602bc050819d0aba09643f392730ff600443f490390f36089437987d70f8e136c0a8908b024a1f6c3f5c2ff05cd1f1e2ae87c684b3157493987fb0aba0b4c008881d04b21f1c0cb87e920721e6c39f84d70fd619a428c8597084e112c3fc941f0f991fae26b84e109e21fac26388a884b31574008818104b21fa481c87a50e1e0c9c17f884a84b30144027830704b21f5c184884ba1161f6a41ad0390f361e94395870f216a478240ec4ff08e649cc24f4805853a41023efc43f1819157679380af0142067484590b9055a144430d87b887a349c495242d3844a00a44289273114e0044027804d05a6060475087e285a700a4845819310b9089632082d28023089400880b101420144026881d05223492112c2250a1221fa112c011044a014c028855c844b08944258011009e014412c866b05a508960088051250e2072008c011110e08941e88196844b21d400888870a1221fc27f82251116214c9e084e1110620748c893610a463802112c011110e21ac029804d044a21ec91f886e844b207443a90390f361d6c008888710d6014c0268f79106a16c411283bb088221ba112c8750c5e0044443886b06920ecc90585f70b92220a02dc59b138d004640e805b0022089498988790fbd08960088e1d111621d43178051009e0b6c320829b05ae201433884d70b7619a42cb91ff04f220d4112855b10a9004670e92f309e202bc008850d0a220b6c96e8fcf10094bce70e886b016602bc27e886f099e127c23383630909387602d886b0932214a700c3070b760b6442587df020a11340ee93ce80b7016c44588750bbe02c40508053009e01343ef82d9103a0a444258e01020a38740fa871ea03b014c028852f0ba64bca02dc05b10fe18fc2ef805300a2013c02691a50ae64b1c2ba85bb10f61c9428d88750c5e387482191ff03ee2072112c87f0c7e014c028887520721e6c3d087710d06201480e884b044a18742ba501d8c8a3b62112c5d3110616642dd801325ba0b0494291eb10f64f5c28f8f050e9a09cc4378225252620d276cc2b505b5016e2ad8ed9100a21bc02d904c9db319142708671112b190416d43d19fc221ba10bc139042e46ec1e88894842f18847a5821705f51eee333926e87471eec77483a320391a7e30f861b0c4215d434f8ed8a7ef00fc895526f8b1a164c135926ea46309a4a1047bb8f764fdc7724f478ba60fea7a2ce9f0d72464278bc0f528213c5635887658eca179a3f6c3090fda48c485e4877990a1dce3b988769e033ed478a91751e89351e26584d308e11c6e3718f1a8e273e247db8f1722ea3d1a1d0cd471aa2138c69e4355805e0e8419883910e260d5225ac06b00e23c0220ec4b5083a0d0a280c5010e35042e244810aa97f402ca5ec27704fe304236cc6270c523852217c403085e1b6403e54b184fe09ec4f45179a05a12127c2c6231e9711bc23680229e43323c6b2830919f929ee7be8f871dfe3d2c7908f8902ce3e12408c61d2961192653d8a8b14fa2044324500b96e62b8413d8b1e98df165c18a93b518de19ca7fcc3f322f10f461e893de84af02dc1e9420f8342095c1074feb9dba17847744701842a1c02798c13d0e4311bc07b471b8806033438d872081e705dc17780f288b7028c05b845a809305840b58f5a808f011c0248f688abb402c2ae8fd8879f0f3c97c43fd9e623bba114cfeb1e2a08a47fc41a589aa11142ff83fd01a606921fbc61b0c3e15c20d2c3fd034a0fda6ffcdff180e167472e54bb883e4afaa5cc64109e219d22bcd4710af13dae30e846708d23dac1ed50ada15a0c9a93dc59f24f545461849151250152de313818e8de30c2437882e6a96b0d942e351738ba645ca1f6c3ed04a152ce0b887b8a96303dc35742e786120b9aa57cf2d295b076c7ad509581e6425409f54ab94aa132452d54a99676167c59f54a7939e166c4e954a5888a17fa645cc810b36322aa51d4a313ba166c4f154a38b3e16644ed54a19352167c4d7549588ba2ad2a41c90f14a2062453748db91b612eaa10c61b0c42))) (q (q (ReplayFast.packedGroup 6 0x512c08f42618cb2182495690bc84bb0904311425b823e000423384cd090a492ca3a924706ea4f149ef80230c4604f41a2424180024062112c45d1b3d078e14e831283ab047c18c831503aa226c0898e7883ab075408f83150c8a0b6c74841d583c6047c18b831503aa185c31f86390cd607b46d78c451b6a2cc48cb81dd04fe0a3474141d583c6047c18a83070c1a180c32e8225188a36d4598827f064a1c2437682bb03aa07748d28dae844b078c08f829d014204841128b2f0482174c29783fb113e188c6d3828d1782119c3a1827706ee3a22120cb2f023e0c5462181e3053a0c64183860d0c0619746d681dd057642b4376899d0e1206247f882411781089605081e30242264c0508121044a1974183827f064a1c24376811f062a183461a90a51ad10906050811f0b5646ec09c813d1fc629ba112c0a102422c820f1c11f062a0c1c329860d0cba34346208db11b122cb413f83250e121bb4852899a838b13c4338419784fe47fa050c6550ca636540508d970b4a065c0e28d8f1a0a196c30186590cba23542fb93c104e6109c6cc919321021c3c270934d0649028632a8d05032e02849b081e30caa194c6ca811f04e609ec5dc85ab042a465c33487010b2214d41f388ee83c7195408f81970142428418385df038a363c68286590cba0c9438586830bda23148b18a6c814319546cc86030c8e1e9438786551a0a227444c86570cb219740f18d93164e09fc192832d1d1a028415a81dd04c23a120f1c5df032e195468286531b2a047c44f8bb904f60a3474641978caa34143298d95023e16ec2e985c91b26365c0cb8d99044a0c540f141978caa194c0cb8d94844b19543298d950b92365c2e98d930b76341408f8241044a04c45364241838a10d2112c655023e0a8c0f141978b7617240cb8d96841b175c33941c5838a19543298d950b5235aa0f1cc3b164e078632c860904fe1d9422641c58caa0ce453641a38a6a23ba0cbc6030caa341432c91ff04fe2c9a091c5a511a9047e32b865319621954654811f024316a4854411f8cae328a08ec1051cdd040e13d83250e161a0c97a4101a09e2e2207dd0b70a1503be000900d236a084c7a540b38c7e51ac33883070b760b9430885808163174c95440afa4da055a050c15f23fe1a6412e8409019a1a8a02fc4f11a0d014e32a904a80a303748fe404f81de043a026c1cf0b6a49fa015c4cb24cd00a641082b0802b0ac431092a48027475c04e401188c21bea003c4cd23890006003804d014202c4000801505160144a03802b01f64b0a003c01100020054028804d014202c41458ec70026001c0e980b3015e014c36a851527ea0eea008c04d014202c4000801505160144a03802b002220dc13b805e802b00ac0588029015e0e1400a8f2d009e0134a5640439f263afc0f98f98802b00440158189032e010c2d88053009a005400391dd06723f848dc844b09320eec7af837e8053010c2d8802901661ed419c880a808700ac00080b10142014402682910086501c07d8eaf258503ee027804d022e047475840b38056000400880af014201440268197033a0624961404380a2013400080b101420a4401580110b2e16d42d585b7280e010c47a827f00bd010e0008051009a02c405082911d8e06e40148011016609fc45288fb0a3e010c782890081670134058800101420a4402894070056017e027804d1dba04647b8402b8002004405980b1014201440268015000e004c01587f126160e1c76381b903a608fc2d885ab0b6e1fe43fa83d504fe1d2c7fb857d1fcd010e00a80070932125c169402b844a000400880b1015e02840298051009e1fa401584e100861fec421919105b20c7c3f9805f0fa60a2c13b8e2880bf0a748e140438fd20044112800100a2013c026864520720b6c3d2829b25ba190438787db05ae0bfc18383251fe209cc3e981cf1d8d00ae01587e9002208940008051009e214c3fd82db20720a6c32087a505ae1c3c1838ff11ebe1f4a015c2250fc612643fd80110fd218bc32387a50e1e000416d829b00a2013c7af87d3105a3fc2000c0010f99000e2de92f4800337f402f8493104a00040018117030214244188dfd00be047c3cd872b249e20a43ef8822800737f402f8493104a0004413810102060414418862f0a12004402f811f0f4a1c3c3d186b70f361cac3cc87fd09ae000c312802900861184015811901f620bc09181e103460adc36481c50f7e19f41c5866902420b740588053009a004c14a82e105623b5411085ab24290786029804d1cca39a428884891cd5071612d86cb056d048e2848001105e004401488310006047c3cc879b0e561e8c35b87a50e1e209c082802b01f61184080862f0c4a010c193832b0cba0bfc12a81a303c61b2414c86ff0a4a1efc33e41218a4a1bfa015c62f0246189441a91e108c2096c331865b034611ec0f1832d00561b1c34588b2823f191c81c862d11ad017e0cb80110312000405780a1033a01340ed8f2c8007000400880af014201440268003032e06740c48eb502323c8a001c0010006046c999400380020144001805f023e046479180510a223cda08fc051009a3ad42888ece80bf4cac000400380a601440268ecd02323cd2000c71f0a1220bc027804d1d6237f4008811f0312065c2498183030e0604418811d0002000c0cb804f00be) (ReplayFast.packedGroup 6 0x190442f84f1038a19d485785bb04e20c1c18e8b89088f0a9421b818118190c8e2cf8ca5014218c4323879b0f421e94341870f088e32ac2649253238e480c9ff83491712450421383231df9111e27890af171240a47d88a3b085b109c46f403380661272207c639232252cc9b243df8c36187c14f945f2112230a094c221250a09a433940538b9216bc09483df0bed00ce0298fe100650f9e2d1859b177d0efe22285af0b9217da1a2c4c714d90ca62d4939485cb16dc81d849c80a712840298d811a0235f42cf8033194a0f9c6bc947f077e2ed413d82e5176a0f9c2628d7b14d20ce42d48d7f040e1a24a1a8c3685cb0b946804053894200cca3f805308590b9605088be844f16a48b94053824e111c0298d911b2e34145dc827b044e30ec86e8d950b524134536422784f60a6c16c8a6d209a0aac2d481b91b2a0826172931a80a7131c22e80531a1e2f04a1a8c4311ee36c42d4904d14ed063e14b80a10a3e081c17586f50ed218dc6814053831e131c2318209024e02842cf87930dca0a5c5048a51286e014c11390270b760ef453a82010b521642104c18f052e131c2318127014241342d48209173a089c6864209898e167c050829708c60c2490080a1177e147c8248637176d063ea1a84c7024e167c050871d0e0e1e44370846318460d144278a23286e09ec029904d0b76103c2d490a126c2310418384e1040e063c2e0832904121b7a22ec4c7024e02846d38d09177a472c45f4447a09e29c453b85b70cd2130c82781270b3e111c0508a5113e20c249cb4447844650d41a2442d995a32a46598c910b3e131c0508101085a22fc5c4442da09e28ea080d3ff060604021f3c301176a0efe8278a68844f147c2cf8227244a41242dd925a86ff0c045e1904f14f10d5e5dc904f14d90d165bc904f14450b2e2db8091049d049e09d85b7024d082611b83510f2d068e13f8b2a824f0bfc8268a508067049c019947f1ad6328c6b38d6f19fe118c26382091ae6166c0d1943505950d0e7bc81c104ee0b9638d8762859733fc6518639186a0b2c6b885cd293e0fdc2b9842128e1068e000859b0a3e0bfc2638463112602849b0919125564ae42dd8d71059630d418e91a9029a080410381b903462eca165c2ff044b0a5c60f42098c721724a2f936102fe05d4134831f000218e444985c90b4a4d84a2f817f02ea09a40ea820909fa029c77c921722b1082e0dc915884130004a0b91852609075613481b705a61a720d1c5b1220e092a0bad1450346230a093c03328fe359c67f8d6b098e35bc6518d7705fe049c0ba8d730b3607543178d6882eb1a1c2e6863f0a5e08240ba41279aee0bfc2638d6f1ae218b40938d730b360752093c0a11aee35bc2318d71041630d444985c90b4a048c09385f6841718b428e82972805082682a82d3059504a600085a50b9217dc091914328821634884861728bd049e0008641257644243384033844a1f940948d6b194635cc67f8d671ade35d4a3f82e501420bfc6b384c70f561d4c0c7834306ae00cc27080b3a91e264a019cd6705fe131c0c7834306ae0d340a6803301421e4c37287910eea22444469361016616ec105820919ae490c1df842d024e1b7c28088e88687028426387910d06224c53382b709c2135c05084c70f261cf428888a885cb028417f84c71aea1e443418d710b7a0b8617085e6825308943f28d6b1aee328c0948d6685c309fc59041298142131c10b832e824f049c09490d2856f000431f92a9256219d42dd8271260238c2112c22528fe35ac6518d751ace35bc26382b685bb00747b64225844a4dcc8d2905525d108960508d6b1aee328c6ba8d671ade35c431684c704490b4e30c8343083a452a15bcb2124e633fc10b859f014209fc829830905b230d212dd055059508962cf9253042f0bfc67f4053a86e22c402941d58142494a09dc30105fe2e7208fc63f0ba619ca08ec0012896119c09c82171eb25202084c4d10449028608f80a1027618e408481d5023a42848c884f11056463c77d84b3262a0bca08ec6530212047408f80a103aa20ac53a411d8ca6042408f831518820c640ea811d1afe028427884cb2692043c6c4899b24ce44dc0828da506ee4d2c73a41d5823a04ec05081d5232213c424e410982764f0412d813b0c72028408f829d03aa410417b82f5214204241794261899e0f34a249229097d096e09d81d5232104ee329813b023a028412d82611b5618fc2e681c50935098612d8653027636cc08e8d7f014209846d2926709a229d2130c65304c24d2c89a8a7484b70474050825b09e2126a12dc2b70c7e096a15bc13b0ca636cc08e8d7f0142047c6d590bd0f461d4c15b84e109e2367c8558a7503024b9a15bc11d03aa126c050811f099619d433b86190c3612ec51f82f48533360c2238da88277047409d849a84b7075433a4225a3820a7409c8f53218a46eca0841e3899613c430e86170976161c0e2413b8142132c278811f23ae19a40ea918f0b0a19da08ec0a10532078c08e86530142047c12d886514e904763298da50ca6266c0508467099a12141a4811f0c061964304829d238206e42a3875f0f42191c6d98495286a04ec73b82251b12310408981990239078e05084cd2336047c05084672496133424282b7066e451c27884a30c72078a15bc00106f63d6409e944c8533)) (q (ReplayFast.packedGroup 6 0x1abe00086ae811b000404646f7800247ba372c00124391b8600088ec8ad700042b546df8002510a365c0011df11b2600091aa8d8f000497b46c580024bba35bc00127851a8e00092748d4300048ce469d8002498234cc001202d1a2e0008fba89630004258467d800238e2336c0011a6510de00084368cbb00046db465980022372325c001107d0d6e000835a8c0f000445c45858002441a2bec00122fd0646000819089df000483344918002414205dc001017510ee000843a804700040114357800240b20dec0012069016e3b3844c8067016c0198fe1037a299c1a2c4d703b2475c08a41bd94e2016c89a8d6e80b7016c0de8a690066458c6b341bd80b606f4534422d853a18e418a91d8837b016c6be84d70066103c6b34131a116470411f93b505b5016e02d8a5100b604c4019916319fd04c602d8a510066342426b840f19fd016e02d8a7700b606f40cc822d068a167c24884a1006651fc0509483026212fc5f58a088263243c2cf8223215e27c41ab827f026213bc92741318e5e1ccc341870f026113be8e092cb23820a747d181db04763d6c97082fa86a30a7418c91af23210d1602d8a7085a304147ad41bd80b629dc250805b14e218e4a3f822d09aa417481d85a90a1206f41a28a0914ea07142dd874513e106f62cf80a10f161d543d587310afa0d341a8890f0b3e028438e87070f561cc44068809141229d453592c51f6250dc0a691e10812060c0c385c1037a03e4869422d94ce016e02d849c826320e4195405b80661284116805b09ae04262078d7480b7016c25040b3862a4ed42c290a080b7016c01984d7045a103c19c85970c7251fc14e8ec10e5a02cc2dc8109064604c4277831505b24edc07682d0821313c408444ef800200cc3968ec109ae103c19c859728fe02843d5878b0e621d5409884e109e213d40c8857d0cda35a461a84ef132515f683f8bb724fa2c92098c00101424d842dd85d5248a38c2059c0331d82135c2078fbf026202cc1914131800200cc14e81310e5a3b0426b857d28fe028401983390b2e135c2079191060e35a4230922d272e1e1a02dc03309ae08b42078d75006618e414e864b00660c0c26b822d081e2ecc019829d0262044c26b822d081e30d40008033053a04c43968ec109ae016c2bec4f5032250ac05d405b80660a7480a84d7081e0ce42cb93610b7635a44c98377020a3df49a5878700b609fc7bd422d9b4e15f46c380330c720a74116864b187d08b60198999053a04c439683390b2e51fc3039191060e19642638d911ade3d4c857822c8cb302840d190528afb0c0c2be8bbc8c970c5416c9457276d181e00088a309ae138427884f51b220644277457d867216dc6b74509a0ba12fa279c2db211513ae2cf8d74897f4ff4528446f8b46167c5e0446d89e246da207d05d229a0452191c4c71ad506de14e863f256251c49b940ef8c5e50e2059c4f101dd00ce01981b714d100ce01980b309961272059c033016612840db8323093a000431c84f909e2494433a92ab081e0f3c2d7844526ca404c2ff440f82ee04fc2379094879f13c425e88ad097d0c8e000840f064606dc05980330b4a450c27483cf271611b498a850888db1244292947f01424c542be440f94e206de059803309420c8ca3f81b71afa134498a8bb50b46181c0508d01081e44d494486650dc6475c6bf8b23038209dc78d41b78166128401984d1064651fc207846d036e44d420784f309a24c541f3813b1766132405087930dca50d427541b7800251fc01983230166128420784d108da13cc2649315027602842d29143036e4e2c284857d97661e2c3aa8d711ef21e1c98b44f389a24c546838bbb0afa367c594800111420d0c6ce8d6d0b5e4e2a236d315014234246cd8bbd0992475c6d2859d165643dc4cc440f8002134431c84f909e24944274867509624dfc280817709e638c420784bf08da4d1a1e7c0010b5e17248a183cd28c20f3c0db94850422441c85192f8836f16bc2e483cd28c24c240db86170c2309a4a2f4607860219a42d88bb48bd30a5c37d457d89a2475a292c2ff14a10f3e00080b9014e02dc1e745098b462eca280c0010c8219d418e84b089d733fc6b98207204e30d2274c5c909e207140f186d70c32190446191e7097912462648a6e816702cc24e41038a3a18cc30340b3894249cc25080330166040c2488a768207128401980b302060c8a093c2070ded040e31c84f10cea0c1ca4385bb024e12445288103215e2822248c00109e24dfc31c867524a2133c82682d90f7202dc0bb8e3107c212fa247d01b097d02ce6ba84a1006602cc94484f126fe494431c8a6705c250d43dc42e1800202dc8cc8e308167359c67f83231ade00cc17084f109c251fc050859f042e1c743a780b31ad90b8667f8323094235bc9b085bb28fe085c050859f0e3a1e0417044478a3e1c52191c033091e32b465983230066328c24e8001192204042cf863910be13c4a43937f232216ec1838a3b209e2e2413d8491063a111a248c0011922217c3dc80b7064a38c438584270bd10c8e0198323091f328c23ec5af2151117614d9470864732446568cb30b3e32d4652803328fe02846518323182a117465584c908fa4ffc991447d99561324648859f014225bca34864d26461e6c3d18303238e1d4c5c4847b86924c44285445d8002) (q (ReplayFast.packedGroup 6 0x1e84341879b0dba29dc2cf847309a629ac317830d05060fac16d845d141241cc13d81b9241a410c11c852106a511762698a770b3e19a42d58a75085f4da45af43eb87d6282482e8a66861b134c2848a66855f18fc357862280c702345288033061a0abc0468063092a520c53384d914ee4174504827b051a3e72203c59f0c4e22d4a14833a880b023453843eb84f64bd47c78324855f0abc16c830d89460abc0468a510066134c04681b714e228ec186846f20ba13aa186c4ff0c8229e453b880d1012243c535864d0c5e1e843cc87a50d061cd4387828307d60c1c186830b0cea19cc27084f10b7629b42f28465091a101482b43eb8c9a1e94387832504fe27c2157c08d00660abc24a8a51036e28ec166ca2314de243c3e68a6a855f0abc019808d14a206dc26c905d141228ec511829706120b3413d87a90d12081c53a42cd9b6a362c99d899c855f023453342a5a10e1302129c17f279a0c7a0f7c485005211ac23481cd038e008a0dbd3ff0a4a324206fc51923321ee2031c08d0332037c0468511227e018c82c81b70cea51ac30d864103de4f5415741ef83da34944f841b7811a44fc06f817121720c7a06fc033011a0dc40cc913f0a2205ac03181b7011a12fc2dd8181060e18ac8e582a51a22340c5ce862f23fe09e45864063806652740468063033102668c586f680c70234019837101be02642888517227e0b0482c840702d6018c31f946b016205c48238195063e035c14d845d04a6159c23390371ed60ad412982cd0ace120453d90091e7e400c085900482d719dc0b883ea80c700cc046837101be1444203913f20b2134c0b586750c321904242910f00c607bc129416b8b7600cc046837101be0604183816a880f023489f81b7011a0604183817107d616ec0b5c4bf02d618ac1528cfe86e312540cc40df811a00cc06f84d30331037e04680df03310b2631f85d30cf1094e6928b2081bf094c28880df0cea51ac33b8641243240247ff90030cd644647bb42c1814e02dc0ca4253811a0664288803309a6037c0dbc8950ce905ae2758d6e81bf037c046819881bf05c40468195014a0c7c06e80d701be034405e80a7013e14440db86410ce200cc27f82b504463fbc7879009200e3b7c79f921300d610bc2039005210e161c2c5804f1fd23ddc129816b01ce046435941b7863e19043388033011a0b0416482c728e219a42d590870bba406c32194470e85047683286ef020313dc33a40af815e0552059c5d509e9023608081b722c633fc08081b722c635d4080808d006645940db916306e216e405984db24b20a741a891c1023a4fb408992cb051a049434e827b1ee23b7479e811913251a765db894717722eec4558b7886e300cc080808d0c720a741b891c0836f0234084c495006502360808033011a369c26d8108811b00cc080869d239602346848d11053a0ac40dc91b11a16128c26d8669081e06dc2dc408d82021a74251803309b61f7c20788a31b522ef46c3830304f618bc81c90fb0f4a06043878325060e0a748c782b1018e06a404647dfa39600cc6b784db0cd216e414e81b7056206e46bb91b11ae11b7ea4d91408d3b0404019925909b60a747df82b11366071c32083150d3a0c4c000421786364e82080c1010c7200cc26d9435092a09c45f687110fbe085c67f81250fb61bc436f47dfa4b2413c9988fa721ea1972378cc351326062437846df824a4964653896f182a22ac6518ca926623e9c09b86df20da19723edccab132e30f46c287d386120b9c91a948c842f04ec8278217194509c631c919104e21ee23e6c30903124af4a46468f884e1a3a113c3cd044d1f0e103943c8f831ee493286748f7f034c14847ab89563ff209dc13b19220c0c5c44797a3d23ff2080c101094515e602782d685c7187431085788323136c334924d05c6064494181508cd7226c2448ca7061230e2085c16b01ce042a315cd0f18ce36d227ac6fb032202ec06a917086ff0c4c756427182ee4faa080c03309b619a4080827109e213dc17186190c3a188494182b1055a0b6c02782d7218a0dc488642e389b61214288917102a20fd401e91050ddd09c633a861b0c8226ca080c03309b619a41838197020232cc6878db5133a362c17f90390f321e94374870f291a0c9c62181810c820a6c8b885191b7200ec1f8837123a5065e92c84db09ea13c427b81970636064432c8db902a24bb4832419789b619a418f80a5032e09c4170c621136509c626d84850a220b8c8b8419789b60b6c6dc82ad223e47c40aa4101860e00cc26d86690b2e49640cb82710c820c7418d829b0ce236e42dd81b905c20dc42dc843725461bec0c092b102020a9468891b11a150a9663382a51785040609d810119210dc692c84db209e07340e38fd700010b862d585a90baa1bec0c8909b22e109c60199259032e0b6c15686210c360b84138867085c3136c24283490cd249647d383f506e245c40aa92650cba060409287b9037218ac9068cb51a220dfc3788c4484e319ac13882e10f71068e05b85dc832f34246c38cad0066136c33485971b5218bc6d390390f4a1c3c0d18307061230fc95d8b2b0b76065a0d1c2ff03460c923b2c14125da4702019c0330939000600091788e8f00047c2474580023d2a3a1c00110211c7e00091ce8e3700047e0437380020dca37dc0011c61) (ReplayFast.packedGroup 6 0x217e310861b256e0fda0bec61d0c3e185c07b817d02f619d242ec58504763c221f5c3eb06060bfc5ca48558cae194c58347df8b5a110451c83651dee1ebc86f852b28d9101e3ef840690a7352c2648d2a90a32084929484f98b238445ee932d1a55208631688209097187c14f82a106b70d6c9834197832e3772212c42514b910062d7844109b20d8c84b8401067a4ec2421c9ef060627a241fca170606297a41cc2a71e6120de1808c98906b0f44156835986d60d6433e48319062312a419cc7709923172418c4c9188d20be33e82ac905b43042b9482b90560c0c17f8b749057304c1808b76905320a45c0859b170520a62ce85a318fd0bd614e82f520e5209e13185fc85eb463417a4825853e0ac20d3c1a70379208e1ca84fc8fe71fcca068b46904318bc3188c628e43132c390445d88ba092a390c6170e4120460e5835681e713c4079480d9cb632046028cf30fb63562079c0f30ce9202e26c93f89013035404a47fd9752355c1038c9a8ff7047409984f10f711fe63fc82ff06062e623fccbaf0602327a3fac59d24051fce26489f88fe3132c26047e98602081c916860f23511f8e18089e88fbf0bfc1818b928fb7081c84f47d38d5e15c23c4c6b323a6055a1f6c3ed070111be2a6846e8e43187427888db03891bd65a19381098e2fc2378c423225e19c2360c35f26691ad647090210baa0f4a116c641062a4ed4913822c8d6700ec0ab469d8a4e4b1c19a93ba8d131904141867304de0b5a335c31b0ba24aea321c5a1179d18ae32a9200880b10146ef458f9b8613246f1458b8b6a3482246c64b091a0eea292cb6509922d32284d02b15bd140605280b908b113de1608518858b0b148ae43ed87da156227ac12f061913ae913858e89d3086c12f91f6897f108c2fb44a988460eea246c33d07f111be240862288bb02541264449a5964ca42ac4439889210e405d401d8c824ed4245801c8203190418e8100884b0c0c50a440797520c0464d4405899236fa1f5cbab060232721f3c5850bfd0f0e010800f03a5063e32b818e877f0d5c311438789922ce21b8c31d06360c321a9c65f0a8e2a0a1a2c4670c450c3621e844f01750bf61818b9085ef12ac77d42e98bee029c1c342e7898e132466d40ed8b5e03b406983c2859b199c2fc42a3872a15ca138c33d077500761518315268a0b5c27b84ab021e0bf400e902484a7131c554422d85460bdc25582d6826f04dc390421f8bb6176405d4197899236f20c7c65319e104ee9f18ab0821307cc75840ed8b5e5292031d223043d017e9a28315045a03b477d40338066018c084805f092a004c9c98a668213017ca1a82e7031e017c31c80630066094c23384f9059a4e24089830d071e04246858b0d1846226c5ce81dd03823d72084c03300c6017c31c8253031e0b9c08482cd271209c409d82e90b5e41340cb430d8c721734a4f878885d3018c02f8639021200cc12982cd031e0b9c9c482710276065c13884cd27b2049437887da84e3044c6488cab182a2be45c4896f194e070413b8189020a3d34a3d8f6084a700cc02f810905ce063c031813b05d2065c26d827104a62fb40bc843485d3189c0508c911956305457c8b891952168c0e08277098a199482986d3060e408c3438cae83ab17242d281d528bd030e0618f7885cf063c01980630276017c6848cad177a2cac1739435187d0b9e13b8309064a1a243848201040e1bb46d292812166368a084c10900bd049e184812685c34aac1298686831f00cc0c78062859b13ec8c881770d8106de9558e971bf1065e1668a50832313f43dc418fa9324c5426c8a6680bf063c02f899e80275264009418f831e128a009c4db0025063e0c780630066017c26991d7133626543179315128e3dcc495418f80be266209dc13b293206da02fc05f094503be254918280bf03bc2618063262a017c53c8a7114d6282481c879b0de61dc40c78a2323ae29d480f89f0831f018c26193150c82063c18a93b5276e4d1417992ba831f19045048a710cc6018c51d835314ea081c3a691830b764aec0e2830714da12a4174405f80c6130c98a80330cc6475c7f08d6f022a0644170818f090a50940928197178632d402f8d8c832f198c819879b0de6328c14b82e705d62e741038d0c832349640c8418f9fc230d2077c4a3032e0ad401984d300c6028498a80ef14f229c425f8a092366456a077c0630066134c98a82b523ae0b840778fe1254a0f9ca128125068a0ad409d8371061a063c0774371814246f46c6418f86e2017e3e98627052e13fc686851f031e081c8b5846505d616ec68286f500be1bb433b830729190dc605090e717850d4e2e485a509d20efca2f867103ab07540ba40ef80c607649d180ee832f018c01984d3262a02840cb8a7914e229ac25f8a090c5e456a0cbc0630066134c98a925923ae3f840a980ef068a04ec1a981918c821404a0b84f7032e19cc27885d103210d4e05091bd18890c360508cb521ce329a077c0a11a1236a46c380ef17790a0e21286728243174c84c408d90e647d2031c08d14a200cc1418495011a0dc431c840500c629dc535890f14de520c18684c314ce131482e8a6d1412119c7d88707053a1dc433481210c4629d435a851b18de12ac1688a22861b02842038a6709b21422141c08d080a018c01984a3121e29e432687a50e1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37a4279903d10191ed603286310c8e1e64374879b0eb6191416d87b50fe921962e085bf0d7d1ed622584d70c8a0b6c159883525961c943da48078c62191c3cd875b263606e432282b785b60aca032c44b086618c432387a10d061dac3cd86530c4a278c6ac8b1910fa16643588d5500ca34ac403871d098e350c27882b6900f21f426b86310c8e1e843418807133a101c15b911f0a2245c2032c98b1632191416d8d37092604140198f7700b2019476f48078c8a36e2225c64505b6112c0cc89e311da3ea23dec24f264e0942225c6310c8e1e64374879b0eb6191416d844b0f7a49a43fad25905660f4453181b9039a422c156931b12f23b2c34f8937250227623dec64524d21e5e16d84db056620d496587970f6b3b7c7bb81191e7d1a4617f8afa8897191421986310c8e1e84341879b0eb60b6c22586911316263ca51931b190a3dcc0dc8349128a1b7c4c246918c8a0b6c318844b14e200cc02c8edf0ac74b2c159444b8c8e1e6c3ad8b19263611260dc82b2886722343de84330892112c3298ab70c62191c3228f5f0d221e843b58a090d82158a348c653156e27a2225c43314e91126219864505b622343de85ad14a227bc4868059089110ce32282db111a1ef47af85ad0bbe0e7c40387f509fe112c3da900721fa434489e90c911ba427414594311f5202f40698edf1e1e046c02e86910e4e10ca3fac64505b606647d488650ca62b5c0c48913120e13243fa4ad78ca6284c55bc3030b3a4954554c4c324cd2196a04864505b621948768f13250e099a403c88d0c8a0b6c3de880710960ab253cc3610cf9158e50b8a0f0a46158a224c4491dbd158e0ee83890ac529de7c8827303e2092c0d78f9694eb191425147bd911a16b43228a7524ce0ce43de4a75911a16b419c8a718c8a0b6c41a849e94df0bfc1818acc94db249c3ed8922932b1374933488d8c8a0b6c4f1888d132a422c52e8a470fb628524cec64509e5265644689e3132a4c5426a8a82932b278c4468a5d0c8a0b6c47681932116291a4bad0c3035e463a446c64513c60b6c4ce8a69111a422c7f08cbd0fb62f32446c6310c8e1e94387879b0de602744468975132a2e4c5828ec519c929a60ec949924d11a668a08699189126764f1899c94c70acc9fb83d0947f136498a4a3b8b62029414494210495278e32286310c8e1e6c3ad931b138f06e46dc46df8dbe1f5a44eca25215e22724cfc5831849181e31886470f4a1c3c04e88d7138e278c4cf8607061216844a98e2d17fd278e4f18cf91ca6289e0c48192938f26ec5f08e1717e6382a303c8d70c62267c32b83091202181c192499f972e25f45f98ce888f711ec678499da26a346a4cdc2ff06062e2a4cccb9f0602324a4cbd1c128420ac24cac7db061238b45fd497592a24cb44bc49738b6a38ea46ec8dd1eed1c9608991e91f4105be08991e9014605bc392496f85fe287a2e1c3031405157e29185c3071a157a32dc65b14fd237e46f8a20929b246454f8a5d292e291a4a5ca6303122ada175c62105d50cfe928833e901716bc40547cd85fe1f32207c4dd081d1fb631687ec86e700641b9466d8cda2042079c61b01e5204692c8810906b496441a494789a246fa360d39b0d8d0f2626783c88a77007c29d44b58a561b02036c06d09691b6631286d885db0bb4918492b8992469a257c635095d032604390be808b0324022414b8b46052a480c4c924a50a9e15394528c2b189c30a4373801a0dca38fd23b0e3d1a2e34582b291f7322c2cf859918fd23d618393ae8b070b2c2c18bc891df52542cd88ed94ba24640c48ab091bf28b40c4890891bb4dc4088481b9036290246dc90d05fe242a23dc2ff0cc6198467488bf12fa471c0c4847b197d19b692c866c91af0c0c17f8b9691ab294c1818a0a91a729841818a1891930bfc68d48c59a3e0bfc65f48bf999a0bfc69648b5916a294a45cc2ff149522d617f8a3c81e7188407984bc877f18fc1df48b3a88e3f5a456cc4d1b9604144d448a9a6f60f42453cc790992317a1dfc6af077d22960dc938f0a91228e2628aa8913b289c2638a2a913718847d382ea90c7119438a48618f4a1c3c3d0868304f6497497a484f98b21324639484197f613245ee4613a6ee2272175d3310cf903be31f889b0c4a18c4323879b0f421e6434186e90e6a03bc26384470c260bac5d28be7292e2532309ce1f1396525c6a2444799a625d443184610c250bae379932d1082111c6a140ef8c62191c3cc87350dd21e84341879b0ee21bcc4518861109e03bc69689bb292e37ea077c297265a081c17580ef1a4d21866628cc712e621842328613820a184c15b48a397422e345eb94971295228666384c51991227e62a84c918d522769d48e0a8c0f09ec5ff42f38c7e463c77d946b05e619ca18bc319062e181a44dc4f1181a2266a598674831f19343cd875b0f3a18941979465031d22565658ad528462b5a3f1c7e313d922463338f170c45222e4458a46911b0274203488b85fe2972443c1330f71220e31f8746870f0e1c599486f8c7e21ba408c015254a0744408487f803e044219fc4f125624aa42ed86fa837b008419f81bc90f728d45628a1b14c64cb4526487983a20db243ad0cd0c4521be2ed85708cb7131454046498cb6198c3244417882e1064338486b9532132455b486586d2506242ec29d10b9) (ReplayFast.packedGroup 6 0x9fca0f90fb064a47fc2138409061e450435283490e064c5c2e241bf8b6e40ec5b1418d8c622d2c70b827f21f6062481d8e0a819b18c432387a50e1e2cf46f8827f21f60c940c483070612378465f84d70cd241cc11f918e80cb29a400186310c8e1e6c3ad864505b6496406687e500c9061e5348003027218c4323879b0eb6191416d866105fe01940c384dd012206fc5b48e5b031a33c20dfc64505b6000c0df80910b6e0bfc33186610f461d4c3cd91c725420d24019819f211611ea0dfc09109ba19845a588bf1c2e06368398fbf233e507c0e384270d31061e001864505b6422c4624065862201945b44139800604e45d68dd1051a191416d8003163620346b041838b5a0ce20afc44714c504e600188850c8a0b6c09c815f03064b44345835f1a3d060e6b086310c8e1e6c3ad8d570b3e01946968d1f0b6e02440b083391a9d0586480860b1255057e001864505b6057c0268d5682bf198c33080030272358431886470f421a0c3cd875b0c8a0b6c0328d2d238e4a8468f83491a1a16dc04886df033e06e46a785430c1e24aa09cc0031ba1033644d89b280cb22a4159400380ca000c484806500062564492864d0f4a1c3c09c89411fe243bc0af859d0ca60c0c19787a10d061f643ea816112d2507c97a80cd0a0621920b0c065000624944ac81390c8a0b6c0c6413980ca000c4ac89250c8a0b6c0b08969121219343d0868304fe16642f385bb0fce2594a0f813912c616d419c827512c210ac4ad416180ca000c4848065000604e44b1899512b904e6326879b0ee21d6c2cd851f1e0a32140dc83490b062572001c06502720a040b085c303064efc12c80028307058432687a50e1e1e843b5879b0dba019409c82810b86191416d842f13d610cc2ce827721de3fc40c381830ffe200c400908b143e081c78d830b0d8e08dc0df8a31145220842af90da8867019409c8281140510be4f58a031bae28ba0b0c161050304e4032864505b60a04217818d051a1c942194449a0e6463c0dc8be8886751dc5c2418d831a1674414899516f50636329818d0ca6298c21983031bae0cbc4278fe1189910ce89a8b7a885f194c56583030b3a0cbc00184c324ce2b2c2ce8aed0a3e112478242818272019432282db15ca2ddc1408c31051a2032140cae516ee16743298dd7185a06362d684e510562aa419740038c9a1e9438787a10d062bcc565827b25ea000c19285bb11ea2bba09cc6451ebe063409c80650c8a0b6c14088fb13d610bc12c42818c8a0b6c0328139031a10bc3298281113a0cbc2cd8a2e885f19844b7842f145d0a062d8818d0c9a1e94387813900ca191416d91dd0332237c845896f065a0a042cd8a3f18990a064f58a2f1bce29da12cc64d0f4a1c3c3d08683146a09fc3f385e7064a0964518418d827205860328a208273191416d818d0272019414088fb02c210cc19c85b7189910ce322851f138e3c12188c2b3106a0734019806728b5058632282db0f2e0582140c64505b616c419c949902c2166c89a8c4c82c3194c0b0884f065e0bfc8458c1c82c319343cd87710eb6194c28f8f05190a06e41a490730b0620c419782ff182d04e6032864505b6213409c8c2d25a21a2c1af8c248273147c2cd864d1e0a1e6c0dc875b0ee232141a4899e80cb0194219864505b604e40b087db051a52c47f74275a5324c64a3b83ab1059058609c806508661f6c32282db051a27bc4068a068273019421986310c8e1e6c379864505b61f6c845887a80cb0194219864505b604e42ae816104ea0a34a3b86310c8e1e9438787a10d061f3c53687cb124602741818fb104f64bd481484ff064a03342e085bf06221afa13ac64505b606362da8339088e127a0b0c55d027210cc32282db12520584146880d1289058603285b5067204e43f087dd125215742cc80650c62191c3d187530f421a0c32282db13121ed42f685e504ea0a042df8161088e261a0b0c4c922ee42040b0818c8f6b109c21589852642260a2aec13900ca10cc32282db131e24f42ae828d12aa1c9613b8fee8abb263c31886470f4a1c3c3cd86f30b6a073c839935312fd04e6219864505b61f5c09c855d051a51dc3da87d702721574219828d09ae191416d87251fde3ddc13d810515a9112e13d8fee827318c4323879b0de610cc22587d70fb61ed426b8139051a191416d87f4903f09dc5f747f58e4a3fbc7bb8277020a2fba09cc6530c8a2d3456f8509265a480c58484c7119e0a7409c8b5c8fb701943228f5e8faf112c03284330c62191c3d0876b0c8a0b6c2ae828d0fae1f6c35887f4901b09e47f747f58c8a1fd4250887925ca05bc7f78f7704f2201e0828ba28feb34e44408bab020a1a2c13c887f1edd1f6e032864505b6207c345801f0c8a0b6c088928d16251f5e32282db11121a2c00f864505b634f4088928c8abb1ed42ae80648f6b112c93442cb84f22e8a028d1e50fae0144165444b80ca191416d844787a249641b0868a80cb191416d806513c618c432387990dd2422c4a640658f6a201c032844b0c62191c3d2870f0f321cd43d086830ed61fd42cc880d133a21f49ed87db04fe507c358832d064a109c0c08309181a332c67784c7088d1f6e5a48b05098e1f6c5ac90af15b521f68278406827304e483d480d900e01944ce8cbd052e0c2445692328feb201c22584330c8a)) (q (ReplayFast.packedGroup 6 0xc8d0889c92b31324672495199d61324667494d8a3a1c524a0cc9909923252495c62d0c6231f4480c6030c5a18c43bf8c86900723d46ac91b11ab906164e789c1030a27223ffc7ff100523ee32a8d1691eb23d42d085a31ab123d65d7859f175123ae100812528e5239e0c48ab8907f4d3c6f9482b9e863a923a6c7710e99109632392530f3640bc212882b107d237e2d08a1491bb0c0ca1b419fa1b20edc0cf48b989a607ba43fcef302323a52400c27b287912ee43f89e687c315dc28783e109751f6e4008c110b3e301a0edc7db03b63a92446c8b91119235e90c84150bed1146885905b08a217fa469c5a30b3e3002467c4f707351ffe3ff859f12a123161ba8a78918333d41038c06917f167c2d18a1a9177457c83889b4812f02bc04b80a30ddd22e61808303194122be4c882ff130122a670d84c71c8922365cd82ff1761140e70c850319a10d1e3108346910322044468e5e87bb1e448e6922d0ebe4a7a1e5c53507ba0f2a44ec99b13310e967709011074a403a446c59f1be92226444888d1c2913962728a9a8b97185c2e5483b917620ea135c5a922a609ac2c6488d869e37aa444c34f1b891eee3dd84c0910b189c31489b89107132448948818b3e37aa43fcc8f020a38ca42bc29d0cfa0f7442b487d8c4e4cfa066c0cd1219172e2d285cb0b1921ee98d92111cc121e68f18dec90cb195432b8ce290af187c1e5867c909b195432b8cdc906f195432b8ce0905b398c0a68e5e87970f2c8a9482b8eb64842414c6270c52384a406c80d0b42167c5e6480d9bd2168c5e948038ffe2552400c5a10b46397a3ffc5a10b4627723fac2b3039a20ba3f3c7d7200d1f8624892db0cce491a3eed1010ce91f6e96c94ae8337501c74e819b2585059e7748ee31dd63acc0b38ee68fb3077448d437d803e0df23ebcb3908562cfa3eacfab265e3b8a08ad259022a0f423e7c5ad088e0ce424e47cb88424aa23dac4db09ba0dda3d1c79f01ed1e5e28785ee83b7076c7584773a7260dea2e0c93f0b822bd2392c5170745115e22b83a28dbf1b7c4d3471f89064902381cb3509c62cda2e2c5c500651b7e21589ae845f3d747b2822f1de91afe22983a285ef1e7c17b426b84d60862354c5d311c11a969dc9219066a4e322fac5f50aed1a667ba837c8c3341fc4e0460f8b7a179a1afc5b306be4b3a303c577086e16e22f5c3a3006517964b889a9041225221aec7732635069e30e8619034d04561ae81148b8b3b7c80383a520050d1e30f83468b8744b490c93608b8304145aa45bf8d72157e74f86748abb09e42a0c1c10411140e1038be489cb131c55744d987f216e2257c5230b7a12ba20fc2650bb90f562cb913927490f3e31487910ebe0d3c2a0860f245907260e48c6c86df37542628dde83930ffc1b784d90b66491c99c803b0002072404980a701aa0f6c84241c58202190426584e509e20714247841f07aa0f3c00f813e89df27dc26389f489cb0c54a5c447b8c820712129c253152511265be84c916fd10ce9e98c4a885f25bc5104311952e132455a430f9b8213246f0430b80ee0bf6039923c85eb01dc039824e827304e417f82fc85030c249a8856084eb197c324425f8c360a843fd42598d5207fa11bc527110506fe30d928505da19ca0c6d24b115d061e1b7800683071c7c91d81cf259a470c92383750cf9058614a82b081db03b42774139906e2e9a08ac2eb055903be1b78810819b0c0c48340658b3626a2001c00300ca2bc461789670c9a1e9438780cd170643bc0c485eb18ed033600180651466000c032904f189d0196001864505b618c432387a50e1e01944c6893b019a254c13b8ff1060e0c244be907312ea0bd48c78efb04be47a47f640cd800601944c6864505b6247431886470f4a1c3c845897d05fe0c2484f8325040209cc94989ac80cb18c432387a50e1e000c03280ef11a6033408a83091496000c31886470f4a1c3c03280ef11a6033408a83070c8a0b6c83989751df647a49d64115864a27f413b8a1881df019431886470f4a1c3c3cc86e9000603344ce89fd022a03bc9348139292e2a8209ccfe1197d045645c8a4b06120c9413f8ac481df000c03280cd133a16c48ee94950326292a066c06500062982032c6310c8e1e94387800302720194066899d11ae03bc08a8183030e0c240ef8cbe822b18c432387a50e1e04548778ff103120c246744115972e289c5ff40ef91ae18c432387a50e1e2c1c0b08309030638b45b140cd80ca04e431886470f4a1c3c3cd80030c8a0b6c0af80cd022a2f1c303908b02c2061c1848cf9283e109c6788b970eb607047bc885701de33da0c3cff111820c920b0cadd16de2c1c13d92fe822b191416d80030c62191c3cd87a50e1e04e40329135019a1b740a9811516d2300c13b8ff1060e0c242248cf0822b045459e8bd1197e0c247f840cd91ae0c0c08a8c0280cb04e431886470f4a1c3c3cd86f30006191416d80650b6a48ec0e792d10d1641cc9a9835f197d019600181390c62191416d8a69030e019406685b7031a05840df823704fe167c87d818904b108de0018a690c8a0b6c09c818700ca03342db818d207602442db8e5312564b7c2318e40837f2da42cf8b6e82c302442db863102c206fc11b8259a076392211bc631012216dc0b0903b0c62191c3d2870f0f361d6c4758e5311ce) (ReplayFast.packedGroup 6 0x17047a8467780062b1a096c12d151510b64068a050859190e50e8b41113a271c691425784ae191c3cc86e90cee190c92989dd131519de5d78b9918124a045c24257940a095c47085bb0cee494c4cf88368cef190c54442578c8e1e6c39f86dd077a08046e48257280219dc2708dd9273e37324f1c003151521e62628b368f0737d46f78bd504f216f42f387810f061dc43ae94670d623082117c10503ba08ba212c6d9037220349aa84251a46330c32b87910ebe2d044f188791cbd10969aa880d10423a44212499d8fbe126a4ccc99d19fa323c70d82970c5226624cec9e51762357c650899d1ac527969d593e5135309fc4d449e384fe22749aa89a893bb09fc74346438c8616845bd8b8b0fda2e7a3f3c4530fce299a4b7c96f167d269e4d38b7286b71b241ad47c38f8628724ecd43d1459237e001885516e22c7c57093e50b3a237a4e4c0031866357c6b286b11ac5271e13b89a893830e24a4446d78b92048c2fb90c921a203848fc86d68f8709dc3e147df8b5a502c3ef47c3949e28dc3e18ac691bf2dc45a78af51616081c31488de820721946a48d5b163e2ec46198d5f1a7e32846b284650c4e0704081442d904209d4216925293532a6c5278a370c524de24d3cb7116da2b84585900b0db5267e13c91fe9147468c24f489d913a2f5235cc8a31561068e35c8e9f0345267613c86da933721f46f547e38fc6214432a8657160125be2d08ad08003072c0e8800106d2128a495d24707851e4e0018503275618a43c943cf879e00ca130c0af04c250923c9ca6512c613943c98ac8915324ac53248018a0622a42638c7119c620046a448d39a4625bc4d8425384a64692318c8d30c611fee44c87fb02a123c62d088dc90f723c42cd9206905b37fc3c5882d0eaa21ec67a8e59180e397413d86da90032fe48998e428a0733446308d3117ca386c2818800933333f46088f211cae388c73146858d0a18520d2c87b105905ae2d7816b0349265640b889a932337fc36c896327ca33446308d310a06237a0b5d06907b64d9405c85cf02d51dbe3b78d5a92d721943c8875f1586478c55f48fb8db2219455f84e520de478c56148ad9ce61e2a308c95b0c2221823c9ca0511f61e4c45686e912d523de9bf85dc84bf135c156825f282122263148d2a8533222414c48618b922184a2f4103852e040a3b7ccf50612320a356c6d912c6054c3c987910ede1d7c3568def242237d2356ce5d1cbe396435693f09183356c72e8cf5190623dc60346ad918239720b4c6ad02d1262e32a8657192d164e1698592930f164c2c685d72429237e4958ec30f250cee446833b11be3c824c1ce9f0f71240678889730139234627888d10c42186c480439d8a2e14441dd839d084602e40b5498191ce2a9455c933d155d25d67778e9302323bc24b7cde51986314c3e68dce9133144444c45e98c6a11842f441a3822619dc05a81a292d728dc5529497149d25960cc862711da39fa4b1c6570ca633ea086d1550219256e82390c70ce5255e18f8282929b26044f3895712d6264489989e492570bfc52749018ff612f247dd201143923d683287110cf1083610c9089041923ae844908f0ce5237e332833b0e1e3ec45cd8309170d043608686748abf1e7c2af48bf828605dc0bc867484af4224134831f0042095a456c981061225aa44ec5a11be9218689d8670909b23947928eb702323d3a36fc6df132519269d2832e87a70ff479743378c42186c937833701e60f4c91080b70f71172e1978a83150e19241b741d58b4a17242e581d50bf6185c88988c28daf13f436b45cb83aa104c2e5481589fa49e2409c24100464acc2c685930bae08623fcc1891425180e5e386028c5b2a245298a0b10c21932301c813236220521f5c3eb109a494c317862d1c4d101e1f58407109a0cba1f5c7f90c0a180c31683eb10f91fe6323922b0f361d6c35dc7f9080e48441f546498c5a38d2265c64d140a1914312880d0c921e743c586550cae20dc64b8861171d056ea5c810109e211ec265831b2302123a075c0eb02b5094e2e9863f016251bc339422b954e083c50286bb1256191c929879b0f4a23d437988bf0e1e08ac12946bb940a0cbc45f86ba84570c248138325045628523bbc7eb11d6409a35dcb930b4233ca340c655148518c672585a117f510b632a86571971098601e8096825b2a0c502880d0c4a0984323812d0f364e4447d871c84c318b41b78900825b282c5448a3d025a2892129cb810b423202107c6550cae290a0eac5c903aa19c20f2c2970a3a4c7a0adc15b197a22b46268d1b052e0c24919415b913a000c2d4904d04c2291c1298657065e237c55e412d86121a02075c80d113a03ac09686571982195c6498ea30372180c323865717160ac430d8860825b1dfc9f440eb92b603ac60b86311982191c3d087a50d061c3c6498cb7098e2e2c0968cb881d7000c0758eb9184a13c40588c290f3618c43128d151a2611844a68d1c81d7000c2bd80eb03ca191c3cc86e918a226bca4b8dcc81d719343cd87a10f321e9434186e90e1e03ac623863106121a045e240eb8de6131c075877716f604b62789029085a3ec2075c63103260a5c84f83090fd61584919868102b603ac09686bb041d256e5298a89144a28f431883090d02282a236ca0d098e2842130c4f103c611b41309114913b))) (q (q (ReplayFast.packedGroup 6 0x2a3a0f2d03d0c7e14bc2d585d3016245cc8d193af083a096a0d0c61f0e8503ce0d080530c7e281407992ab0d0e17343088ed302fe51bc85986c7063e000c13181e505c2237c4c893e504124d8c16685fd0ae215cc1fb9343075e187476392ed0981082636c8003118237fc4b183ce83cb1a1c955817f063e098c31f86112166000c76986c70b9a13c455f8a01158e4dac3db84e50066079450e81c104ee4c6c104876119b23344398929a83cb45a469841c98b42167c56d41a5940a083c19741a1825a03cc02986871da61b1c955817f0c7e51bc18f80b904c6068427e938905b63a7c7e28836834303cc029863f2556134c343817f063e098c05c80a528de3b4c36385cd025a0b6c24982e300d2280460783c325da41b49c3802281e7014c31f80f3025a256c500828d05b62b247f781a104f22e6a0d0cac91fde09fc0b0cbb11ac609e47f2412d800603ce129805380a6000c51b80f300a6000c4b189e3215e04b455f81a1149d04b6079805302c204b40f2899d13c5064e81e8a8a825b014c001812d12c622a40b080f304564f9411281c90db221ec0c9871d0ece1e044e481a519123234647827f0c1d069600193e512c622a40d28a4e844b04b44b18b7116da2bd45858b55169e2dcc291829708c218a440e41e5a07a278a0c1c00316aa2d3c230818283930b6c026418380062dc45b68af5044a2c2a0b0c0f303924c5426681610306079455f41c980a60584079822b030604b41358a37032622a44b18a4f034a2a2c9cc924b07920bac16d81c8834b189c43d871d0f161bac38387670eaa272414081a48327064c67a426b96ce2bd45858b55163e1f3449f422b81e640f40b08b4118a60b6c1158fd903ba37ba115c1eb1e264d9a0c9ce5d1cbe3964641876f095d0586029800280b7147c276805a80a703cc0c985ab1146064c079828500a609ac0b08abf0db2293c3db8aa7025a21945578a0115722a945618a371592138c28e82970e2a1da493d86eb0e820b7ca49416181e6064c142805304d608ac0b042ab88c6118454e422b84562084323879b0f3a1cac32b88210c4a2a9c15582b7206221243c584770a7a1c5451a42b78cae2084312877f103610bc17f84610e2a147452f42ab954e225c3bf8a9880a70a140c980f3262a014c26f416181e609ac1428193104208ac323879b154e0aac526859f149214748d881b90d0218943bf881b08c2058437f42ab998e195444b877f199d0a168d08a8b050a46840c98821056e0aec51282970cae191c3cd82ab0c8e1e6c3128a7f150a118c5fa42ab852e195c3128a8f151a0aac54a42bba3422a0a15bd1a114790a16079826b839e3c4212bc1dd0ef9064e07985ab25c6064a0e4d447105d064e07981c90b5647740c98865025a2afca4e8cc3157228dc3138ddb052e2a94561892108ca147439d942283cb293c51b886503430a5c5578a0114ca2a9456184650d0a4a020c9c0f304ae16ac8ee8223032628b42178a2b0caa1314428859f146a4e4c5124193904215ec0c988210342191c3cd862503ca195c14b826b098a0a1452b8a5f055711945fa42858cae0bfc3f6877f15824e4c542426b94b21fb455541e58342290c41086470f321cd452094231215068641086250c8e1e6c3cc86e9148a06840f28d4d1a6a147443141e5a5022aca0d0cd41250238da0c9c1e513da27dc26286570c8e1e643d286e90e1e27bc17f8309213e064c2b083250efe06840c5828483cb18945ab8b0316a22d8485e865508ca079212bc0f3039216ac8ee949d145e19343cc87351bba374c54f9423123108ae41089fb045628bc12b8297148d095e32387990dd20aec0ee8aba845728bc523830914b907260e782db138e0aaa096c12d18d218cc644412d8c6a18dc71740f393660724096822b01e6000c3108a6504ae133c1e4931d05d61f0a12bc003157e189c6ff8a05273228744b581c1140103ce0968fe1136603cc1158793136608ac0018995025908ae09681c913660a7c30f861b07be0f2c1358079079a0f1c175820d057e1b642dd8257154e08ac43287db02062b2446e8a1c84af4684096c257025a000c469412d84ae28140e489b30c42186c1c782a10c3e0f7c146812d0f7601e416d82b7068e109419b4347851a186c9c483379f8a2d0215bc2db101a281441082b726aa3a4492942b7851a186c9c48fc5000e0d643f3412d84ae26cc1ef81c90259095e0e48257000637ac6918b41143a19dc13b81c10412330a12bc9b301e607241ef828d05b6095c0818a1d08962b2212bc257039226cc1ef80f30859095e16d81c9136618842698485056624ac01f8eac839326cc12b82b7037207440ef83370006061c4ce8642830f061c0e44337a7ba215a15bc5b30c3e154a12bc9b304ae0adc2ab8003066e0d1c24d881710950d1e2d682a10c3e186c97187c5118e0f5c24888c5068e1a9489686708c8726644d345579366187c2d382b705420a7c4c386e10aa10cde0018b410f0619da12bc9b3054203cc19b82570006231c24885570f26212c250455789a6491a12bc33713660aa40dc80f30c3e0f7c2d3898723ba19a426186430986155c3f18821051a281412b455790420a34502825712dd0cde4d989e30c3e169c19b8556938f4f744628556913b2afc563851f267d1e0e44e87828f871f0c46f498b83960d6a41bc1992812) (ReplayFast.packedGroup 6 0x4b601086411b7241b40cf84a302fa0d24241912706c60dac0e99315004206e40be829b0c82188c28d825504e604b4142c66111523c14445412d95160664326879b0f4a1d6c387854506a623b4740832d065e04b46ac4255833227cc96188ed0a8a1d7c3d0864d1515067e0be80210c820a6c71f8313033e36e211fd2bb03d3159c6e3419fa0da00fc0e9949d1d59061e66f8a0503d228020bec02105361904311852d23d605f46e38fdb257505f6010829b2386281432086230a5247ac0cf849f0946061c1b482b1000e12142a581d119be130c45f823f0cd6502c4da8bd9089e0a2c0be88c710760cba0bec52d06b605f4365423f804242e4320829b0c4614a40c391c303a247ac1ea823f20be027c05280a70fc2177419d423f851a337c0cc8a05065e2d0469189b111ce4b0a0cfc02105361904311852923d6067c0e2815b0fbe07ee0c384a0833f008414d86410c4614ac8f58db90a9a152c71f84a1033e51f49ae842317b1067e0108db905361904311854b03520c6c2a68e3f094207442958529238647ac02381fb033e417c1ec809f014e12442ee833b19be281411f880f158d08fe9d2821184ea0cba0fdc021053636e432086230a9606a42a68e3f0942074408081430a5a47ac0f182ac83d313bc32441e38f3e15dc07b88bb077506a6320834b0ce901b67858922808f008402393b7062a190403690cd0ce901b6010829b008e0c5432090b905ee0b5c11685670ce501267828184808f008414d82b103521904094802105360b248e182b10352073403b81e306ae1d1430e8211047e08ec0dc823d0446190415a849f094213fc080903d0e9219a42bb81e5073e22fc027812305a614340f4806d0b1a1c4c02385d5050a01244da80bd01c6103402a912714f63c041a381fb1152220447d41fb8c9a1e8436881ff03f6095482b434784ea52a41a38359915223ea1a3cafb167e22d432b877f1675078e03b82c900420a6c15881cd0c82188c12080e50352084429981e90b1208ec091835903c6127c266834686b3008485c864105360cea1a3c02105361904311851b05920ac411f823b0372470c11e822308e647740cc84a3090a449c1b18347280e3a74961802d0f6203fe89480fe868f52a45a08f0513f50cee33988bf0f450b26010864105360cec1168315276e12ac16b848b0a5e21d4164433ba08a0084320829b067618746dc81a9242a422405a8578867b2594502880d067a219469193991302248219ec80d0c9a06943cd89f306de2a0c505875b1ef10cee3208623244623aa178c14f05e219ca19bca1d03822afa175c28d1d8d0b8e13b88e285c352f46b28193a97a064a16fd14d013908d618182351c4a3fc2151c5d905450b363ad873f0a8a393471590f11c790aee19e82ba804313cc01042bfa7721f2a15dc4230b21097e745905284b73a1474681f51cd9040e1d183bb0065014e83691668043014c12d802105b6040c12f849e856f4314a0842ab87861c8c25442858bae175405d4269838e0734154874684b70aac029802104d20a14268931523aa0b6c12d849e8557014c01084d104d24c5419c82ab0a76044416d88d10006211c1218f771fde348c6fa827f0b810aae0298021053316ac96f428580a609a42da81cf067219b424f428189922f12134c05305b6057c134849e84d7169c96f426980a6008416d825f91a20ab2115c1cf12e50896a089425007600520c1c879167105860ed89ae822b18fc95486730ade05fc41140eb8e3a1bac940404d8cda111c40882a908dd0086026816105c203ac0298003009a44d4010883f05b6045466f8d2319862d0417f86d908861c743758c53250237ba0b0c05305b6013489a802103b20acc97684d704be00ec057402180a60b6c026811501d6000c2d6833924921a2c010801f001e0d6c2524115a932057a026c053009a045424f805301d6000c0268183044a045431f82db067240f44ad8819045605846b2422b8006200443d8cdf0db20b6c19d81811b72232c895422580a604540ef849e830703ac001818311a505866508161163d060e07580031a4603ac0298003009a04540c18b410db2110c9a08225120621a49be885a844b03ac026818300a60ce42dc81150c7e000c16d87f50a6206f4311869f07260cd414c900083470bfc661418380a60134112811585b6057c92c84db13661fd4422869e809b014c115804d093e040e16d8114809b08ac16d804d00a603ac0018e8f10f60ce481e81a31032040c0af888d1eee3fbc400818304fe12ea12dc15f106a136c3fa884508a6158c2e2422b85b603ac00181a322c23dda026c05301d6000c66f82db088e01344008503275625344468629045613740ef91d50d161c741af87670372269c4e4833b0312395c7288e550d6231ea115c2db00a6111c112c49f05b6013416d80531b72074412f40eb80a6089407591d709ae127a075c25300a60894075849e844b0b6c0af871f07a103ae16d8053067246842d385ab14c60a340758103297e3fba107c7230561064e13c8bb0825b167c68d40f385fe27b2029c05301e604b495586870b9a4c540bf831f0b620294143826908ba09341f785fa825b03cc0968193215e2a2a0c9c05301e604b40c9820f27322b249ab8abf0b3e29944d48a00841f04b4079949d1515064e096819301e508261558a8d08ca)) (q (ReplayFast.packedGroup 6 0x46842d585a725da040426b8641249a0adc08e84f108f6175c059418da5da135c9c480af023a08920c3cc0109922f8a0b5cad909922b4a0b2c2e12015056e14d82b0809f14bc194804e808f01dc023412d8b4e04b20a2c6c90e8d04b69ee8812808f01cc02341159f463e640f88f928163090404f829127cd01e63cb83a2809f14bc0588622808f3c2c76383328003008402393b5025a1874010829b02b6013c24f84a308ce11fc24081150002470c0f7807300f222dc479916d031a22d40d94001825a18740ad804f0946127c233811500024b940238329178e337c1468a0508d605141cf81991b7206e44b2825527322804564866503261b4c7c68f3d04b23e8a08ac5cd02290006096804702b602c400081e2816302c420e925e800304b4027849f08fe119c6dc8001107606340d288c6809f056c6dc81b900420a6c0b291c303ca40f40e2804f094205ac2d88ea682d71f9413a86d919be0934454889c809f00843208165207a056c14d91c3025a1874080804f256205ac6dc416582b600840808db9037204b430e804702ca0f0c9768d47030e07542508471087e512423d94b909e230342dd85cd060e123c0c083bd03f62b1c1ae8abe83f72f1c5028c6714ae29743178b5f175a35844cf8b1a83ab0f0c9588021042e040430e86410536120424992cb28e200cc9dd83a3221a002421b41879b72059497683c302b604b4010818708e2071427880b0830f36e4010810102ca1904096861d009e056c958829b02d7120424992cb28e208fa0b2c15b008e1aa40b292e503f50596023815b0d5200843608641025a4ac46dc82b5038a22fc0b58275274a337c1468a05030e28045648d2303263e3479e8fe702ca097a0c3d3a519be2814108416b88d2120423584930fc20e5c965809f08ae224a0adcdb9025a0084320829b02b6127c251846908fe1204235816b039a071c0f79315117641c40398079013e45b422c92a682d704b40ad849f08fe119c2518db9037228140b5818719be0754200896504aa29949cc882c84ab2f1c0d286b916be2ab20eaca0503a9061e096815b093e11fc3d4812d0c3a011c4618db902b6127c233847f067a05ae5028001116e0ffc41d818d065e205a0adcdb9037204b402380210c820a6c0c3815b039a40f40b581c504aa128414294170b6251f44da837f17b10a1613a8cdf0fca09341ac4255838e0734234848108d622e424991dd117641c404f92cb006651541d1416b8c3a16ac8d1859282b7008412a828502d63f840ad416b850a09546dc818725da0f0c0108641025a1874080804f03720a6c238816b0902124c3449463259600cc18d83a30c0e180c40b428584aa00840808db9030e4bb41e18641025a1874027829b038a11c4240849328c64b2c019872503b6241448d890b1232241c48683431239095609681871b720f0c9768d470f5204b430e8187004204046dc8641053609541a2847b24a212842eb843b0556418460642559b72061c096861d008e008408092ed0786190402782d308e21654240849308464b2c11fc0330e4a06a60ed8910830f0084320812d0c3a0404027829b2386077c0c385ad23ba4c1c933947d0bfe449c28a827303520c1c50281db130a48dc4d84187808e04b46dc80210536470c320861d0202013c0e581df047e07140e8828d0d120c1c12a8357030e09d49d28cdf140a08445648d230326097a12aca050c5a231a11fd3dd11c2171c81085d50e364afa0f1ca8b13e62a1c5418dd7141507560ea8deb17aa37bc6f98b411a460d0c66141d59416337c0a985cb13e6070454141b3865e231a0bec6fd047d04b60ea81b3004204b424f8101094205f414d86410c4640f421f81e30a5e45f495882b125da074c09f803b097a4c3c1fc41e3a07a0084320829b056246841e1805283ab04b424f817d00420a6c32086230a361c846dc81b920da075429781e304aa4c5428692aa84ab337c3f282750db20934454933f157d093645a832e83c7127c10b81b90202128450292ed03a6043c00480370876095495585cd0a2217f413981db0bca26b20eac0210c8236e4836812d093e0a6c3118721036612840be81d503c616c4a0b947d136a2f620f1c12d093e008414d86410c461c840be8db920da075413a81b9117e06cc250851b008e0a140f18cdf0fca0cbc47d41e3839a42e4320906d0536188c29a85ab03520aec0f18347047f41dc12641d58042190450283c30a72075411f42558c82054c66f82750db2132c55f8ac7140241bc8fa8a0a847f203426588fb066e2d02107c313041d06ce096849f094205f40108641036640f41b390f51b7106ce09680210c820a6c189817d041d04b60108641053604b40d990b9058e08fa0cfc0a327c104b60cf84a3008e0084320829b1b7241b40968007090a0c8433390b904aa511c1ad91ed0676176c2b285cd068e093483b92d707750cee32092a90ce60cec18e907109f90d6e010864120da128c0be829b0c46011c1ad90930a7222ec164801b068e093483b83bb06e20d4a1adc53505760d1c12690770776104c8a283538a024b5a1a3c6fd10120eea164c6410fba0b5a12ac021025a121426186670642001c3208db90372067c0be829b0c46146c12a852f19be054c50281a5133509560108641078628140dc829b0c46146c02986d7101a0fac55f886510f9) (q (ReplayFast.packedGroup 6 0x4a616d86390abe170c24a82131132077ca07907d0dca3c444b98129044216b41c090fd067243e4868831f044a27c4511890f14e629ac1178a08844b076c1d2890912160c24486422183be0b6c31c8495042622642af940f20fa1b944b9828d042f3b1c0ed892c84273f2c14e81df22b9084610e881508324d82106d24100a507ee269851883df03dc12e41e583ca09dc85841e595b609ec5b541e39f6a3ee42f08fa283ab24f4491827b1251007620a839b243200720e2c8f726c105b60b6947a837f1954271871d1ce106d62d0922f287d06ce28485a10b322b720d2c1a5168e131c5ab41a5898a2d120d1cd51099234ba0c9cb1109922c5a0c7cbc70a6e20320a3c147142506363138164830b3bbc1fe82331e75060e4dd84c913a5050e1a7814282eb195c329897c82870e24319907f05f21cbc270876b028619c20b2c3dd0c12182c935854682b70a045e54149899a119c27c82a4828f13245064123a7f6048a0a1c5bb24c504c669684c91a9d04b613894268247349c2628d28823f13740a892830641043e2cf8de2809f18fc027410b836a06fa02fc05f000103fe1a8800081e31cb400040c98c521fa205bc765028502ce760885c8123136c00580ae810b17244704045804e011203bc1f328110126131829080431914000401da19217ea00cc93b124624e449e9467124d0006010829b000202dc00c801d1d824edc9da813500923efc10983bf093d012618a811f0139007600e8001009202442db802109ba00643208db923ca05540e3816d033a029406480dd01ea4a4c8a6943280930084000829b0c82012407880b280930084000801d09ba0064320829b1b721eac02492ed015e069401d831d221a0b5a024c001004200640ba401d8032000400e804909a24c5403b801d0092008405b80010c8242e46dc8269039a1abc297853a80ef01dc8ea866705f9012600e80190002068c00c80010092496424f40498032127c00e8db9038e07340e781b90032008405b80010c820a6c85c84db03de0efc1ab831306f6188c7e883b70a3614bc9ec83ab024a12ac0428573058e19e40cf819d0fca076c02489b0810b00746dc81cf016e008414d8641039a071c1ab86230a5e1f9400084db03de0c4c1bd851b076e0efc7e880e5069211cc0dc8019044617642ed8567017602f4042942b070a03fc0c18b410292063a080c19f0522092a00ec01900420004320829b003a127c078c2b1009a4e2200ec02105361904000801d0167006424f401d89b60ac402692ed012d006605b802100020ce410b8019062a4ebc2e981310039006600c800109ae02dc9588021042e04049268658803303c405b92b10042085c0808001016636e4976801900ea1bbc21b833e8033135c862909103a6006405d40b38672135c320815b01660f0c976818d0b724aac2788471023a431487a40f1816e000419c84d70042190414d942d0a4e16d40ef88911b72072c09140b78042000414d80b7062a4edc9da8135244e0b2205bc001025a13740788db9021602dc0e3809123ca05540b6819d014a03741109292816f042c0108001025a44d40c284dd01e236e4320829b0786014c24f92ed0c824e24057803b221a043c05a80b7028d043e94193d8821736e40108641030a0a6c078812d207a0f0c02992ed00020ce440c859702021374926913503720ad40878689060e0c6c21b819308e21284278847b181a0e7c37d8423030241841e2839d069206cc0b28f3d1ee23fdc7fd810b1fe906ce326879b0eb61b7435d854918ce200c5d487fd28022c620c9d03d0786014c24984812596518c2f54185825a1e9c0004147863a177416b88f51ff904b601080011b7203c40a38185025a064c97681a3a932127a0c9c021000236e40788147030a068c0968021000236e40788147030a190498a8192830b190414d84d70202076493383c325da014c26b924d056e025c25b84b0828f061400081470347136c24f41478346061409680f1000206cc29d814683670004010818523aa068c6dc81c70536190437b81ef093d069637793d883470004078812d0fca36e40dc81a30986134426d8407111a1ab20d1cdb90042190409692ed030a00040c9c193012d061609680f11b72008400086410536135c19c85b9039a071c88f84d7249a05540c2811d003e03d402941858e421d1a0bac64102e904b60108641000204b40bac04d093d04b66dc81cb039e00040108641053650b426b83390a962244091c097249a0512078c021045a36e400080210c8203c489a91d70b9213443388123242e05d2078c001229a00040968299000200840968db9016603c40a3c147093d052678288c91979051e6dc81c7039a088c01081b90002190414d847324b2136c0f78357069222cc37b83b70c4603947e8851b27b204940a3814911024e7443282cd0e9e37ac43e88af03b6068c0c08d491aa63c7c69f4149824a06e4326879b0eb615140c281db033a052405280bd01ba487c59d80ffa80e3a7401680ff00f904b600080211b7202cc0788641025a064e9c4849e825b00840008db901e2203497681b90c820a6c04b8667098604b428d8407111a21944cd412d8c460b4c4c34097856e02bc01d809681e302cc320829b285a073c0e585a70a524f74096874709d6188c00f80f105ae03d4106831d27b2137435a40b38672) (ReplayFast.packedGroup 6 0x24a4478892283d70a3424e83f9084e143ca35830723e63b1c0ed823e80c74704129828d0b7219a4261850d28d647cc76380628363003416d863b0562050c150849d022240f40d44149a3821a1c2e692ab28de0fda0a1d1c111321272094c2c10a2e047ea3883a2820f18eca2e869d06e6079c13780b922f64b52080c3771faa45ec1d484d509ed038609482cb1a79035e13b823481434e84850946b0ba64a1408040498f7a092c069804880a34284a379360803b014400e407981564ada03bc623037a4eea036c317231d019e2778063841227d44fd916913f9007600b8397074600742bb40518bea0e8c1cb93b901720ba200ec28d25ae038410640178172440a006c00d1d320034054801702220024033809f032a004e0ed87c8801b0b6c0508051001a007489a80632932136c7cd92ed000e12540098096803b003415482db0142007417b864f28c6018c019849503324b2c78981db01ad018e00682a905b6193ca3192cb00a2028424e8fe106ee047c136401d801a0aa402880a105b6193c00e803f06261dcc898401da8c64b2c00e9393000e1254019814307450076a3192cb093a047c019400d85b60144006801d226a07ac00a949909b60ac494b94250cd2475c24091c10c9e12540d8811100c60984099942500da00f414992b5042d01b60ab947b1d8e01b4785806995b22b545658acf0f9a2b3200ec00d05b600740349329238202940518007063e125421a401d801a0b6c02880a100ee193c03c91c1045a4e4c8c581072782052400e422da38201e416d864f00ee003402880072726050a10cc5f30d89050e083801c81b34acc9a3401d803a1ee203cc2db0c9e01dc006826d00a2028403c83a30692120c2409315071e03642d7889b0bfe17dc87e862321a216ec14590f90226202c1de8587044a246443b891c81b301e41d1918b0222089406bc22d120901e61cc88d70cce211203bc00d092a0b6a006c00d093900760cf8454801b0284028800d05b644d40f5826d06720764327801d0736486420a921a803b0ddc03c400d84da02848e08077003a127403480db01ae1bf403380a5001a086406c82db0c9e30340a1401d803a1272108d1fb214105b63ec8908803b01dc13682db00a202843278fe106ee00743348797074644b4467401d8cce144c00e83a280ef09b40288077093a01442d89315014240f41bb851311ae0e8a08fc3a30a1e17bc2bb40778b621bf4034828904a1014605082db00ee047c028803f01321a640e981ad04e1026615481c70c9e413c04c405180ee028408f87b5111e4ca416d803305620a840d88111042201441bb849508a619a4415816d1d8e1f5c77482471f0d05b6122815702da0552108d329111e0ac40d882a10c4247043da828d1d8e19a4108849d11361f5c2298ee91f0e20ac123c119125908463da849506ee0fd41f28157015e144447e411f80ee028416d821125960aa4136864f28c60e8c08f82338672145c119824722e1047e24e845308b6458c36a811e84670ce428b917107e2426a06ed47b016a0372108c2db002a07ac12a420d817251520f5c6fd00d208cc8e082b10146035c26888fe80ef028416d821100ee00fc15481eb0c9e44c20f5c0770552084401f80a105b607ac0e38357041907ae0f582da84e3193c240912083d700fc31c848121e901de050821126520b6c03b837706e607ac13a811104e2076c4828ec705ca0a32138d1c104e2066213ac00b06f909c631c889880ef0b6c24a819905624a5c44d81b10222114c0ed86df1dd23f1c7ef80771f6909b60508032841b193c24183130419084605082db0c9e084424e826d25960aa4a318033074615dc1d185170a1e109c7898f450cea4d849bf81db060e10642ee85ab045a08fa136c211093a0b6c32780a1238209b49f990e10dfa01a403380a50146035c006831f0066303414190e50432050e7858a15141e285c506846d028509b6050821105b6095624e85c301f63d1412a425f8c4e18a45a4425580660e8c213850f0a2e144c2bb936123224dfc20c830725ae071476385ab0f521e1c3ea823e84230b6c32780a104be4b2c154800728c612540198255074603fc078845325e2084212fc2db092a193c05080072382095212cd4090fae3ed212ac0330b8609541d18069014a028c18f843484ab116c10e87b8849b2bac0828b5081bb0374148422d845a2422050c2db01f60282120c263214108fe49189291a7624f2119c6fd107a01a2117c0a50146255a094c27f103d03ee1368f2b2141028616d81290b8e047405086390abe03ec287851326c2499c20c81c481f751740e784270b8618e424e804d28ea001c083865b086a0c1c11280cd01f62574487822d9236270448a40fba81224d407d8928844b06640ed421395ca0414589412985b6047405086390abe04a424a850f0a26145c109936125fa0a3c112854f0aed08968c886bd1e223b1c86381db00d904a631c8224823b4b2c994945c81430b6c2e18129074608b424a82db0b860e8c2e3863928ba07440e581cf0552077c533833909ae50442d6854b0e8e224408e80f105060c1c0508d67176633fc6ba862906464802116c49d05b618e42af9475000e51740e881cb05521f841ab80f7024a264c61a8d6d1ad622ac6b4412985b618e40948225893a231423782b084433ca475d81191ead))))) (q (q (q (ReplayFast.packedGroup 6 0xc2438287070de61ddc0bd827f22a2060c3ad87a710824c6c0dc8050822706540c2813b209e044a0f4cc27099230aa0f2cae909922baa089c4c30cbe198c2c7838724824bf418781970a3e06c413f81e5106221cc08941e58b1e0e1c0d8827f09864bf40cb9241061e147c32f8663056a21cc2a181b9036e1c14384875d0d62014420241b782760c1c1848805035906c68b78d18835b32ec2648cb68337019c0ce419582764db482786f4830b130c98a818483170b9c4504185827644d40ad418397fa13245ef417b97fe13245f04147971a13245c8413ba6aa130c0a391170275051e3f98aa726aa00048578147038205ec43582790cbe198c8ca85a906224c6c43994aa82f751e49aa41499dda052476341799e663a940f98f3882cb252c48f412d8b424804a1d903e81a71bf47634061931a1fdc030818b025a17342e885cf01a6276c1c085ad286205941a483bb01be0d049834165825a173c3fb80610316034c4ed83810b0a254c18185ad0932274c24b89bb1386060c83f817b181610d496f949481a704b42e680610fee1a842e785d10932125c4dd8629030626b43d785852862034c4a9893b091a168c18181c106920592096d3631359018631c8499092e26ec4e1818300ce0614030817f02ee0c6418e9361255625f40ba896713be062c31b8297060e18a4230817b032a0d24383870f0e2a185428d930713b501860c289c30d0e19d4270817909f6272c096818b033601820c5c441135904b694e891c80c3270c4ef863313a611842ef839f0bfe09cc196818b292a018483f82f90e521cac1c6838b0e7a1d3c25683c10a0901862ff8349029e018409689ac8337195431484610e0e1cac39f871d20fe12b42cb8349077a26b4a13891c832b0c9c192949504e64a742ff418585fe03fc4be417b8b9a277c83f87330e1e1ca4374872f0ebe0c1c0bd8319063a25f44b39281127505ee2e689df0b9e1fdc350817b0bfe4f242cb931713b505ee3fb82730b0a0c94181895281ef187430f80f682e721fc0c283d282e3149c31d93bb1f4a02e4137839725a9052600b841e82870004093812b85b20032093d2730001047e2ce81268227082c2a1410da86a0034328410183ca356458c8279175102667fa8ee503ea3f72047c1130222028c8a440838c723a7c04c919080a3000431c91c105660ac430f82a1053e043408080130d3e01442b8886f0bb2022c041808f1faa01040ed80670af9023e8e082b3000218e4158869f0116020c04787b8820f0624474408f8566000431c82b10542043403381da81170ec400640838562187c000863923820acc14f869f00a215c42ec886f0542043408080130106022c033857d0f723f5402040838562187c000863923820acc14f869f00a215c42e6886f054204340808013001a236c8d281750ab60db424b84990756221438b80411106041ca51808f0106261414888e91d8e5022083c55b0e2e236c129817521f21ffc7638929281223a2028d12300a1022e000863905621a7c8e082b3054204340808013053e0a542ad88cb001a0db424b84990756221438b80410116094c0839405023e0c1c850868721760baa08fc17502a626b4442811f128625b4094c3032709047e44292251291041e492893b1252249c1c3892306124892009c67d013e02a474c819520be004a080c00d07261a7a06fc4bf0775036e2cf88ac819f166c31394b7029a1e441a481b90eea160a050c0a501460c7a04cc17b1305024e20187948123036c06783f880f30e4438c8695223607041aa407785de47c2026c2dd20d90126024804d1289019e0b881732321005605a8014809b09fc13b8954809309e413b898e807b457c37840299f3e26fa00ed1fb04c600560518290801b0b6c006863b003a005402685270092041a00ac2db003a3a640068029007a470400a403d9d3218ec154803d007e02640e9910d035a01da01ed2a50c3a012200ac2b1002a4a5c14f869f066a3f54011906b228e00f4048402985b60074006863b00524b2c1549205093a18ec11980332562047a031c243051900a600e82b10542470416d800d0c76127426b87fa803b0b6c006863b0052012430e85270a620074031803f06f6527487a406385b6003401480490a620aa431d8063057e51c2031c2db001a00a4024861d0a4e00742428667064212549658033036e1afa024c2a90c76448403b81a71f4a02e4a38401d80520aa416d800d0c76481424e802905520b6c006863b003a4ac4a38401d893a00a415492cb05b6003431d81a70c4641b4298852f009200cc7a283a30252007428792a926fe07a4031920f01fe10dc0d4406380660e8c2bb85130a1e13fc06f87b907c20fc40ac806703b6066a024c6870b9a430c2b9402985b6003431d8063009200a4a2e836106ea1a7424080790cb90126049800c8053018c16d800d0c760ac4310861f0d3e00a419a917b277602e495b40298d3e41ac14f8621092a47040038029064200cc333810108a604ac8b98049051a3b1c2b680508093028417680488257066412c41018cce06da031c00d00c6024e095869f0561018e16d800d020e1274158869f0202470415882a1093a188400682db0d3e41ac3f88111053e041c019863b028605240d8828d2562094c1cb8cdf001e018c0f58093014a217c0f385bb1d8e097c27781db127a) (ReplayFast.packedGroup 6 0x18a401780d70af6194c04e892706021e443ba801925ca4a6401983490856032445882d480bb035c02e893081eb1684496904f1245037ea3a892c80bb50d4018805d01be04ac3e740dfa4e616b40b8864f0456037c1d985ff21fa43e489e909d011a212c0db854d0c4603d40a740df8b5a4b7c11581970ab2154406f81d10a5610f40b788f9092203dc097830d09fa4dfa0b8c5ad271a05ec0b8405d8332502448289eb1e8a0b42018c9ff03622c745b2893d00622bcc5a987cd1612458c59f4031804250d45b94025804a0172013c02700610756293930280ef05dc03b40c98ca603220dbc1d1131506c60008183a4e606c40c1800083630b6400041a585b2060e24c800c8067060c019415fa93200340af418393e21e9c59041718b5a05c49c681a506c2060a0d6c66f02fe47ec2fc4171a83612d40b84197832e28e20d1c03d17b104e62d4908301aa3192087c10f1bb904867b88edd02323cf208ec04903a90166581812500b204746724059824a306c581802119da01646738cd503ba18e493980fb0abe1df44bb411d8242030e08e80c2824332ec2d788671bf2306c581802119da33544bb81050b5e339c9d981dd01063da208ec1b1027201640908ce480b332640d18ceb04fe25dc9ab828d035a32ac08e80591db906b69728cba824300046758c9904fe04840d689771836125c66a8cab020a01640418eab27e63dba090cc9919d609fc2cf802f10e604842a181c1036d04862cf86270c12147c829812119d1030e6758c1b19ce030c0dbcb91036332ec8278a44835b125c00641a582e24c620d1c8670d8d065e1b292e50882037a018c02d00623a6a098c30d0bf9043624b82db106903b620b84588073522c8ef9316805706b42d6810d01da00ac0d18001007204c40cb81a5092a06dc0ed81b113260e244d541b7a0fa04448ed863d058906c60ed89a2835b068c00085ad0262043407681a511ae04ac80141a5805616b493b863b092a1a748ae82c30305043600081310219068e00081310b5a04342a840eda1d6154a01cc13101da00ac0cb85ad08a2154ca0c852b00720ed40fd837881db16b41a5402b832e111460684d526b24d9492b802b0b5a03b20cbc51524cd043630b810c8057468413e85290b5a15440cb935d005652ea0cbc27d0b5a14a42a891dd23a103a67998f931f163c1c074911122ad065610d93d12359064e7b181f71ee1037e1c090770b5a4c1c5ec834101bd062e73f88e8830f00fc1bd84970e4506163b9937483074a6498c9491007e44720bdc3ab292102160428bdb1522413c6dd411fa7423e92042cd29030a049462b817b19920c240178657023e381c313808503050616042812518ae05ec66483090cae00bc7078625030704a45a3411f824a315c0bd8cc90612195c181802f1c06047c7069201287a0c943008201040e1c2470586ed0b4e4e9c2b48560823f049462b817b19920a5c18188cd27821b1c35b8e0b1c1216ec291811e810b1684706859d1c16168c703817b024a380c62b8cc9287a0804042417b8002060c7068223278205ea0c1c183168e18340928c570606061485083071bee1c1438486ed214a26da0c2c6531c1616ec2e981e11c11060e0178303168e177c111828d04f6060c0c28e8b025906160dc81c11e22381a0c1c22302f70274548416382c638242e693631b7505aea4b92352659058e2ad8639136e37dc939943518ae157c07d85690ef9056e2de827f1e2905566fc80fa82974ef45ff85a11ca5051e35980010c7243d209dc1ed0c7e4ada049c3a70ef6024a098c4990001017602e80bf059d048e24b800080ff0314a0a807e8227041451040d7804224fa046d239241101ee31c9361227619ca017c07b005e035c09d8123011a068a03dc1310226051c103802f00f650f413b852501ae16bc089813100f6051c103943d04ee04ec96f81a4828f00bc0a580d70276184c046817a826300bc09d81130446052c04e80d703162544046c5af25bd00be09d81130446052c04e807b056a000c06b865f0cc600bc4a08183028e09ec0c287a7011a056a017c14b01ae044c09d802f02621e9c0c9855d10a500be03d814b052e035c089813b0cbe198c13d8309287a0c94103820504061c1c384870b0eb61b7437986cf0dda1a0c3d387eb030e06540e0929124fa07fc69d854325ea00bc06584090c0a14840b182bc8297035c8a6813a80f7035c08982230276049444f82df02d6065c0d688a704f607940a5884f0382150403d8833044e05520a5c13b0f4e035a03dc113032e04940d688a704f604ec06b8223113e0b7c0b5865f0cc6484428e86db0eb6052c419878100f616a41e6868f0bd906b609d913501ad065e09281e882ab049462d84c918e90496a1a800081af000408981b1070e09dc9b6813b0cc6035c0dc81c1032e456441881b7064a1c1c379826b03e9035e08981b1070e09dc9b6813b0986197c3319435106206dc19280d70e0e080436e86f3047201ec8e481ad0fd604940aa41f58362044c111813b013a0c3c99681ac818709e40e080c283d74a2c7bc41959c921324708418796c613245a541859606132457e41838276044c111809d199a1324674417b9c2e1324729416b9832132460d415b92b2332a0a3ccd1099233b2089c00102264624a1a8449030a061c0b58663027606540ad82df028e)) (q (ReplayFast.packedGroup 6 0xd40308009013e02a405580ad227a417c3518046806b06c4029801f0002049c16c86670b4a020404e8071006a0ac2049c627111100d60299135006a06c400082a100ea02bc0ab813308350206086815e80e306c4038801f056101de000812705b2434404040718002049c16c801f00a203ec15085a50cce165c02991350c7201d403b80ef0f7213840388ec7010317c41084071805e001c12f8069161e21540388b5100b22bac0b58b6280ef01dca2c919080eb054403393d880e329bca1740618002049c16c8155003e018403894130bfd01c600f82b12382000496f80530432434487e91f1070a43e40a74065a1a247ec21a406180024b7c9e080530672027466f913502a619a426d84c3000e097c5878a6f020e2ce2029c001003e16c404693150986049c16c9135012645940ec863923820ac4430829f0542042c51d87bd0222092c0cd86fd04e6050c0ed8061007222140328985008b4de44ae401f8002049c16c800d00ea0004093801f1d3244d415482d90c724f0424c8081008a02dc33385b1013a0f0c15b92ed012e03bc3dc871100a6051c2e6947b0bf901160008499003e44d4227819b008a199c2d88788808b007c093800125be4f042278e99043217e435080ff19be0b640aa8df90c7212641d69135055203641dc84270102043405f8061000e501c04c8003130a000403288850c7203fc01c800702b20b642df802f05fe031416a91910f160c1c0bb86ed20a6268c208848909c6121c0388eb112be01142b0400380062742062c2ff09c219bc710830905aa258205fc44f0002049c16c86390932066c1dc80b38b7e076a04acafb16721f3457340818002049c16c86390b7e01d400f8e990b5a154435b81b7016e174427a80f680eb007c89a81270552000416c8639062604ac9e084990766061c9c185ad039e0e042e792df013a43440c8401f824e000416c800d000218e4093801f012a44dc26783e307d216bc81d8199227200bca288075007e0aa4189834903720b649e087af032e0eac9b1940b0b7e01342e681d300a6088c059845f19be0314064839f0bbe020403080391232245448489131236147c2f44081817e25d4040869b0e4e10c411040c5a78200bc476949511de147c2a387610e6211dc0b189130312295205fc0bf0196031474940bf9d7602fc78140c98192100c7d640c99f5e102c7d94095807e0aa4189812b092e12641d98187039e072c2a692670cce17fc26f913d0e8d01d600f803f000218e409382a9062601cc03a809526be02940519315039e03240c2407587e644da00fc075003e035c40483ef226d035e03a801f21be01cc0a187af016e16c49af40758002060c0cc401f8002049c16c80d700ea050c24b8499003e113c06f80ef061a1a8407886b7019e4bb409f401f81ae050c000801f01d603be0bb84fb232103ae06b8075028602dc2d885ad25da04fc06b8075028602dc2d880010c72007c9e0812705b247a4118813d08fa06dc1e1918d231e0c1c07583bb20ee216486685b1000212649e080f501de2a1a07ac8ed13f62a7c52e82e3142903be3298001092e126448886271502294c2d88597005e06240778129141503be00089ef108623a44fc40eb800218e411880d7028601d405b85b1003e049c23e82a9007a173409882732556138424c8497005e24445298a8111aa4c9205bc001024e0aa431c8df90345007e000863909324f0424b88bf01fe050400f80b70cd2502ca3684de816f16b42d880b681bf01d40008639117e08c407f8439028240dc26f800b262a499c87a40d781ae049c15480ff000218e411882d91d820bec0d5800d00024f0418684e901924c5206bc1270552000416c86390286035c01e83ad0b9a1a1c413807a81af000409382d902864f0406b90e120ee2f643d785b1141628944888a5314fa28f40b58a8681af050c1dd80010286049c22082d9010606a2049c5b1050e17442fc405b8c4e1eb201cc143000200e424c80588073242c01c897d229a25c201cc039012625ea01cc03912f213fc02d849d01de25c202dd2e512e100e632984ff0002189c2cd8971209e250c01c875f0286125c017805b0f21024e06b809312f1035e4b884ff0002035c01784970285035e8278943224a44d44bf40938f4e25c202dc943060625b201cd1f5000d000e4c4896103ba000c4eb89d30fde273ca5380d7129e00e40ad89d4807307742ad80fb1fb2148c2d880cf0b7600e4226805b0ece1db413985f30ee21b4c0fe8fdf012615fa067c5b10c72428433881ad019e4c5206bc277038207aa067c0f1214218e4338817f001a0326333830d28160f9a019c2ff01d500860e79158800f2414010893f01be45644928007019200c406b892d003224dc2cf80330c4e24a407a893b0ca6147c06786651246027437c932d124d03d6482914d1259037e003892d003224dc4828033037205348a7400781ae24d4482892d09ba006449b80c90062167c3e8802f098a24cc44d82b1055a001c2338363114a04ac3af8f41127d035e06480d7000224b400c8937120a103c493893b0c7240ec827895b1032248c08e82071fcd035e8d0892c8193241489a892c809f46940d7804e80bb048c09540338066248c181892880672414827892c803324b40ef892d120a453c4968905209e248c02e80f50b6624d42ef80df125e) (ReplayFast.packedGroup 6 0x17e00082d901f6000c02c8011001218e4763827301ba0a3400b801d21420ac420f85d7054216ac3df8019049e08044ec40418002049c16c80508057273c4ea851d0b3e21f2001c00124e60104115829d00c6000401580090006005c02f80f10f1a4b5c020805d01fe18e4081820f215e205202fc0010c7200f2001c01100c209fc02080f100c60004015805f03da014c0018065011e007c7b88fa3022e3cf2032c12100be3d14000406180820024030822b1c950186004801101e2017c03181ed0002393c63c81dd00c23f4c0158e5313aa18e4141830700ca007c7cc816522c6378a032ce051da24c6c79c875902321ba415c406180c60024727801100be31e40ee89d50056000407881ed01ba005c3c681c51d3e3da47cc811b1da1014e2c581cf01a50106000805d010a03c403180090c7200ac141830700220a3404e814b00a60182015c00100c6017c76080ff053a004400486390056169c2e385291e2219a41a491270906188c0dc81cf0e36130c042828d013616fc24e84350c523684a5a8307011a1cbc39986d10e1e0cac472902312c100ae078805f00c607b4008800900ca00ac6398e4b1c8e077413f8fd301ba0a347cc80a911d900ae14e806505f63b040788009000218e401591c1039a010400080650056470402e8085015206e492084c30b5605f48c78307053a0bec0318ec101e203fc0048639206e188c28d84df0102192c01e810306920fcc6d087010e5e1ccc139875f0e1e151c195859f02c902a68e081cd053a0bec76080f10012000431c9163239204d4058825d05a6513a015c627231e0c1c078805f00c607b40088009051a18c404d802b22c647240468e8d1fa6077463c8b7f08664802046ce4f17fa0dbc3158e3680570024008809b051a018c02f819900550196078805f00c607b40088009042a0a3431880650332023404d802b8056393c13387b2813709fc13b8c00805700440cc8009051a00047d1816500520704015408d83320a346398e4711da04047ca406580c600048b1821501fe0a7431c91c11cee4f1c1e192ed047a061c01b80650c4616249b082f120f21b5408140658012000431c803d0206114c24b847080c7017c14e804f000218e402f80f10022002403280630c3a02340cc916300a206e47d285710b7637746f1874b1bc1023603189170c3a000431c805f01e203fc0288fa5034e06f42b893b9252a0ec40ed40719ec604247b440638002017c31c801100e20214032829d0c46049c04085bf01e204ec1518531005e3b0407f800900a206e4046827301ba0a3496b87bf0476018c0e6918f0cd20abc1838839054e13f41ed84df26c20fe42dd834900ee3684551832a811b017c02880010c72245c032829d0c46049c04085bf01e204ec1518531013602341d8856503b64d840cc8e7720c5026e0c3912722c60892046c0f100be04ec0008917002218e4032829d0c46049c2b985bb00a206e407f8ec101020a8c05d85bf0a620024046801f10b203dc9768839054e4cdc0488077012f1ecc6f1408d87761b540ed408180be003203bc16511da1d2ca4a4071892e0034845406580220024000927726ae0a3404e814b05e60c1c029806100ba0212030c473005e18a40948a1280a706643298e53292a09fc73e401180020044a1a8aea8023004402c805322c62ce2029d4090332001c15a80010c7216fc1268f5a8023001c17f830900225024029832680230c2417f80090062014c1928011209e2ce2029c7090dda525c5a840478cae0214314802f021e4de4019827f1c9d0106134813d016100ae7bc87630da607e40ee8c2b060621ca00fc067083500660ab814f0f821344a2c401382ca09e40144011a83a2b62007c009000218e440a894712ad002600f8001024e0b6402880130286000437e80110012003c3d793630ba243e2007c639251e3af404d83bb001e1bc2009c0130cd2007c8e085970002049c16c80fb0c7200240d2819900224f0400f895b00ee006408a8f0b0053011c4834019800218e49e0801112b60024502812705b216fc0d2805d005e006400f800710aa01a4a04825f1de609344748212803718e40c8401380120004093805d0022069416c81430052004c26f80650f5d004e333801100024f04004801f024e18e44128195028600a416c85bf281603ec0d28199099e0ac400985ff21fa44f486894310351004e000812705b218e42df8011034a007c87083b30082004c00d82191d8e001c0b980688053007c8e0401180024f0400f812705b216c417a80cf0b9e1744015858501fe004441287bc802300240009315003e4f0409385b105ea0b6400c8df9019e174401582891ff21bf42e7858501fe020c03382190b76055426181a505620a5401a804303b605d40bc891b025600a41dd838311da18cc313851d0246244c00884750dcd00d60ed8006805716c44cb824a8033002400f85ad00320fb40008019003e16b417a86b70b9e4c54904852d0ab243cc00482890b0a3fe407f87bc80330004093801f0b5a156489382d9283603ec904852d0a360024015819921e6065401a8273227a1adc2dd91c101060064021949503b600e4483859d040e16043bc86e31e363f340f98ed6803306640ed8018808f1fe450340358002049c16c801f0b5a15642ff83b30019002600f808d00a6007c000812705b2))) (q (q (ReplayFast.packedGroup 6 0x64189820f007e008c82784dd22c64bb487a807508e204cc25b87b8804700ac0008127033200641a480a1037201740178009000e008c14687ff019a4b0c476818d1225008e0038001024e017431c82a90032083c1a480a10372050c1cf802f024a000c004905d215e0fcc486891300761cac3a7803504fe009400a8023004d00ee83f806f1379009e3a78027006b05944e28f1f1399009e366827f02da07e2011c001024e017431c82a90032083c8578143086a0c1c82e83f3001216dc185800703320ecc1d58349014206e40178125009e15cc2ba94a30b76087c28d80e304e6008c3838781004e179c4c7402780ee0caa011c75b0e56151c30c89b8803300640138023215e2444015c001033218e409280b2804700040938027033200640e681c7024a0aa40a18639005600f402783ad07260e5405081b90b7e002401a9075011201cc86f823d004601b445f80f70ae216ec0ed8199000e4b0c03b890c806b00040138199024a18e42df81a8804f00640e681c70002049c09282a9028618e4015803d009e0e4c2df805d005e002474c904f00461f9401382a7006a076c01c898500760c244ae403b910a4dbc13f89ae804f049c1548001024a18e40a185bf0032071c015803d0726073474c8023026e0394027904f2686088c1d683950142000c004806701ba067483c801b017a03449b081350b760bec1008027161e014c59d8b3d0e9a1cda013d4071d3a009c03e86970d5603f40b3811914f500660008127024a0aa40a18639005600f402783ad072a002401d8047013a0064033801b0f724b7c2688bed09721362023c02b0076000409381250552050c31c803d009e002414683ad014206e42df839f00ba066402381db280e4b0c02c8e9d0092009c0b28feb0182020a023c0010332012a01dc001024e049415481430c7200f4027800925da0a341c980a1037216fc02e807300761f4c15785bb08e2011c0cc803500b306645e3802f03b64b0c03b88850092263406681650ca61e12023c03b25da000409380a10c7201cc3e981250552013c00492df09a216e403a80870266087a015c02b0002050c1dd80470097049431c85bf006900ae0008127001200ac14681430776011c09286390b7e012c050839f00ba00bc0ed8099280e4b0c442804900b2426c74e806b004e03040418ea91cce3b24073815d135e03f486786a702d24802041cf670d1a432c07e80e71ee1016600081270012011c14680a1024a18e40a185bf03b601241cf8025007651141f8904c804b3a740128edc8057000409381430776011c05081250c7216fc1cf8009044600ac0ed8007010616dc82e83ef010a0c2c02c4085809601ac04c40838002049c0928639028616fc1dd80470056076c0038223009602841cf800906a6026403580d501d901ae96194071d3a009c035878f0f623aa476d8ec90d2645d4073833103ae19ea02cc6c5002a15aa015c00102860eec02381250c7216fc015803480a7001c59a8ae7012a508c73b8b36808f019c36a402b84e6049c0508001024a18e42df80092586076c015803382ca413c4d7402b84fe2614827890c8043066401a401d82263e7a008d04f161d003600480dc80070004a1a8001001a03ec001863913122c5c6158d4d03ba34d42df877c801b003400180011a960044093805d234a02146a786530a3e01440dc931b0eb234d40048b170c4e30ac31b84610cfe346452d829722c6030a008c00124e60284028400d8022000493b8125001a004400192e51a31004609280110006002400080fb1aa22c5c6158d4d03ba014c7e9941d174d0046004935b024a000c004800101f60a340e78d4d051a2c5c6a892cd1e22449c6a785bd0291000e0048001000600ac008828d002e00840e7801d03aa4284788841e80230494015800300b20bfc00880090002020c01980fb008e014c04d8081109a1c5c8a88960810300040048639224e171ca2e81d1045e417a023c0010066000c01580090c72019c0cc819d258202944ab85a725be006a019c0010006020c0158059002218e448b927700ba00bc0428047258e00cc0458067033a3b1c3dc809f0552072c0e88237033d011e00083fb0bb600247a393570296149c17f86571f4a04ec2aa845f255d00ce00092770c724b1c04581da8057000c02c82ff0cae004400480010c72049c16c805d010600bc01981b9055200ac047808103b6022c83b803720be029405180a7003601ec2dd8047009e069c03b90f5215e025a023c001024e0b6401980110006020c00480590cae0bfc02e802f037200ac04781db006e417c05380a30036029489380850c5218e44ab8139008e31e463980db18e9028600082d921aa047c07d408f8012000c02c865705fe0004093805d005e00cc0dc802b05b2020c008806701ba106c0ce80a501423e94710830918f2023613f81208103000409380330012000c02c865705fe017401781b900560b64041801900cb1bf40ed402b80561c5a00cc2a90002017416c863902ae1f040638019029e1344107800b025e017c10e81030842006a02fc19f20bd00ce000812705b2000c020805f0dfa007c019929700c500ce000812705b2010407d801100be007c0018061022a01740428629005e016432b800904ce23b40b2859f006628b2031c0010c720062030c00900021e3400e82652141) (ReplayFast.packedGroup 6 0x4dfc078905f09fa005c00584a711da04fc0748911038242bc014400f824a00040098027000a001c763800f04ca0902007c003033200140038013024a009c0048ec7051a4b5c1488fc9033e42bc4884005802600040928003001e00440028199002a209400d801d0042010c07d81e723e64e82010c0130002049437e802d049206bc00c401b8002004c4128011024a18e42df801b21d200b4038401b8022004c092801b0285005600281990022003c00981250286000c004828d00360a34010801d1f450016008800f0026050c0928009000a0a3400a801b00423f0c0e0880716ed00860708279020a2dda00dc0010c7216fc7b18f71032607c47588f6921c2449c37e83b101f63e1c7be8eff1f06156c03c4015803600040048005001e049431c85bf0029006e0008009000a0a340088013024a240400b80211d8d005e89393cb010100561468d37185a04045ad40058002049c00780150022000c00981250c7216fc02e802f004a08ac82780930446344c68a8c2510e221b468d81051ec606ec0e180051a2e13440328156800b18dc0828461284606fc39b872b238e11e41a6853f01f2001438a8304802b165c2d0859f209a2e7c1158d1a8023003c00a801113dd0056007801300120054567801710860c0457b9163161d005e000812716260494572863700ba2c4423086290426004c31c802f000606fc58a89ef09a2005c38e8737211a470403a84e1110d005e32b91c115ed003e00991c1001d00560e48f110365003e00081270012003c14680230006062409286390b7e0174017806914de168413d932509c21ee403380371cf623a2007c01300020494004801500ce03740cc819d2582029406890e500a2003a00ac0230006004c00081250c72049c2df805d005e00548e081890002006c01a874f0ea21d5c39c870f002e0c9c183919109c200dc02d803b061208ac576403b95c62bfc8538afc806f195c7378ae3020a2bfa01ac0010a16178c740818b002f03cc17f8016803706247d14017a09e2bea00ac00300260004093805d005e0494004863904e6005c00a91c100361ee485784e10d224c92016c0090059008e0018189002604940048023004a1ecc0138043005b0184078878c804f0084000402580260004092800900ce106c06e819d1d8e03440d782488047000c0c4801300020494004828d0032008602880fa80333b1c00f8114802700040928639024e16fc02e802f000600240dc82a90032073c0e581d1051a008c00987a71d32009c0108025005a02340c480350e06141a01ac1890ea21d5c39c870f1f622252016c125024e000402e802f03720aa400c81cf00261e9c31c85bf0396074474c8027004200940118009051a2c3c31c85bf024209e45cf40258012001c0248949130a168418189a112ba269431493790caa04b401c4021800218e409285bf0032004c3d38023001200840c081608043002400c80130f4e26bc004801900261e9c6e68001024e008c0048019039e0a3405080312586019c0ce8639024a16fc15481cb03a2004c74c8027033e008461881050049009e09b8144804b00240098001024e0aa409286390b7e1ee473b83a11f1100860048003024a000409381430c7216fc15480a10032073c1468023002600c49618067033a0084a0380d11d3a00b41cf805d005e0c0c13b90ef264a1c34273875300fe142a010cb85175e2fbc3e68105173239dc0cf8bf709c63e22009c023024e002400c81cf051a02840cc80130062059496140138002049c0cc8023001200640e7828d0142049431c85bf00ba000c00992c30041004e0e7828d037200bca04801300523e7c2d088e5019a244c3148461004a171ca4a8653207e081c01c812d12190096017834904b648b2011c01903a2072c09380a1055200040928639028616fc00491270762417c2e392c7013e029405180a712ae205441c81448033049c05082a90002049431c81430b7e017401780030012006402a90e1224e1bf400f9077076200dc95380a50146029c011802507864bb487a81d30d86069c238818f004e00d409c803b2812004c0148ff51e7a3c341148ff31fa63dc4198842900ad00ee01d8e8104be00f201dc7b300762e7a01ec001108623a44f7403b84f23e8a01ac001024e01740178125000600240188165105240bc74088e9005735746ac8c31117a2eba013c009000218e44ab81c5219a41ea012c0230032449c0a183b10002049c01b90e1254e028c04f9077003e1bf415481250c7216fc00481c7004a42bc13487450056009c544402b800218e4380924103de12cc3dc402794a600243f280030002049c0a192a7014e028c052809f024a18e42df805d005e009c003825f2812078c2ee81a10d5e04f43dc80f310aa1384a1740278f660624488402580460064893814307620004093803721c24a9c05380a320ee007c37e82a90372049431c80090036017c38093610b7623640488025004e345c59b80770f65009e01180010032449c0a183b1024e00dc87092a700be4d84154863911b202440dc801f20ee00945298009000600049b085bb004e01dca044027804e1ecc59a402789c63eda012c0091511008e00c912702860ec40008127006e438495380a3003e1bf402e81250c72053c0ab866709a2013421a81d323ce05f200cc1270552000402e81250c72)) (q (ReplayFast.packedGroup 3 0x2e0098040800f004c09280510012001409280310026000407d800b1d8e001c37e811d0f8e26ba005c0050012000409280fb0062004c006828d005a00cc0214007824a00140048969006227840ee800101f63f4a002c005000e0004093805d00160044115904f130a09fc00494a1110a004c01781252382003a008c00b000a001c0098001024a0024146805123820ac407d82a11d8e1bf400f8062801f011401c400b80160014000812700ba004c0928027000e003c0168019122618a437e802f238200e446d807b0cae16ec0da89110f8e00a2005c0050002004c0928027000e003c01680190dfa066405280b50172) (q (ReplayFast.packedGroup 1 0x2c07d800d004a003c0c480210085003e69e8c3104ae3572006c001024a002c07d800700120014018801300060a3476380191f7a449c0c4945d0055) (ReplayFast.packedGroup 0 0x40c18009000218e400181250b7e004c0028031000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31160 : (runProg 6 (evenMask 217) (s31160,get4 s31160 0) p31160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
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
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [57] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h74 h76 h84 h90 h94 h96 h107 h108 h116 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31160 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4063 u14 14),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u1 Z4 1)⟩,⟨Z1023,(R (R Z4919 u14 14) u84 84),Z1023,Z1023⟩,⟨Z1976,Z5295,Z1976,Z1976⟩,⟨(R u57 Z2933 57),Z5764,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z4452 u96 96),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1201,(R (R Z5005 u14 14) u38 38),Z1201,Z1201⟩,⟨(R u108 Z2164 108),Z5496,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3333,(R (R Z6343 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z497,Z4722,Z497,Z497⟩,⟨(R u62 Z1509 62),(R Z5107 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2463,(R Z5588 u96 96),Z2463,Z2463⟩,⟨Z3611,Z6926,Z3611,Z3611⟩⟩,⟨⟨Z758,(R Z4824 u76 76),Z758,Z758⟩,⟨Z1764,Z5216,Z1764,Z1764⟩,⟨Z2741,Z5669,Z2741,Z2741⟩,⟨Z3827,Z7275,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4142 u84 84),Z7834,(R u65 Z33 65)⟩,⟨Z1075,(R (R Z4953 u14 14) u96 96),Z1075,Z1075⟩,⟨(R u71 Z2021 71),Z5429,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),(R Z5793 u107 107),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4488,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5025 u14 14) u107 107),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),(R Z5519 u96 96),(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,⟨Z3385,(R (R Z6738 u28 28) u74 74),Z3385,Z3385⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4749 u14 14) u76 76),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1614,(R (R Z5127 u38 38) u84 84),Z1614,Z1614⟩,⟨(R u57 Z2515 57),(R (R Z5605 u38 38) u96 96),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3689,(R (R (R Z7051 u52 52) u74 74) u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4849 u38 38) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,(R Z5237 u96 96),Z1819,Z1819⟩,⟨(R u62 Z2787 62),Z5690,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3862,Z7441,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4222,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1114,(R (R Z4970 u14 14) u107 107),Z1114,Z1114⟩,⟨Z2068,Z5450,Z2068,Z2068⟩,⟨(R u127 (R u121 Z3057 121) 127),Z5832,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4539 u38 38),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1368,(R Z5048 u14 14),Z1368,Z1368⟩,⟨(R Z2346 u125 125),(R Z5539 u38 38),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3470,Z6794,Z3470,Z3470⟩⟩,⟨⟨Z647,(R Z4769 u76 76),Z647,Z647⟩,⟨(R u65 Z1701 65),(R (R Z5146 u38 38) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2581 u52 52),(R Z5625 u96 96),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3737,(R (R (R Z7150 u52 52) u74 74) u116 116),Z3737,Z3737⟩⟩,⟨⟨Z877,(R (R Z4870 u76 76) u107 107),Z877,Z877⟩,⟨(R Z1894 u38 38),Z5255,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2829,(R Z5713 u38 38),Z2829,Z2829⟩,⟨Z3935,(R Z7512 u28 28),Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4384,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),(R (R Z4987 u14 14) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),Z5471,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z3192 62),Z5864,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4650,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1458,(R Z5071 u84 84),Z1458,Z1458⟩,⟨Z2401,Z5563,Z2401,Z2401⟩,⟨Z3531,(R (R Z6854 u52 52) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z714 7),(R Z4806 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,(R Z5173 u84 84),Z1746,Z1746⟩,⟨(R Z2635 u52 52),(R Z5647 u96 96),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3782,Z7204,Z3782,Z3782⟩⟩,⟨⟨Z930,(R Z4895 u76 76),Z930,Z930⟩,⟨Z1953,Z5273,Z1953,Z1953⟩,⟨Z2888,(R Z5734 u38 38),Z2888,Z2888⟩,⟨(R (R Z3999 u76 76) u96 96),(R (R Z7630 u52 52) u116 116),(R (R Z3999 u76 76) u96 96),(R (R Z3999 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4073 u14 14),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u65 Z20 65)⟩,⟨Z1038,(R Z4925 u14 14),Z1038,Z1038⟩,⟨(R u7 Z1987 7),Z5304,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2942 57),Z5769,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z289,(R Z4460 u96 96),Z289,Z289⟩,⟨Z1224,(R (R Z5009 u14 14) u38 38),Z1224,Z1224⟩,⟨Z2207,Z5501,Z2207,Z2207⟩,⟨Z3341,Z6503,Z3341,Z3341⟩⟩,⟨⟨Z515,(R (R Z4736 u14 14) u76 76),Z515,Z515⟩,⟨Z1554,(R Z5112 u84 84),Z1554,Z1554⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5592 u96 96),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3616,(R (R Z6969 u52 52) u116 116),Z3616,Z3616⟩⟩,⟨⟨Z777,(R (R Z4831 u76 76) u96 96),Z777,Z777⟩,⟨Z1773,Z5223,Z1773,Z1773⟩,⟨Z2758,(R Z5676 u107 107),Z2758,Z2758⟩,⟨Z3832,(R (R Z7290 u52 52) u116 116),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4158 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1079,(R (R Z4957 u14 14) u107 107),Z1079,Z1079⟩,⟨Z2038,(R (R Z5434 u96 96) u107 107),Z2038,Z2038⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z5804 u107 107),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4514 u38 38),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u90 Z1316 90),(R Z5030 u14 14),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2304,Z5524,Z2304,Z2304⟩,⟨Z3413,Z6753,Z3413,Z3413⟩⟩,⟨⟨Z618,(R (R (R Z4755 u76 76) u84 84) u96 96),Z618,Z618⟩,⟨(R Z1630 u64 64),(R Z5131 u84 84),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u121 Z2538 121),(R Z5610 u96 96),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3707,(R Z7077 u74 74),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4853 u38 38) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1845,(R Z5241 u96 96),Z1845,Z1845⟩,⟨(R u126 Z2806 126),Z5696,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3868,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4246,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1123 u94 94),(R Z4974 u14 14),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2072,(R Z5456 u38 38),Z2072,Z2072⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z5839,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4554 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1373,(R Z5054 u14 14),Z1373,Z1373⟩,⟨(R u62 Z2360 62),Z5544,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3500,Z6807,Z3500,Z3500⟩⟩,⟨⟨Z680,(R (R Z4773 u38 38) u76 76),Z680,Z680⟩,⟨Z1712,(R Z5151 u84 84),Z1712,Z1712⟩,⟨(R Z2586 u52 52),(R Z5630 u96 96),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3756,Z7182,Z3756,Z3756⟩⟩,⟨⟨Z897,(R Z4877 u76 76),Z897,Z897⟩,⟨Z1902,(R Z5260 u38 38),Z1902,Z1902⟩,⟨(R u127 Z2853 127),(R (R Z5718 u38 38) u107 107),(R u127 Z2853 127),(R u127 Z2853 127)⟩,⟨(R (R Z3976 u14 14) u76 76),(R (R Z7564 u52 52) u116 116),(R (R Z3976 u14 14) u76 76),(R (R Z3976 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4416,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1169 71),(R Z4992 u14 14),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),(R Z5479 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6003,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4658,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1471,(R Z5092 u84 84),Z1471,Z1471⟩,⟨Z2412,Z5568,Z2412,Z2412⟩,⟨Z3572,(R (R Z6876 u52 52) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z722 7),(R Z4810 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1752,(R Z5179 u84 84),Z1752,Z1752⟩,⟨Z2656,(R (R Z5654 u38 38) u107 107),Z2656,Z2656⟩,⟨Z3787,(R (R Z7225 u52 52) u116 116),Z3787,Z3787⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4904 u14 14) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1961,(R Z5278 u107 107),Z1961,Z1961⟩,⟨(R Z2902 u64 64),(R Z5740 u38 38),(R Z2902 u64 64),(R Z2902 u64 64)⟩,⟨(R (R Z4014 u76 76) u107 107),(R (R (R Z7650 u28 28) u52 52) u116 116),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4094 u14 14),(R (R Z7789 u52 52) u116 116),(R u65 Z25 65)⟩,⟨Z1053,(R Z4929 u14 14),Z1053,Z1053⟩,⟨(R u7 Z1995 7),Z5310,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),Z5775,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z293,(R Z4471 u38 38),Z293,Z293⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5014 u14 14),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R Z2214 u44 44),(R Z5509 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3359,(R (R (R Z6563 u28 28) u52 52) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4740 u14 14) u38 38) u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1559,(R (R Z5117 u84 84) u96 96),Z1559,Z1559⟩,⟨(R u108 Z2487 108),(R Z5596 u96 96),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3620,Z7009,Z3620,Z3620⟩⟩,⟨⟨Z788,(R (R Z4836 u76 76) u96 96),Z788,Z788⟩,⟨Z1788,Z5228,Z1788,Z1788⟩,⟨(R Z2769 u125 125),Z5681,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3839,(R Z7401 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4178 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1087,(R Z4961 u14 14),Z1087,Z1087⟩,⟨(R Z2053 u38 38),(R Z5440 u96 96),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z3022 57),(R Z5811 u107 107),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4525 u38 38),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z5036 u14 14),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2320,Z5528,Z2320,Z2320⟩,⟨Z3425,(R (R Z6762 u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z628,(R (R (R Z4759 u76 76) u84 84) u107 107),Z628,Z628⟩,⟨(R u1 Z1663 1),(R Z5136 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),(R Z5615 u96 96),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3713,(R Z7084 u74 74),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4857 u38 38) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1853 108),(R Z5245 u96 96),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u126 Z2813 126),Z5702,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3876,(R (R Z7472 u52 52) u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4322,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u94 94),(R (R Z4979 u14 14) u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2076,(R Z5461 u38 38),Z2076,Z2076⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z5845,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4574,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1390,(R (R Z5062 u38 38) u84 84),Z1390,Z1390⟩,⟨(R u126 Z2384 126),Z5549,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3512,(R (R Z6816 u52 52) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4778 u76 76),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1732,(R (R Z5158 u84 84) u107 107),Z1732,Z1732⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z5635 u96 96),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3760,(R Z7192 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u90 Z910 90),(R Z4884 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1914,(R Z5264 u38 38),Z1914,Z1914⟩,⟨(R u127 Z2860 127),(R Z5725 u38 38),(R u127 Z2860 127),(R u127 Z2860 127)⟩,⟨(R (R Z3980 u76 76) u84 84),Z7581,(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4427 u38 38) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),(R Z4996 u14 14),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2131 u107 107),Z5486,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6189,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4678,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1487,(R Z5098 u84 84),Z1487,Z1487⟩,⟨(R u127 Z2430 127),Z5573,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3589,Z6902,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4815 u38 38) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1756,(R Z5188 u84 84),Z1756,Z1756⟩,⟨(R Z2661 u116 116),(R Z5658 u38 38),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3803,(R (R Z7246 u52 52) u116 116),Z3803,Z3803⟩⟩,⟨⟨Z971,(R (R Z4909 u14 14) u84 84),Z971,Z971⟩,⟨Z1966,Z5285,Z1966,Z1966⟩,⟨Z2908,(R Z5747 u38 38),Z2908,Z2908⟩,⟨(R Z4026 u76 76),(R (R Z7703 u52 52) u116 116),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4124 u84 84),Z7818,(R u65 Z29 65)⟩,⟨Z1070,(R Z4933 u14 14),Z1070,Z1070⟩,⟨(R u71 Z2013 71),Z5421,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),Z5784,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z297,Z4481,Z297,Z297⟩,⟨(R Z1256 u26 26),(R Z5018 u14 14),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2285 108),(R Z5514 u96 96),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3378,Z6720,Z3378,Z3378⟩⟩,⟨⟨Z548,(R (R Z4745 u14 14) u76 76),Z548,Z548⟩,⟨(R u127 Z1595 127),(R (R Z5121 u84 84) u96 96),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2504 u128 128),(R (R Z5601 u38 38) u96 96),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3644,(R Z7042 u74 74),Z3644,Z3644⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4843 u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R Z1815 u107 107),Z5232,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2774 62),Z5685,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3858,(R (R Z7421 u52 52) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4210 u38 38),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1102,(R (R Z4966 u14 14) u96 96),Z1102,Z1102⟩,⟨Z2059,(R Z5445 u107 107),Z2059,Z2059⟩,⟨(R u127 (R u121 Z3045 121) 127),Z5819,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4530 u38 38),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1362 u28 28),(R Z5040 u14 14),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2336,(R Z5534 u38 38),Z2336,Z2336⟩,⟨Z3441,(R Z6783 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z635,(R (R Z4763 u76 76) u84 84),Z635,Z635⟩,⟨(R u65 Z1694 65),(R (R Z5141 u38 38) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2556,(R (R Z5620 u96 96) u107 107),Z2556,Z2556⟩,⟨Z3719,(R (R (R Z7105 u52 52) u74 74) u116 116),Z3719,Z3719⟩⟩,⟨⟨Z864,(R Z4862 u76 76),Z864,Z864⟩,⟨(R u108 Z1862 108),Z5250,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2821,(R Z5709 u38 38),Z2821,Z2821⟩,⟨Z3881,(R (R Z7488 u52 52) u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z161,Z4356,Z161,Z161⟩,⟨(R u7 Z1143 7),(R (R Z4983 u14 14) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2080,Z5467,Z2080,Z2080⟩,⟨(R u62 Z3181 62),Z5855,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4610 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1424 90),(R Z5066 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2391 126),(R Z5557 u107 107),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3524,(R Z6829 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z705,(R (R Z4800 u76 76) u96 96),Z705,Z705⟩,⟨Z1740,(R Z5166 u84 84),Z1740,Z1740⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z5640 u96 96),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3775,Z7199,Z3775,Z3775⟩⟩,⟨⟨Z922,(R Z4889 u76 76),Z922,Z922⟩,⟨Z1922,Z5269,Z1922,Z1922⟩,⟨(R u127 Z2868 127),(R Z5729 u38 38),(R u127 Z2868 127),(R u127 Z2868 127)⟩,⟨(R Z3991 u76 76),(R (R (R Z7595 u28 28) u52 52) u116 116),(R Z3991 u76 76),(R Z3991 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4442 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1195,(R Z5000 u14 14),Z1195,Z1195⟩,⟨(R Z2159 u44 44),Z5491,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z6227 u52 52) u116 116),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z444,Z4702,Z444,Z444⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5103 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u127 Z2441 127),Z5581,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3596,Z6906,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z746 71),(R Z4820 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1760,Z5210,Z1760,Z1760⟩,⟨Z2665,Z5664,Z2665,Z2665⟩,⟨Z3809,Z7265,Z3809,Z3809⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z4914 u14 14) u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1972,Z5290,Z1972,Z1972⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z5755 u107 107),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R Z4038 u76 76),(R (R Z7725 u52 52) u116 116),(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4064 u14 14),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u1 Z6 1)⟩,⟨Z1025,(R Z4922 u14 14),Z1025,Z1025⟩,⟨(R u7 Z1981 7),Z5299,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2938 57),Z5765,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z285,(R Z4454 u96 96),Z285,Z285⟩,⟨Z1202,(R (R Z5006 u14 14) u38 38),Z1202,Z1202⟩,⟨(R u108 Z2173 108),Z5497,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3335,Z6407,Z3335,Z3335⟩⟩,⟨⟨Z500,Z4724,Z500,Z500⟩,⟨(R u62 Z1515 62),(R Z5108 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2469,(R (R Z5589 u96 96) u107 107),Z2469,Z2469⟩,⟨Z3613,Z6941,Z3613,Z3613⟩⟩,⟨⟨Z764,(R (R Z4826 u76 76) u96 96),Z764,Z764⟩,⟨Z1765,Z5218,Z1765,Z1765⟩,⟨Z2744,Z5670,Z2744,Z2744⟩,⟨Z3828,(R (R Z7276 u52 52) u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4146 u38 38) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R Z4954 u14 14),Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R Z5431 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5794 u107 107),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4492,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1274 121),(R (R Z5026 u14 14) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),(R Z5521 u38 38),(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3386,(R Z6745 u74 74),Z3386,Z3386⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4751 u76 76) u84 84),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1620,(R Z5128 u84 84),Z1620,Z1620⟩,⟨(R u57 Z2518 57),(R (R Z5606 u38 38) u96 96),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3690,(R Z7069 u74 74),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4850 u38 38) u76 76) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1822,(R (R Z5238 u96 96) u107 107),Z1822,Z1822⟩,⟨(R u62 Z2790 62),Z5693,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3863,(R (R Z7442 u52 52) u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z88,Z4226,Z88,Z88⟩,⟨Z1115,(R Z4971 u14 14),Z1115,Z1115⟩,⟨Z2069,Z5451,Z2069,Z2069⟩,⟨(R u121 Z3059 121),Z5833,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4540 u38 38),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1369,(R Z5049 u14 14),Z1369,Z1369⟩,⟨Z2348,(R Z5540 u38 38),Z2348,Z2348⟩,⟨Z3471,Z6795,Z3471,Z3471⟩⟩,⟨⟨Z649,(R Z4770 u76 76),Z649,Z649⟩,⟨(R u65 Z1703 65),(R (R Z5148 u84 84) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2582 u52 52),(R Z5626 u96 96),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3738,(R (R (R Z7156 u52 52) u74 74) u116 116),Z3738,Z3738⟩⟩,⟨⟨Z880,(R (R Z4872 u76 76) u107 107),Z880,Z880⟩,⟨Z1898,Z5256,Z1898,Z1898⟩,⟨Z2837,(R Z5714 u38 38),Z2837,Z2837⟩,⟨(R Z3939 u107 107),(R (R Z7520 u52 52) u116 116),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4392,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1163 71),(R (R Z4988 u14 14) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),(R Z5476 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3193 62),Z5869,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z386,Z4652,Z386,Z386⟩,⟨Z1461,(R Z5088 u84 84),Z1461,Z1461⟩,⟨Z2402,Z5564,Z2402,Z2402⟩,⟨Z3534,(R (R Z6861 u52 52) u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z716 7),(R Z4807 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1749,(R Z5174 u84 84),Z1749,Z1749⟩,⟨(R Z2637 u52 52),(R Z5648 u96 96),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3783,(R (R Z7213 u52 52) u116 116),Z3783,Z3783⟩⟩,⟨⟨Z938,(R Z4898 u76 76),Z938,Z938⟩,⟨Z1955,Z5274,Z1955,Z1955⟩,⟨Z2894,(R Z5735 u38 38),Z2894,Z2894⟩,⟨(R Z4002 u76 76),(R (R Z7632 u52 52) u116 116),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4074 u14 14),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u65 Z21 65)⟩,⟨Z1041,(R (R Z4926 u14 14) u38 38),Z1041,Z1041⟩,⟨(R u7 Z1990 7),Z5305,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2943 57),Z5770,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z290,(R Z4462 u96 96),Z290,Z290⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5010 u14 14) u38 38),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2209,Z5503,Z2209,Z2209⟩,⟨Z3351,(R (R Z6525 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z519,(R (R Z4737 u14 14) u76 76),Z519,Z519⟩,⟨Z1555,(R Z5113 u84 84),Z1555,Z1555⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5593 u96 96),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3617,(R (R Z6980 u52 52) u116 116),Z3617,Z3617⟩⟩,⟨⟨Z778,(R (R Z4832 u76 76) u96 96),Z778,Z778⟩,⟨Z1779,(R Z5224 u38 38),Z1779,Z1779⟩,⟨Z2761,(R Z5677 u107 107),Z2761,Z2761⟩,⟨Z3833,(R (R Z7318 u52 52) u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4162 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1080,(R Z4958 u14 14),Z1080,Z1080⟩,⟨Z2047,(R Z5436 u96 96),Z2047,Z2047⟩,⟨Z3018,(R Z5805 u107 107),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4518 u38 38) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5031 u14 14),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2310,Z5525,Z2310,Z2310⟩,⟨Z3415,(R Z6754 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4756 u76 76) u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5132 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2541 121),(R Z5611 u96 96),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3708,(R Z7079 u74 74),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4854 u38 38) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1846 108),(R Z5242 u96 96),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u126 Z2807 126),Z5698,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3873,(R (R Z7466 u52 52) u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4318 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u94 94),(R Z4975 u14 14),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2073,(R Z5457 u38 38),Z2073,Z2073⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z5840,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4562,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1378,(R Z5058 u84 84),Z1378,Z1378⟩,⟨(R u126 Z2377 126),Z5545,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3501,(R Z6808 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z682,(R Z4774 u76 76),Z682,Z682⟩,⟨Z1714,(R Z5153 u84 84),Z1714,Z1714⟩,⟨Z2593,(R Z5632 u96 96),Z2593,Z2593⟩,⟨Z3757,(R (R Z7186 u52 52) u116 116),Z3757,Z3757⟩⟩,⟨⟨(R u90 Z899 90),(R Z4879 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1903,(R Z5261 u38 38),Z1903,Z1903⟩,⟨Z2855,(R (R Z5719 u38 38) u107 107),Z2855,Z2855⟩,⟨(R (R Z3977 u76 76) u84 84),(R (R Z7566 u52 52) u116 116),(R (R Z3977 u76 76) u84 84),(R (R Z3977 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4422 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z4993 u14 14) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z5481,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 Z3255 127),Z6019,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4659,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1472,(R Z5095 u84 84),Z1472,Z1472⟩,⟨(R Z2425 u63 63),Z5569,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3574,(R (R Z6881 u52 52) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z723 7),(R Z4811 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1753,(R Z5180 u84 84),Z1753,Z1753⟩,⟨Z2657,(R Z5655 u38 38),Z2657,Z2657⟩,⟨Z3789,Z7227,Z3789,Z3789⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4906 u14 14) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1962,(R Z5279 u107 107),Z1962,Z1962⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z5741 u38 38),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,⟨(R Z4018 u76 76),(R (R Z7680 u52 52) u116 116),(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4100 u14 14),(R (R Z7801 u52 52) u116 116),(R u65 Z26 65)⟩,⟨Z1054,(R Z4930 u14 14),Z1054,Z1054⟩,⟨(R u71 Z2007 71),(R Z5418 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),Z5776,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z294,(R Z4472 u38 38),Z294,Z294⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5015 u14 14),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u108 Z2279 108),(R (R Z5510 u38 38) u96 96),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3372,Z6716,Z3372,Z3372⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4741 u14 14) u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1579 u63 63),(R (R (R Z5118 u84 84) u96 96) u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u108 Z2491 108),(R (R Z5598 u38 38) u96 96),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3632,(R (R Z7020 u52 52) u116 116),Z3632,Z3632⟩⟩,⟨⟨Z799,(R (R Z4838 u38 38) u76 76),Z799,Z799⟩,⟨Z1794,Z5229,Z1794,Z1794⟩,⟨(R Z2770 u125 125),Z5682,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3840,(R (R Z7409 u52 52) u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4182 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1088,(R Z4962 u14 14),Z1088,Z1088⟩,⟨(R Z2056 u38 38),(R Z5441 u96 96),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u57 Z3032 57),(R Z5814 u107 107),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4526 u38 38),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5037 u14 14),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2325,Z5529,Z2325,Z2325⟩,⟨Z3427,(R (R Z6777 u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z629,(R (R Z4760 u76 76) u84 84),Z629,Z629⟩,⟨(R u1 Z1672 1),(R (R Z5138 u38 38) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R (R Z5617 u96 96) u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3715,(R (R (R Z7093 u52 52) u74 74) u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4859 u76 76) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1855 108),(R Z5247 u38 38),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u126 Z2815 126),Z5703,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3877,Z7474,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4330,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z4980 u14 14) u38 38) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2077,(R Z5462 u38 38),Z2077,Z2077⟩,⟨(R u62 (R u57 Z3129 57) 62),Z5847,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4590 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1391,(R Z5063 u84 84),Z1391,Z1391⟩,⟨(R u126 Z2386 126),(R Z5551 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3515,Z6818,Z3515,Z3515⟩⟩,⟨⟨(R Z702 u94 94),(R Z4780 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1734 u38 38),(R (R Z5162 u84 84) u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z5636 u96 96),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3762,Z7194,Z3762,Z3762⟩⟩,⟨⟨(R Z913 u84 84),(R Z4885 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1919,(R Z5265 u38 38),Z1919,Z1919⟩,⟨(R u127 Z2862 127),(R Z5726 u38 38),(R u127 Z2862 127),(R u127 Z2862 127)⟩,⟨(R Z3982 u76 76),(R (R Z7586 u52 52) u116 116),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4430 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R Z4997 u14 14),Z1182,Z1182⟩,⟨Z2136,Z5488,Z2136,Z2136⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6191,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4680,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1490,(R Z5099 u84 84),Z1490,Z1490⟩,⟨Z2431,Z5574,Z2431,Z2431⟩,⟨Z3591,Z6903,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z740 71),(R Z4816 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1757,(R Z5190 u84 84),Z1757,Z1757⟩,⟨(R Z2662 u116 116),(R Z5659 u38 38),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3805,(R Z7249 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z973,(R (R (R Z4910 u14 14) u38 38) u84 84),Z973,Z973⟩,⟨Z1968,Z5286,Z1968,Z1968⟩,⟨Z2914,(R Z5748 u38 38),Z2914,Z2914⟩,⟨(R Z4030 u76 76),(R (R Z7710 u52 52) u116 116),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4130 u84 84),Z7820,(R u65 Z30 65)⟩,⟨Z1072,(R Z4934 u14 14),Z1072,Z1072⟩,⟨(R u71 Z2016 71),Z5424,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),Z5786,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z298,Z4482,Z298,Z298⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5019 u14 14),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 (R Z2289 u107 107) 108),(R Z5515 u96 96),(R u108 (R Z2289 u107 107) 108),(R u108 (R Z2289 u107 107) 108)⟩,⟨Z3380,Z6723,Z3380,Z3380⟩⟩,⟨⟨Z551,(R (R Z4746 u14 14) u76 76),Z551,Z551⟩,⟨(R u127 Z1597 127),(R (R Z5123 u84 84) u96 96),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2507,(R (R Z5602 u38 38) u96 96),Z2507,Z2507⟩,⟨Z3647,(R (R Z7043 u28 28) u74 74),Z3647,Z3647⟩⟩,⟨⟨(R Z808 u96 96),(R Z4845 u76 76),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1816 u107 107),Z5233,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2777 62),Z5687,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3859,(R (R Z7432 u52 52) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4212 u38 38),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R Z4967 u14 14),Z1103,Z1103⟩,⟨Z2061,Z5446,Z2061,Z2061⟩,⟨(R u121 Z3046 121),Z5820,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4532 u38 38),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1363 u28 28),(R Z5042 u14 14),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2342 u125 125),(R Z5535 u38 38),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3446,Z6788,Z3446,Z3446⟩⟩,⟨⟨Z641,(R (R Z4764 u76 76) u84 84),Z641,Z641⟩,⟨(R u65 Z1695 65),(R (R Z5142 u38 38) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,(R (R Z5621 u96 96) u107 107),Z2560,Z2560⟩,⟨Z3722,(R Z7107 u74 74),Z3722,Z3722⟩⟩,⟨⟨Z868,(R Z4864 u76 76),Z868,Z868⟩,⟨(R Z1867 u116 116),Z5251,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2825,(R Z5710 u38 38),Z2825,Z2825⟩,⟨(R Z3895 u76 76),(R Z7491 u28 28),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨Z162,Z4364,Z162,Z162⟩,⟨(R u7 Z1146 7),(R (R Z4984 u14 14) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2081,Z5468,Z2081,Z2081⟩,⟨(R u62 Z3182 62),Z5857,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4612 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5067 u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u126 Z2393 126),Z5559,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3527,Z6831,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z707 7),(R Z4801 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1741,(R Z5168 u84 84),Z1741,Z1741⟩,⟨Z2613,(R Z5641 u96 96),Z2613,Z2613⟩,⟨Z3776,(R (R Z7200 u52 52) u116 116),Z3776,Z3776⟩⟩,⟨⟨Z924,(R Z4890 u76 76),Z924,Z924⟩,⟨Z1923,Z5270,Z1923,Z1923⟩,⟨(R u127 Z2869 127),(R Z5730 u38 38),(R u127 Z2869 127),(R u127 Z2869 127)⟩,⟨(R Z3994 u76 76),(R (R Z7603 u52 52) u116 116),(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩,⟨⟨⟨Z247,(R Z4446 u96 96),Z247,Z247⟩,⟨Z1197,(R (R Z5002 u14 14) u38 38),Z1197,Z1197⟩,⟨(R Z2160 u44 44),Z5492,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3317,Z6305,Z3317,Z3317⟩⟩,⟨⟨Z455,Z4710,Z455,Z455⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5104 u38 38) u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u127 Z2443 127),Z5582,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3601,(R Z6907 u28 28),Z3601,Z3601⟩⟩,⟨⟨(R u71 Z748 71),(R Z4821 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1761,(R Z5211 u38 38),Z1761,Z1761⟩,⟨Z2719,Z5665,Z2719,Z2719⟩,⟨Z3823,Z7269,Z3823,Z3823⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R (R Z4915 u14 14) u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1973,Z5292,Z1973,Z1973⟩,⟨(R Z2928 u128 128),(R Z5757 u107 107),(R Z2928 u128 128),(R Z2928 u128 128)⟩,⟨(R Z4042 u76 76),(R (R Z7730 u52 52) u116 116),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4070 u14 14) u96 96),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u1 Z18 1)⟩,⟨Z1028,(R Z4923 u14 14),Z1028,Z1028⟩,⟨(R u7 Z1984 7),Z5300,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),Z5766,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z287,(R Z4456 u96 96),Z287,Z287⟩,⟨Z1205,(R (R Z5007 u14 14) u38 38),Z1205,Z1205⟩,⟨(R (R Z2187 u74 74) u122 122),Z5499,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3337,(R (R Z6443 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z503,(R (R (R Z4733 u14 14) u76 76) u84 84),Z503,Z503⟩,⟨(R (R Z1521 u14 14) u26 26),(R Z5109 u84 84),(R (R Z1521 u14 14) u26 26),(R (R Z1521 u14 14) u26 26)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5590 u96 96),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3614,(R (R Z6944 u52 52) u116 116),Z3614,Z3614⟩⟩,⟨⟨Z768,(R (R (R Z4827 u38 38) u76 76) u96 96),Z768,Z768⟩,⟨Z1767,Z5219,Z1767,Z1767⟩,⟨Z2749,(R Z5673 u107 107),Z2749,Z2749⟩,⟨Z3829,(R (R Z7281 u52 52) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4150 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R (R Z4955 u14 14) u38 38),Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R (R Z5432 u38 38) u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z5798 u107 107),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4502,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R (R Z5027 u14 14) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5522,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3390,(R (R (R Z6746 u52 52) u74 74) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z599,(R (R Z4753 u76 76) u84 84),Z599,Z599⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5129 u84 84) u107 107),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u57 Z2521 57),(R (R Z5608 u96 96) u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3691,(R Z7071 u74 74),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4851 u38 38) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1825,(R Z5239 u96 96),Z1825,Z1825⟩,⟨(R u126 Z2800 126),Z5694,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3864,(R Z7448 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4230,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R Z4972 u14 14),Z1118,Z1118⟩,⟨Z2070,Z5452,Z2070,Z2070⟩,⟨Z3071,Z5835,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z338 7),(R Z4546 u38 38),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1370,(R Z5051 u14 14),Z1370,Z1370⟩,⟨(R u62 Z2351 62),(R Z5542 u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3489,(R Z6796 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z650,(R (R Z4771 u76 76) u96 96),Z650,Z650⟩,⟨(R u65 Z1704 65),(R Z5149 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2584 u52 52),(R Z5628 u96 96),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3739,(R (R (R Z7165 u52 52) u74 74) u116 116),Z3739,Z3739⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4873 u76 76) u107 107),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1899,(R Z5258 u38 38),Z1899,Z1899⟩,⟨(R Z2851 u63 63),(R Z5715 u38 38),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3947,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4394,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1165 71),(R (R Z4989 u14 14) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),(R Z5477 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u62 Z3194 62) u64 64),Z5971,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z387,Z4654,Z387,Z387⟩,⟨Z1469,(R (R Z5089 u84 84) u96 96),Z1469,Z1469⟩,⟨Z2403,Z5566,Z2403,Z2403⟩,⟨Z3546,(R (R Z6867 u52 52) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z719 7),(R Z4808 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1750,(R Z5175 u84 84),Z1750,Z1750⟩,⟨Z2651,(R Z5650 u96 96),Z2651,Z2651⟩,⟨Z3784,Z7215,Z3784,Z3784⟩⟩,⟨⟨Z958,(R Z4899 u76 76),Z958,Z958⟩,⟨Z1956,Z5275,Z1956,Z1956⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z5736 u38 38),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,⟨(R (R Z4006 u38 38) u76 76),(R Z7633 u28 28),(R (R Z4006 u38 38) u76 76),(R (R Z4006 u38 38) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4075 u14 14),Z7769,(R u65 Z22 65)⟩,⟨Z1044,(R Z4927 u14 14),Z1044,Z1044⟩,⟨(R u7 Z1992 7),Z5307,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2944 57),Z5771,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z291,(R Z4469 u38 38),Z291,Z291⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5012 u14 14) u107 107),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R Z2210 u44 44),Z5504,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3352,(R (R Z6527 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4738 u14 14) u76 76) u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1556,(R (R Z5115 u84 84) u96 96),Z1556,Z1556⟩,⟨(R u108 Z2481 108),(R Z5594 u96 96),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3618,(R (R Z6990 u52 52) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4834 u76 76) u96 96),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1782,Z5225,Z1782,Z1782⟩,⟨(R Z2766 u125 125),(R Z5678 u107 107),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3835,(R (R Z7351 u52 52) u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4166 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1081,(R Z4959 u14 14),Z1081,Z1081⟩,⟨Z2050,(R Z5437 u96 96),Z2050,Z2050⟩,⟨(R u57 Z3020 57),(R Z5808 u107 107),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4522 u38 38),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z5032 u14 14),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2316,Z5526,Z2316,Z2316⟩,⟨Z3422,Z6757,Z3422,Z3422⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4757 u38 38) u76 76) u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5134 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u121 Z2542 121),(R Z5613 u96 96),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3710,(R (R (R Z7080 u52 52) u74 74) u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4855 u38 38) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1849 108),(R Z5243 u96 96),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u126 Z2809 126),Z5699,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3874,Z7468,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4320 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1126 u94 94),(R Z4976 u14 14),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2074,(R Z5458 u38 38),Z2074,Z2074⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z5841,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4564,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1384,(R Z5059 u84 84),Z1384,Z1384⟩,⟨(R u126 Z2380 126),Z5547,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3509,Z6811,Z3509,Z3509⟩⟩,⟨⟨Z687,(R Z4776 u76 76),Z687,Z687⟩,⟨Z1720,(R Z5154 u84 84),Z1720,Z1720⟩,⟨Z2596,(R Z5633 u96 96),Z2596,Z2596⟩,⟨Z3758,Z7188,Z3758,Z3758⟩⟩,⟨⟨(R u90 Z907 90),(R Z4880 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1905,(R Z5262 u38 38),Z1905,Z1905⟩,⟨(R u127 Z2856 127),(R (R Z5722 u38 38) u107 107),(R u127 Z2856 127),(R u127 Z2856 127)⟩,⟨(R (R Z3978 u76 76) u84 84),(R (R Z7576 u52 52) u116 116),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4425 u38 38) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),(R Z4994 u14 14),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z5484,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 Z3256 127),(R (R Z6023 u52 52) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4662,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1484,(R Z5096 u84 84),Z1484,Z1484⟩,⟨(R Z2426 u63 63),Z5570,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3575,(R (R Z6883 u52 52) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4813 u76 76) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1754,(R Z5185 u84 84),Z1754,Z1754⟩,⟨Z2658,(R Z5656 u38 38),Z2658,Z2658⟩,⟨Z3792,(R (R Z7236 u52 52) u116 116),Z3792,Z3792⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z4907 u14 14) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1963,(R Z5281 u107 107),Z1963,Z1963⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z5744 u38 38),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,⟨(R Z4022 u76 76),(R Z7688 u28 28),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4104 u14 14),(R (R Z7810 u52 52) u116 116),(R u65 Z27 65)⟩,⟨Z1058,(R Z4931 u14 14),Z1058,Z1058⟩,⟨(R u71 Z2010 71),Z5419,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2948 57),Z5777,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z295,Z4474,Z295,Z295⟩,⟨Z1235,(R Z5016 u14 14),Z1235,Z1235⟩,⟨(R u108 Z2280 108),(R Z5511 u96 96),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3373,Z6717,Z3373,Z3373⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4742 u14 14) u76 76) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u127 Z1592 127),(R (R Z5119 u84 84) u96 96),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u108 Z2493 108),(R (R (R Z5599 u38 38) u96 96) u107 107),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3641,(R (R Z7029 u52 52) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z4840 u76 76) u107 107),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1797,Z5230,Z1797,Z1797⟩,⟨(R Z2771 u125 125),Z5683,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3841,Z7412,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4202 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1098,(R Z4963 u14 14),Z1098,Z1098⟩,⟨Z2057,(R Z5443 u38 38),Z2057,Z2057⟩,⟨(R u57 Z3033 57),Z5817,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4527 u38 38),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1341,(R Z5038 u14 14),Z1341,Z1341⟩,⟨Z2332,Z5530,Z2332,Z2332⟩,⟨Z3434,Z6780,Z3434,Z3434⟩⟩,⟨⟨Z631,(R (R Z4761 u76 76) u84 84),Z631,Z631⟩,⟨(R u65 Z1689 65),(R (R (R Z5139 u38 38) u84 84) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2550 121),(R (R Z5618 u96 96) u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3716,(R Z7100 u74 74),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z854 65),(R Z4860 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1857,Z5248,Z1857,Z1857⟩,⟨(R u126 Z2816 126),Z5705,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3878,(R (R Z7481 u52 52) u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z141,Z4342,Z141,Z141⟩,⟨(R u7 Z1135 7),(R (R Z4981 u14 14) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2078,Z5465,Z2078,Z2078⟩,⟨(R u62 (R u57 Z3130 57) 62),Z5848,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4594 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1392,(R (R Z5064 u84 84) u107 107),Z1392,Z1392⟩,⟨(R u126 Z2388 126),(R Z5552 u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,Z6822,Z3519,Z3519⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4781 u76 76),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R Z1735 u38 38),(R (R Z5163 u84 84) u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z5638 u96 96),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3763,Z7195,Z3763,Z3763⟩⟩,⟨⟨Z917,(R Z4886 u76 76),Z917,Z917⟩,⟨Z1920,(R Z5266 u38 38),Z1920,Z1920⟩,⟨(R u127 Z2865 127),(R Z5727 u38 38),(R u127 Z2865 127),(R u127 Z2865 127)⟩,⟨(R Z3989 u76 76),(R Z7592 u28 28),(R Z3989 u76 76),(R Z3989 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4434 u96 96) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1189,(R Z4998 u14 14),Z1189,Z1189⟩,⟨Z2145,Z5489,Z2145,Z2145⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6203,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4682,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5100 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u127 Z2435 127),Z5575,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3593,Z6904,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z742 71),(R Z4818 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,Z5208,Z1758,Z1758⟩,⟨(R Z2663 u116 116),(R Z5660 u38 38),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3806,(R Z7252 u28 28),Z3806,Z3806⟩⟩,⟨⟨Z976,(R (R Z4911 u14 14) u84 84),Z976,Z976⟩,⟨Z1969,Z5288,Z1969,Z1969⟩,⟨Z2920,(R Z5750 u38 38),Z2920,Z2920⟩,⟨(R Z4034 u76 76),(R (R Z7716 u52 52) u116 116),(R Z4034 u76 76),(R Z4034 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4138 u84 84) u96 96),(R (R Z7825 u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z1073,(R Z4935 u14 14),Z1073,Z1073⟩,⟨(R u71 Z2018 71),Z5425,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),(R Z5789 u107 107),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4483,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5021 u14 14) u107 107),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),(R Z5516 u96 96),(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,⟨Z3382,(R (R Z6729 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z557,(R (R Z4747 u14 14) u76 76),Z557,Z557⟩,⟨(R u127 Z1598 127),(R (R Z5124 u84 84) u96 96),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u57 Z2509 57),(R (R Z5603 u38 38) u96 96),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3661,(R Z7046 u74 74),Z3661,Z3661⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z4846 u76 76),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1817 u107 107),(R Z5235 u96 96),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2781 62),Z5688,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3860,(R Z7434 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4214,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R (R Z4968 u14 14) u38 38),Z1108,Z1108⟩,⟨Z2062,Z5447,Z2062,Z2062⟩,⟨(R u121 Z3048 121),Z5826,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z334,(R Z4537 u38 38),Z334,Z334⟩,⟨(R Z1364 u28 28),(R Z5044 u14 14),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2344 u125 125),(R Z5536 u38 38),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3447,Z6790,Z3447,Z3447⟩⟩,⟨⟨Z644,(R (R Z4765 u76 76) u84 84),Z644,Z644⟩,⟨(R u65 Z1698 65),(R (R Z5144 u38 38) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2566,(R (R Z5622 u96 96) u107 107),Z2566,Z2566⟩,⟨Z3733,(R (R (R Z7126 u52 52) u74 74) u116 116),Z3733,Z3733⟩⟩,⟨⟨Z871,(R (R Z4868 u76 76) u107 107),Z871,Z871⟩,⟨Z1871,Z5252,Z1871,Z1871⟩,⟨Z2826,(R Z5711 u38 38),Z2826,Z2826⟩,⟨(R Z3899 u14 14),(R (R Z7499 u52 52) u116 116),(R Z3899 u14 14),(R Z3899 u14 14)⟩⟩⟩,⟨⟨⟨Z163,Z4374,Z163,Z163⟩,⟨(R u7 Z1149 7),(R (R Z4985 u14 14) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2082,Z5469,Z2082,Z2082⟩,⟨(R u62 Z3183 62),Z5858,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4634,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1447,(R Z5069 u84 84),Z1447,Z1447⟩,⟨(R u126 Z2394 126),Z5560,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3528,(R (R Z6837 u52 52) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4802 u38 38) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1743,(R Z5169 u84 84),Z1743,Z1743⟩,⟨Z2632,(R Z5644 u96 96),Z2632,Z2632⟩,⟨Z3778,Z7202,Z3778,Z3778⟩⟩,⟨⟨Z926,(R Z4891 u76 76),Z926,Z926⟩,⟨Z1951,Z5271,Z1951,Z1951⟩,⟨Z2874,(R Z5732 u38 38),Z2874,Z2874⟩,⟨(R (R Z3997 u76 76) u96 96),(R (R Z7616 u52 52) u116 116),(R (R Z3997 u76 76) u96 96),(R (R Z3997 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4448 u96 96),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1199,(R (R (R Z5003 u14 14) u38 38) u107 107),Z1199,Z1199⟩,⟨(R Z2162 u44 44),Z5494,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3319,Z6307,Z3319,Z3319⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4712,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R Z1499 u125 125),(R Z5105 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2449 u107 107),Z5584,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3609,Z6909,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z749 71),(R Z4822 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1762,Z5212,Z1762,Z1762⟩,⟨Z2735,Z5666,Z2735,Z2735⟩,⟨Z3825,(R (R Z7270 u52 52) u116 116),Z3825,Z3825⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R (R Z4917 u14 14) u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1974,Z5293,Z1974,Z1974⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z5759 u107 107),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,⟨(R (R Z4050 u14 14) u84 84),(R (R Z7732 u52 52) u116 116),(R (R Z4050 u14 14) u84 84),(R (R Z4050 u14 14) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4072 u14 14) u96 96),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u65 Z19 65)⟩,⟨Z1032,(R (R Z4924 u14 14) u96 96),Z1032,Z1032⟩,⟨(R u7 Z1986 7),Z5301,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),Z5768,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z288,(R Z4458 u96 96),Z288,Z288⟩,⟨Z1212,(R (R Z5008 u14 14) u38 38),Z1212,Z1212⟩,⟨Z2206,Z5500,Z2206,Z2206⟩,⟨Z3339,(R Z6495 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z514,(R (R Z4734 u14 14) u76 76),Z514,Z514⟩,⟨Z1553,(R Z5111 u84 84),Z1553,Z1553⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z5591 u96 96),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3615,(R (R Z6957 u52 52) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z775,(R (R Z4828 u76 76) u96 96),Z775,Z775⟩,⟨Z1770,Z5220,Z1770,Z1770⟩,⟨Z2757,(R Z5674 u107 107),Z2757,Z2757⟩,⟨Z3830,(R (R Z7285 u52 52) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4154 u84 84) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1078,(R Z4956 u14 14),Z1078,Z1078⟩,⟨Z2030,(R Z5433 u96 96),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z5802 u107 107),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4506,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R Z5029 u14 14),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,(R Z5523 u107 107),Z2295,Z2295⟩,⟨Z3412,Z6749,Z3412,Z3412⟩⟩,⟨⟨Z615,(R (R Z4754 u76 76) u84 84),Z615,Z615⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5130 u84 84),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u121 Z2535 121),(R Z5609 u96 96),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3696,(R (R Z7072 u28 28) u74 74),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4852 u38 38) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,(R Z5240 u96 96),Z1831,Z1831⟩,⟨(R u126 Z2803 126),Z5695,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3866,(R Z7450 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4238,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,(R Z4973 u14 14),Z1121,Z1121⟩,⟨Z2071,(R Z5454 u38 38),Z2071,Z2071⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z5838,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4548 u38 38),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1372,(R Z5052 u14 14),Z1372,Z1372⟩,⟨(R u62 Z2354 62),Z5543,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3498,(R (R Z6804 u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z651,(R Z4772 u76 76),Z651,Z651⟩,⟨Z1706,(R Z5150 u84 84),Z1706,Z1706⟩,⟨Z2585,(R Z5629 u96 96),Z2585,Z2585⟩,⟨Z3750,(R (R (R Z7170 u52 52) u74 74) u116 116),Z3750,Z3750⟩⟩,⟨⟨(R u90 Z895 90),(R Z4876 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1900,(R (R Z5259 u38 38) u107 107),Z1900,Z1900⟩,⟨Z2852,(R (R Z5717 u38 38) u107 107),Z2852,Z2852⟩,⟨(R (R Z3974 u14 14) u76 76),(R (R Z7559 u52 52) u116 116),(R (R Z3974 u14 14) u76 76),(R (R Z3974 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4396,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),(R (R Z4991 u14 14) u38 38),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),(R Z5478 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3207 126),Z5987,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4657,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1470,(R (R Z5091 u38 38) u84 84),Z1470,Z1470⟩,⟨Z2406,Z5567,Z2406,Z2406⟩,⟨Z3555,(R (R Z6872 u52 52) u116 116),Z3555,Z3555⟩⟩,⟨⟨(R u7 Z720 7),(R Z4809 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1751,(R Z5176 u84 84),Z1751,Z1751⟩,⟨Z2652,(R Z5653 u38 38),Z2652,Z2652⟩,⟨Z3786,Z7216,Z3786,Z3786⟩⟩,⟨⟨(R Z964 u84 84),(R Z4901 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1959,(R Z5277 u107 107),Z1959,Z1959⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z5739 u38 38),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,⟨(R Z4010 u76 76),(R (R Z7641 u52 52) u116 116),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4082 u14 14),(R (R Z7780 u52 52) u116 116),(R u65 Z23 65)⟩,⟨Z1046,(R (R Z4928 u14 14) u107 107),Z1046,Z1046⟩,⟨(R u7 Z1993 7),Z5308,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z5772,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z292,(R Z4470 u38 38),Z292,Z292⟩,⟨(R Z1232 u96 96),(R Z5013 u14 14),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2212 u44 44),Z5506,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3353,(R (R (R Z6561 u28 28) u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4739 u14 14) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1558,(R (R (R Z5116 u38 38) u84 84) u96 96),Z1558,Z1558⟩,⟨(R u108 Z2485 108),(R Z5595 u96 96),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3619,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4835 u76 76) u96 96),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1787,Z5227,Z1787,Z1787⟩,⟨(R Z2767 u125 125),Z5680,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3837,Z7370,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4170 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,(R Z4960 u14 14),Z1082,Z1082⟩,⟨(R Z2052 u38 38),(R Z5439 u96 96),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3021 57),(R Z5809 u107 107),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4524 u38 38),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),(R Z5034 u14 14),(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨Z2318,Z5527,Z2318,Z2318⟩,⟨Z3424,Z6761,Z3424,Z3424⟩⟩,⟨⟨Z626,(R (R Z4758 u76 76) u84 84),Z626,Z626⟩,⟨Z1659,(R Z5135 u84 84),Z1659,Z1659⟩,⟨(R u121 Z2544 121),(R Z5614 u96 96),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3712,(R Z7083 u74 74),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4856 u38 38) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1851,(R Z5244 u96 96),Z1851,Z1851⟩,⟨(R u126 Z2812 126),Z5700,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3875,Z7469,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4321,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u94 94),(R Z4977 u14 14),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2075,(R Z5460 u38 38),Z2075,Z2075⟩,⟨(R u108 Z3107 108),Z5844,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z361 71),Z4566,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1388,(R (R Z5060 u84 84) u96 96),Z1388,Z1388⟩,⟨(R u126 Z2382 126),Z5548,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3510,Z6815,Z3510,Z3510⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4777 u76 76),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1726,(R Z5155 u84 84),Z1726,Z1726⟩,⟨Z2605,(R Z5634 u96 96),Z2605,Z2605⟩,⟨Z3759,Z7191,Z3759,Z3759⟩⟩,⟨⟨(R u90 Z908 90),(R Z4883 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1911,(R Z5263 u38 38),Z1911,Z1911⟩,⟨(R u127 Z2859 127),(R (R Z5723 u38 38) u107 107),(R u127 Z2859 127),(R u127 Z2859 127)⟩,⟨(R (R Z3979 u76 76) u84 84),(R Z7578 u28 28),(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4426 u38 38) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),(R Z4995 u14 14),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z5485,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 Z3257 127),Z6175,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4666,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1485,(R Z5097 u84 84),Z1485,Z1485⟩,⟨Z2429,Z5572,Z2429,Z2429⟩,⟨Z3579,(R (R (R Z6899 u52 52) u74 74) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z736 71),(R Z4814 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1755,(R Z5187 u84 84),Z1755,Z1755⟩,⟨(R Z2660 u116 116),(R Z5657 u38 38),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3801,(R Z7238 u28 28),Z3801,Z3801⟩⟩,⟨⟨Z969,(R (R (R Z4908 u14 14) u84 84) u96 96),Z969,Z969⟩,⟨Z1965,(R Z5282 u107 107),Z1965,Z1965⟩,⟨Z2907,(R Z5745 u38 38),Z2907,Z2907⟩,⟨(R Z4024 u76 76),(R (R (R Z7695 u28 28) u52 52) u116 116),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4116 u14 14),(R (R Z7815 u52 52) u116 116),(R u65 Z28 65)⟩,⟨Z1067,(R Z4932 u14 14),Z1067,Z1067⟩,⟨(R u71 Z2012 71),(R Z5420 u38 38),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),Z5783,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z296,(R Z4478 u107 107),Z296,Z296⟩,⟨(R u57 Z1248 57),(R Z5017 u14 14),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2282 108),(R Z5513 u96 96),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3375,Z6719,Z3375,Z3375⟩⟩,⟨⟨Z547,(R (R Z4744 u14 14) u76 76),Z547,Z547⟩,⟨(R u127 Z1594 127),(R (R Z5120 u84 84) u96 96),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u108 Z2498 108),(R (R Z5600 u38 38) u96 96),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3642,(R (R Z7034 u52 52) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R Z806 u76 76),(R Z4842 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1813 u107 107),Z5231,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2772,Z5684,Z2772,Z2772⟩,⟨Z3854,(R Z7413 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4206,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1100,(R Z4964 u14 14),Z1100,Z1100⟩,⟨Z2058,Z5444,Z2058,Z2058⟩,⟨(R u57 Z3034 57),Z5818,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4528 u38 38),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1358,(R Z5039 u14 14),Z1358,Z1358⟩,⟨Z2334,(R Z5532 u38 38),Z2334,Z2334⟩,⟨Z3437,Z6782,Z3437,Z3437⟩⟩,⟨⟨Z632,(R (R Z4762 u76 76) u84 84),Z632,Z632⟩,⟨(R u65 Z1692 65),(R (R Z5140 u38 38) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),(R (R Z5619 u96 96) u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3718,(R Z7104 u74 74),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z856 65),(R Z4861 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1859 108),(R Z5249 u107 107),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z2818 126),(R (R Z5708 u38 38) u107 107),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3879,(R (R Z7486 u52 52) u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z160,Z4354,Z160,Z160⟩,⟨(R u7 Z1141 7),(R (R (R Z4982 u14 14) u96 96) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2079,Z5466,Z2079,Z2079⟩,⟨(R u62 (R u57 Z3131 57) 62),Z5850,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4602 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1393,(R Z5065 u84 84),Z1393,Z1393⟩,⟨(R u126 Z2390 126),(R Z5556 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3522,(R (R Z6827 u52 52) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z4782 u76 76),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1739,(R Z5165 u84 84),Z1739,Z1739⟩,⟨(R Z2611 u122 122),(R Z5639 u96 96),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3764,Z7197,Z3764,Z3764⟩⟩,⟨⟨Z919,(R Z4887 u76 76),Z919,Z919⟩,⟨Z1921,(R Z5268 u107 107),Z1921,Z1921⟩,⟨(R u127 Z2866 127),(R Z5728 u38 38),(R u127 Z2866 127),(R u127 Z2866 127)⟩,⟨(R Z3990 u76 76),(R Z7594 u28 28),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4438 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1193,(R Z4999 u14 14),Z1193,Z1193⟩,⟨(R Z2157 u44 44),Z5490,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z6225 u52 52) u116 116),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z436 u74 74),Z4684,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5102 u84 84) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u127 Z2437 127),Z5577,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3594,Z6905,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z745 71),(R Z4819 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1759,(R Z5209 u96 96),Z1759,Z1759⟩,⟨(R Z2664 u116 116),(R Z5661 u38 38),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3808,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3808,Z3808⟩⟩,⟨⟨Z982,(R (R Z4913 u14 14) u84 84),Z982,Z982⟩,⟨Z1971,Z5289,Z1971,Z1971⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z5754 u107 107),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,⟨(R Z4036 u76 76),(R (R Z7721 u52 52) u116 116),(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4140 u84 84) u96 96),(R (R Z7830 u52 52) u116 116),(R u65 Z32 65)⟩,⟨Z1074,(R Z4952 u14 14),Z1074,Z1074⟩,⟨(R u71 Z2019 71),Z5427,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),(R Z5792 u107 107),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4486,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5023 u14 14) u107 107),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),(R Z5518 u96 96),(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3384,(R Z6737 u74 74),Z3384,Z3384⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4748 u14 14) u76 76),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1600 u96 96),(R (R Z5125 u84 84) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u57 Z2512 57),(R (R Z5604 u38 38) u96 96),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3663,(R Z7050 u74 74),Z3663,Z3663⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4847 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1818,(R (R Z5236 u38 38) u96 96),Z1818,Z1818⟩,⟨(R u62 Z2783 62),Z5689,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3861,Z7437,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4218 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1109,(R Z4969 u14 14),Z1109,Z1109⟩,⟨Z2067,Z5448,Z2067,Z2067⟩,⟨(R u127 (R u121 Z3055 121) 127),Z5830,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4538 u38 38),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1366 u28 28),(R Z5045 u14 14),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2345 u125 125),(R Z5538 u38 38),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3469,(R (R Z6791 u52 52) u116 116),Z3469,Z3469⟩⟩,⟨⟨Z646,(R (R Z4766 u76 76) u84 84),Z646,Z646⟩,⟨(R u65 Z1700 65),(R (R Z5145 u38 38) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2570,(R (R Z5623 u96 96) u107 107),Z2570,Z2570⟩,⟨Z3735,(R (R (R (R Z7135 u28 28) u52 52) u74 74) u116 116),Z3735,Z3735⟩⟩,⟨⟨Z876,(R (R Z4869 u76 76) u107 107),Z876,Z876⟩,⟨Z1885,Z5254,Z1885,Z1885⟩,⟨Z2828,(R Z5712 u38 38),Z2828,Z2828⟩,⟨(R Z3903 u84 84),(R (R Z7510 u52 52) u116 116),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨Z164,Z4376,Z164,Z164⟩,⟨(R u71 Z1158 71),(R (R Z4986 u14 14) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z5470,Z2083,Z2083⟩,⟨(R u62 Z3191 62),Z5860,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4638,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1450,(R Z5070 u84 84),Z1450,Z1450⟩,⟨Z2396,Z5562,Z2396,Z2396⟩,⟨Z3530,(R (R (R Z6846 u28 28) u52 52) u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z713 7),(R Z4805 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1744,(R Z5172 u84 84),Z1744,Z1744⟩,⟨(R Z2634 u52 52),(R Z5645 u96 96),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3780,Z7203,Z3780,Z3780⟩⟩,⟨⟨Z928,(R Z4894 u76 76),Z928,Z928⟩,⟨Z1952,Z5272,Z1952,Z1952⟩,⟨Z2878,(R Z5733 u38 38),Z2878,Z2878⟩,⟨(R (R Z3998 u76 76) u96 96),(R (R Z7625 u52 52) u116 116),(R (R Z3998 u76 76) u96 96),(R (R Z3998 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z4450 u96 96),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1200,(R (R Z5004 u14 14) u38 38),Z1200,Z1200⟩,⟨(R u108 Z2163 108),Z5495,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3321,(R (R Z6341 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),Z4714,(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨(R u62 Z1504 62),(R (R Z5106 u84 84) u107 107),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2454,(R (R Z5587 u38 38) u96 96),Z2454,Z2454⟩,⟨Z3610,(R (R Z6915 u52 52) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z751 71),(R Z4823 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1763,Z5215,Z1763,Z1763⟩,⟨Z2740,Z5668,Z2740,Z2740⟩,⟨Z3826,Z7273,Z3826,Z3826⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z4918 u14 14) u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1975,Z5294,Z1975,Z1975⟩,⟨(R (R Z2930 u116 116) u128 128),Z5762,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩,⟨(R Z4061 u14 14),(R (R (R Z7739 u28 28) u52 52) u116 116),(R Z4061 u14 14),(R Z4061 u14 14)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31160 ok31160)
