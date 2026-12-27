import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s31358 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136351522422836) (lf 155653) (lf 155653)) (node (lf 128655344107691) (lf 9150666023434607001652) (lf 128655344107691) (lf 128655344107691)) (node (lf 7449731147) (lf 1130525563669954602) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 8560181067388035842110) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 131957099724906) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 119859250413626) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 6125057697579801018376) (lf 66526426882133) (lf 66526426882133)) (lf 3482023)) (node (node (lf 121506572181645) (lf 8486313014205142695976) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094124077) (lf 131955757547606) (lf 4094124077) (lf 4094124077)) (node (lf 7181492323) (lf 7305631306099873546252) (lf 7181492323) (lf 7181492323)) (lf 3244351)) (node (node (lf 10846928735012546469922) (lf 9150539918246993887276) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1630279) (lf 1130525562193559572) (lf 1630279) (lf 1630279)) (node (lf 61030076801099) (lf 7969885235038023893014) (lf 61030076801099) (lf 61030076801099)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 117660227125306) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577765) (lf 8633941017687197483062) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916691) (lf 1130534361105285182) (lf 14295916691) (lf 14295916691)) (node (lf 2040053) (lf 8781623065464292442182) (lf 2040053) (lf 2040053))) (node (node (lf 10182981059645553156100) (lf 8043555121041219354652) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 4228309015) (lf 8486457142587358347328) (lf 4228309015) (lf 4228309015)) (node (lf 136354006221012) (lf 7305703361494888349704) (lf 136354006221012) (lf 136354006221012)) (lf 3260687)) (node (node (lf 999903581619568790) (lf 117659019165736) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1432179320012849198) (lf 131957099724906) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 57731273252903) (lf 8191246158425383026700) (lf 57731273252903) (lf 57731273252903)) (lf 3391821)) (node (node (lf 22542605918217) (lf 7822239241346715402292) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047012361) (lf 1130493676758532122) (lf 7047012361) (lf 7047012361)) (node (lf 16175177963) (lf 8560172043696106668064) (lf 16175177963) (lf 16175177963)) (lf 3383707))) (node (node (node (lf 1122313) (lf 119860458373196) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 8486484158687564480566) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237781) (lf 1130534363252768862) (lf 121510599237781) (lf 121510599237781)) (lf 2039929)) (node (node (lf 1252047979033059346) (lf 8486322014807327686684) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1107989974220062870) (lf 136352327729216) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832853197) (lf 7969903241739952013320) (lf 14832853197) (lf 14832853197)) (lf 3178785)) (node (node (lf 2886000675) (lf 8633886968994110799916) (lf 2886000675) (lf 2886000675)) (node (lf 12953567408) (lf 1130522262853320712) (lf 12953567408) (lf 12953567408)) (node (lf 135805189808295) (lf 7010483405318030360596) (lf 135805189808295) (lf 135805189808295)) (lf 3162463)) (node (node (lf 57727649128457) (lf 8633941016587685855284) (lf 57727649128457) (lf 57727649128457)) (node (lf 12175256455500821782594) (lf 1130511269347491872) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 132507192090855) (lf 8560081975002093977638) (lf 132507192090855) (lf 132507192090855)) (lf 100066832859176))) (node (node (node (lf 112711552966797) (lf 128657222615126) (lf 112711552966797) (lf 112711552966797)) (node (lf 105564995944616) (lf 8043645209526441345082) (lf 105564995944616) (lf 105564995944616)) (node (lf 103367511432038939215151126) (lf 7969660047360073564168) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056379)) (node (node (lf 102814874558611) (lf 8633941003393546321948) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638710399003) (lf 9150593983432754987092) (lf 34638710399003) (lf 34638710399003)) (node (lf 123160269373654) (lf 7305577262904345001996) (lf 123160269373654) (lf 123160269373654)) (lf 3211569)) (node (node (lf 88253503491431971867082756) (lf 8855274919476792344620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8338874188302428700867) (lf 1130512367516958732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584161833) (lf 8560262109091584475156) (lf 7584161833) (lf 7584161833)) (lf 3359083)) (node (node (lf 1044931881915957384) (lf 9150539922645040398388) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 182524098150412) (lf 1130534359360454692) (lf 182524098150412) (lf 182524098150412)) (node (lf 132507192074417) (lf 7969885246033140170794) (lf 132507192074417) (lf 132507192074417)) (lf 117659287601196)))) (node (node (node (node (lf 548899) (lf 112162400469046) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 7527109351664846848054) (lf 26941055131685) (lf 26941055131685)) (node (lf 16175079629) (lf 1130511270421233712) (lf 16175079629) (lf 16175079629)) (node (lf 2007219) (lf 8781623061066245931070) (lf 2007219) (lf 2007219))) (node (node (lf 3422773267) (lf 1966192) (lf 3422773267) (lf 3422773267)) (node (lf 1482805) (lf 126456320278586) (lf 1482805) (lf 1482805)) (node (lf 6510288981) (lf 6272640657369000624136) (lf 6510288981) (lf 6510288981)) (lf 3211529)) (node (node (lf 990878240020267148) (lf 8633895973994342301736) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575901) (lf 126458467762266) (lf 4362575901) (lf 4362575901)) (node (lf 15772442819) (lf 7231862344203410636812) (lf 15772442819) (lf 15772442819)) (lf 3408193)) (node (node (lf 10847144912193109418018) (lf 8634058105779951190060) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12027736550504854511682) (lf 1130493676490096662) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13355992209000575549482) (lf 7010483408616565243930) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3449251))) (node (node (node (lf 2483200005) (lf 1523770) (lf 2483200005) (lf 2483200005)) (node (lf 1062946280693907596) (lf 8633995060882726027318) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569923) (lf 1103509465208782916) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 8781695136252470034526) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516339626117) (lf 9150359765465805717532) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307581975) (lf 116561118134336) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905947) (lf 7305766411889671651336) (lf 52232909905947) (lf 52232909905947)) (lf 3277077)) (node (node (lf 1297089471455658000) (lf 9150620980841263448104) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 12819325111) (lf 1130484879457419272) (lf 12819325111) (lf 12819325111)) (node (lf 131407277777123) (lf 5682272796012252938260) (lf 131407277777123) (lf 131407277777123)) (lf 3391829)) (node (node (lf 57727649128487) (lf 9150404814656219037748) (lf 57727649128487) (lf 57727649128487)) (node (lf 7047159817) (lf 1130507970409906202) (lf 7047159817) (lf 7047159817)) (node (lf 16175177901) (lf 6494001601647080685604) (lf 16175177901) (lf 16175177901)) (lf 100066027552796))) (node (node (node (lf 11275411588) (lf 1671244) (lf 11275411588) (lf 11275411588)) (node (lf 62125695672361) (lf 119858981978166) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002018649834406036) (lf 5682227753418909384712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 136905775456473)) (node (node (lf 117659959222418) (lf 7527109337371195686940) (lf 117659959222418) (lf 117659959222418)) (node (lf 8120623157) (lf 117661435084876) (lf 8120623157) (lf 8120623157)) (node (lf 15101304989) (lf 8781623031379431981064) (lf 15101304989) (lf 15101304989)) (lf 3178789)) (node (node (lf 15235063971) (lf 6863008545114027376684) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 1130534357481406472) (lf 1597507) (lf 1597507)) (node (lf 9076843046387410583718) (lf 7231871355800711905300) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408225)) (node (node (lf 128104447402149) (lf 7822338320538517733428) (lf 128104447402149) (lf 128104447402149)) (node (lf 129206375243971) (lf 1103509462792863776) (lf 129206375243971) (lf 129206375243971)) (node (lf 16108085482) (lf 7305793449980110340134) (lf 16108085482) (lf 16108085482)) (lf 117659019165736))) (node (node (node (lf 112161730035853) (lf 123159932829786) (lf 112161730035853) (lf 112161730035853)) (node (lf 131954281685160) (lf 8855301948771138011194) (lf 131954281685160) (lf 131954281685160)) (node (lf 122610110881943) (lf 5682272789415183171592) (lf 122610110881943) (lf 122610110881943)) (lf 2056413)) (node (node (lf 1286173) (lf 8634058096983858167836) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 131955623329876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 193520556769312) (lf 8559955859918876213260) (lf 193520556769312) (lf 193520556769312)) (lf 3424565)) (node (node (lf 99517145063557) (lf 7822284272944942678060) (lf 99517145063557) (lf 99517145063557)) (node (lf 630853) (lf 1130534357749841932) (lf 630853) (lf 630853)) (node (lf 8121098345) (lf 6272640665065582018582) (lf 8121098345) (lf 8121098345)) (lf 3162479)) (node (node (lf 32438747504683) (lf 9150548929844295155764) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980237) (lf 1130511269750145062) (lf 13758980237) (lf 13758980237)) (node (lf 16175177905) (lf 8781695107665167712298) (lf 16175177905) (lf 16175177905)) (lf 128654404042796)))) (node (node (node (node (lf 1597573) (lf 123157516910646) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 8486340043499488362550) (lf 24741897609229) (lf 24741897609229)) (node (lf 1966304) (lf 1130531061630828592) (lf 1966304) (lf 1966304)) (node (lf 2023603) (lf 8560181070686570725444) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 8043537106642709839900) (lf 12013707411) (lf 12013707411)) (node (lf 11363464594523139899412) (lf 136351925076026) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12691900407449987498068) (lf 7453232278088559411208) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3178765)) (node (node (lf 1564833) (lf 105564391079976) (lf 1564833) (lf 1564833)) (node (lf 1564735) (lf 136354072559706) (lf 1564735) (lf 1564735)) (node (lf 195720049868868) (lf 7969741114352389636108) (lf 195720049868868) (lf 195720049868868)) (lf 3227975)) (node (node (lf 127005875298467) (lf 8855491092258906521644) (lf 127005875298467) (lf 127005875298467)) (node (lf 126458200121538) (lf 1130507970141470742) (lf 126458200121538) (lf 126458200121538)) (node (lf 131407411962027) (lf 8781559990880253329434) (lf 131407411962027) (lf 131407411962027)) (lf 3219847))) (node (node (node (lf 11074084997) (lf 119859653066816) (lf 11074084997) (lf 11074084997)) (node (lf 3288719399) (lf 8043735279319965663286) (lf 3288719399) (lf 3288719399)) (node (lf 46734814781461) (lf 1130531063107223622) (lf 46734814781461) (lf 46734814781461)) (lf 7986667575)) (node (node (lf 954848892909928580) (lf 7822230220953321111580) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 100617327796375) (lf 9150566950839874437184) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844703002650) (lf 7453367386077380771848) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3277079)) (node (node (lf 12953329821) (lf 9150666016837537234984) (lf 12953329821) (lf 12953329821)) (node (lf 4362592305) (lf 1130493675550572552) (lf 4362592305) (lf 4362592305)) (node (lf 131407277777095) (lf 8191029990041315360788) (lf 131407277777095) (lf 131407277777095)) (lf 3539285)) (node (node (lf 3288670245) (lf 7896044232040197341236) (lf 3288670245) (lf 3288670245)) (node (lf 1477237858288304136) (lf 1130525562596212762) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 62129856929895) (lf 7969786163542802956324) (lf 62129856929895) (lf 62129856929895)) (lf 117658213859356))) (node (node (node (lf 11275411588) (lf 126458065109076) (lf 11275411588) (lf 11275411588)) (node (lf 91882494582086001678942224) (lf 8855491097756464660534) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232775721031) (lf 5682263782215928414216) (lf 52232775721031) (lf 52232775721031)) (lf 1121531563521933528)) (node (node (lf 50031738724379) (lf 8855274910680699322396) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362510377) (lf 128656551526476) (lf 4362510377) (lf 4362510377)) (node (lf 1826911) (lf 5682263784414951669772) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 12013887651) (lf 100067101294636) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 1130488178260787212) (lf 13356277955) (lf 13356277955)) (node (lf 7584161895) (lf 7969876226739257507860) (lf 7584161895) (lf 7584161895)) (lf 3514795)) (node (node (lf 97318121808009) (lf 8633995059783214399540) (lf 97318121808009) (lf 97318121808009)) (node (lf 128656552321218) (lf 1130496975964553252) (lf 128656552321218) (lf 128656552321218)) (node (lf 62129856913457) (lf 8560262118987189125158) (lf 62129856913457) (lf 62129856913457)) (lf 131952670539816))) (node (node (node (lf 647215) (lf 1785946) (lf 647215) (lf 647215)) (node (lf 3959873587) (lf 112162668904506) (lf 3959873587) (lf 3959873587)) (node (lf 8191327264458147414166) (lf 7969669054559328321544) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195139)) (node (node (lf 15944730714125) (lf 131951865233436) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 9150566962934502342742) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321377) (lf 7969669056758351577100) (lf 15101321377) (lf 15101321377)) (lf 3178809)) (node (node (lf 810740302977712260) (lf 8633941012189639344172) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 117111747289283) (lf 738671711003901972) (lf 117111747289283) (lf 117111747289283)) (node (lf 136904835915945) (lf 7010528442413815775254) (lf 136904835915945) (lf 136904835915945)) (lf 3408241)) (node (node (lf 10994520702001000833058) (lf 8855419039062914973748) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 15906480325) (lf 1130531060959739942) (lf 15906480325) (lf 15906480325)) (node (lf 974947) (lf 7969885249331675054128) (lf 974947) (lf 974947)) (lf 102266661453876)))) (node (node (node (node (lf 106663500726404) (lf 136351656640566) (lf 106663500726404) (lf 106663500726404)) (node (lf 97318390292645) (lf 7822284278442500816950) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 1130514569895690302) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 8781623064364780814404) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 7084324429206577840156) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 9150503900445091135552) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136904298930389) (lf 8781397851398063046664) (lf 136904298930389) (lf 136904298930389)) (lf 3293453)) (node (node (lf 1826971) (lf 8043735271623384268840) (lf 1826971) (lf 1826971)) (node (lf 34638576148527) (lf 9150666050922397696102) (lf 34638576148527) (lf 34638576148527)) (node (lf 195720049623076) (lf 8560081960708442816524) (lf 195720049623076) (lf 195720049623076)) (lf 3408201)) (node (node (lf 126456052375714) (lf 131952938975276) (lf 126456052375714) (lf 126456052375714)) (node (lf 7047012421) (lf 1130525562327777302) (lf 7047012421) (lf 7047012421)) (node (lf 9224444023324234498218) (lf 7305703374689027883040) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3441021))) (node (node (node (lf 13221601413) (lf 136352327729216) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 116560447045686) (lf 4228243499) (lf 4228243499)) (node (lf 1531270608053633044) (lf 1130531063375659082) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16577781975)) (node (node (lf 1237015) (lf 98966515908636) (lf 1237015) (lf 1237015)) (node (lf 855784546461073558) (lf 9150639008433912496192) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956933029609626) (lf 7453376393276635529224) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195163)) (node (node (lf 123158188531868) (lf 7084360466799689891884) (lf 123158188531868) (lf 123158188531868)) (node (lf 4362477601) (lf 1130507969201946632) (lf 4362477601) (lf 4362477601)) (node (lf 131407143526599) (lf 7305604288900155785236) (lf 131407143526599) (lf 131407143526599)) (lf 3359067)) (node (node (lf 7046766629) (lf 102266661453876) (lf 7046766629) (lf 7046766629)) (node (lf 58829040083011) (lf 1130494776672829472) (lf 58829040083011) (lf 58829040083011)) (node (lf 61030076833871) (lf 7969885242734605287460) (lf 61030076833871) (lf 61030076833871)) (lf 136349911810076))) (node (node (node (lf 9887797112474236461060) (lf 1736788) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 106114751766697) (lf 136351656640566) (lf 106114751766697) (lf 106114751766697)) (node (lf 65427317907527) (lf 7010429355525432049672) (lf 65427317907527) (lf 65427317907527)) (lf 1007707)) (node (node (lf 1270064576834273307) (lf 7822284264148849655836) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1405158271735988264) (lf 9150548947436481200212) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 123710025195735) (lf 6272559594774731063308) (lf 123710025195735) (lf 123710025195735)) (lf 3260715)) (node (node (lf 3020234789) (lf 7896044227642150830124) (lf 3020234789) (lf 3020234789)) (node (lf 13624729795) (lf 1130496974353940492) (lf 13624729795) (lf 13624729795)) (node (lf 7584161895) (lf 8191246162823429537812) (lf 7584161895) (lf 7584161895)) (lf 3457381)) (node (node (lf 792726454291169416) (lf 8043735278220454035508) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1679437) (lf 1130512369127571492) (lf 1679437) (lf 1679437)) (node (lf 202317723664432) (lf 7969849217236121141290) (lf 202317723664432) (lf 202317723664432)) (lf 102266124582956))) (node (node (node (lf 3288473613) (lf 136354475212896) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 8043744288718243676218) (lf 12550840499) (lf 12550840499)) (node (lf 9076798001593970114710) (lf 8559982879317617229832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260675)) (node (node (lf 86322065875085) (lf 8633850937998068514856) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126002723126591642) (lf 8634112172065223917654) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272225) (lf 7969687071156861091852) (lf 15101272225) (lf 15101272225)) (lf 3326265)) (node (node (lf 30239321546787) (lf 9150503889449974857772) (lf 30239321546787) (lf 30239321546787)) (node (lf 112163408068740) (lf 1130500273425743892) (lf 112163408068740) (lf 112163408068740)) (node (lf 136355080093864) (lf 8781505945485701529622) (lf 136355080093864) (lf 136355080093864)) (lf 3359091)) (node (node (lf 129205167038635) (lf 126455917625396) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886822541) (lf 1130511270018580522) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007667) (lf 7305793463174249873470) (lf 1007667) (lf 1007667)) (lf 119858847760436))))) (node (node (node (node (node (lf 286725) (lf 1474612) (lf 286725) (lf 286725)) (node (lf 1053944578930204834) (lf 131953475846196) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6375989319) (lf 1130531061228175402) (lf 6375989319) (lf 6375989319)) (node (lf 2056437) (lf 7969903271426765963326) (lf 2056437) (lf 2056437))) (node (node (lf 1543675923) (lf 136355146301546) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 8486511182484352008250) (lf 12282388627) (lf 12282388627)) (node (lf 6510288983) (lf 6493992579054663139336) (lf 6510288983) (lf 6510288983)) (lf 3514795)) (node (node (lf 720662262378037388) (lf 98967321215016) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4094124061) (lf 136353804124246) (lf 4094124061) (lf 4094124061)) (node (lf 15772475619) (lf 7453205258689818394636) (lf 15772475619) (lf 15772475619)) (lf 3277119)) (node (node (lf 10847144907794660253730) (lf 116559775957036) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 6912925767) (lf 1130534358286712852) (lf 6912925767) (lf 6912925767)) (node (lf 61030076801067) (lf 8191327228716233981974) (lf 61030076801067) (lf 61030076801067)) (lf 3375481))) (node (node (node (lf 4630585349) (lf 123157785346106) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577741) (lf 105565330604086) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698602707) (lf 1130512371275055172) (lf 14698602707) (lf 14698602707)) (node (lf 2007253) (lf 8781695123058330501190) (lf 2007253) (lf 2007253))) (node (node (lf 99516339626131) (lf 8486276978811053899804) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691307031) (lf 8634031095177303195712) (lf 3691307031) (lf 3691307031)) (node (lf 136354476007638) (lf 7969786148149640167432) (lf 136354476007638) (lf 136354476007638)) (lf 3293455)) (node (node (lf 1318945) (lf 8634058103580927934504) (lf 1318945) (lf 1318945)) (node (lf 106115691405495) (lf 136355146301546) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029808136231) (lf 8191327223218675843084) (lf 61029808136231) (lf 61029808136231)) (lf 3457357)) (node (node (lf 57727112241189) (lf 8043600170231632674868) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047159877) (lf 1130494776270176282) (lf 7047159877) (lf 7047159877)) (node (lf 15906726093) (lf 8191327234213792120864) (lf 15906726093) (lf 15906726093)) (lf 92369446043676))) (node (node (node (lf 2751537157) (lf 126457528238156) (lf 2751537157) (lf 2751537157)) (node (lf 1450033) (lf 8634058111277509328950) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 1130534363923857512) (lf 119311307415701) (lf 119311307415701)) (lf 8121147497)) (node (node (lf 12282159251) (lf 8633895967397272535068) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 9150539935839179931724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 8560199052099731406856) (lf 14832853149) (lf 14832853149)) (lf 3211553)) (node (node (lf 11208532131) (lf 8855247897879028072492) (lf 11208532131) (lf 11208532131)) (node (lf 12953567392) (lf 1130525561388253192) (lf 12953567392) (lf 12953567392)) (node (lf 9076870068535266394310) (lf 7453205263087864905748) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244383)) (node (node (lf 7046766601) (lf 8855301945472603127860) (lf 7046766601) (lf 7046766601)) (node (lf 12175328513094859710530) (lf 1130512368859136032) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 131957436268774) (lf 7453340380972290916390) (lf 131957436268774) (lf 131957436268774)) (lf 102265856147496))) (node (node (node (lf 94568470126724) (lf 131955757547606) (lf 94568470126724) (lf 94568470126724)) (node (lf 1080969475564863656) (lf 8265006138411358617658) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 119311441748167) (lf 8191020976244990836744) (lf 119311441748167) (lf 119311441748167)) (lf 1007677)) (node (node (lf 120409073885339) (lf 8855301932278463594524) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576115739) (lf 126458065109076) (lf 34638576115739) (lf 34638576115739)) (node (lf 1843297) (lf 7453151215494289850380) (lf 1843297) (lf 1843297)) (lf 3244337)) (node (node (lf 99517145063587) (lf 9150422824656682041388) (lf 99517145063587) (lf 99517145063587)) (node (lf 1613893) (lf 1130514566540247052) (lf 1613893) (lf 1613893)) (node (lf 991337) (lf 8560289130689348747284) (lf 991337) (lf 991337)) (lf 3391851)) (node (node (lf 1044931881915941000) (lf 116560312827956) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 13758980293) (lf 1130496976098770982) (lf 13758980293) (lf 13758980293)) (node (lf 16175194289) (lf 8560181056392919564330) (lf 16175194289) (lf 16175194289)) (lf 119858310889516)))) (node (node (node (node (lf 1161964990027153412) (lf 116560447045686) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 33538393350187) (lf 7822257256844736544822) (lf 33538393350187) (lf 33538393350187)) (node (lf 16107962572) (lf 1130512369932877872) (lf 16107962572) (lf 16107962572)) (node (lf 2056439) (lf 8560289153779092930622) (lf 2056439) (lf 2056439))) (node (node (lf 5570256915) (lf 2031736) (lf 5570256915) (lf 5570256915)) (node (lf 4094074917) (lf 128655343566906) (lf 4094074917) (lf 4094074917)) (node (lf 66526963769429) (lf 6494001586253917896712) (lf 66526963769429) (lf 66526963769429)) (lf 3227913)) (node (node (lf 990879889489035404) (lf 100066832859176) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4094074925) (lf 9150639022727563657306) (lf 4094074925) (lf 4094074925)) (node (lf 15772442787) (lf 7305649320498383061004) (lf 15772442787) (lf 15772442787)) (lf 3547567)) (node (node (lf 100616656707747) (lf 8855419034664868462636) (lf 100616656707747) (lf 100616656707747)) (node (lf 127008023044291) (lf 1130494776001740822) (lf 127008023044291) (lf 127008023044291)) (node (lf 13355992207350703931434) (lf 7969714100451206758426) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3473785))) (node (node (node (lf 4630814725) (lf 112163071557696) (lf 4630814725) (lf 4630814725)) (node (lf 1062944631225090188) (lf 9150503894947532996662) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569875) (lf 1130534361507938372) (lf 14698569875) (lf 14698569875)) (lf 8121147479)) (node (node (lf 117110136348821) (lf 94568469331996) (lf 117110136348821) (lf 117110136348821)) (node (lf 65425170161703) (lf 8043744292016778559552) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909840411) (lf 7969849198544423469064) (lf 52232909840411) (lf 52232909840411)) (lf 3162391)) (node (node (lf 10625756967207516209168) (lf 8855491090059883266088) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 105565935583414) (lf 1130485978969063432) (lf 105565935583414) (lf 105565935583414)) (node (lf 128108608643271) (lf 7305586274501646270484) (lf 128108608643271) (lf 128108608643271)) (lf 3424597)) (node (node (lf 2751782921) (lf 100067638165556) (lf 2751782921) (lf 2751782921)) (node (lf 1477237858288320580) (lf 1130511268944838682) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 15906480301) (lf 8560036937906308562980) (lf 15906480301) (lf 15906480301)) (lf 102265050841116))) (node (node (node (lf 1122436) (lf 117661971955796) (lf 1122436) (lf 1122436)) (node (lf 62126769446957) (lf 123157516910646) (lf 62126769446957) (lf 62126769446957)) (node (lf 9002984002601856041108) (lf 6124949611188743929864) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1121531563521933528)) (node (node (lf 1269787) (lf 7822257242551085383708) (lf 1269787) (lf 1269787)) (node (lf 4362526761) (lf 9150566957436944203852) (lf 4362526761) (lf 4362526761)) (node (lf 14832804045) (lf 8560289124092278980616) (lf 14832804045) (lf 14832804045)) (lf 3162407)) (node (node (lf 11476983971) (lf 7084369473998944649260) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 1103463281961631756) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266164902) (lf 7305676346494193844244) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440993)) (node (node (lf 97318121824393) (lf 7896125296833490157620) (lf 97318121824393) (lf 97318121824393)) (node (lf 129207314784459) (lf 1130531060557086752) (lf 129207314784459) (lf 129207314784459)) (node (lf 16108085478) (lf 7969876236634862157862) (lf 16108085478) (lf 16108085478)) (lf 119858042454056))) (node (node (node (lf 918828892453707908) (lf 128657491050586) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466419) (lf 105565599039546) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 5903633718300100444168) (lf 119311441649815) (lf 119311441649815)) (lf 1941725)) (node (node (lf 18143888236565) (lf 119857237147676) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178115550791936065562) (lf 136353669906516) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101321437) (lf 8781316788803793485836) (lf 15101321437) (lf 15101321437)) (lf 3473717)) (node (node (lf 99517413499013) (lf 7896071249239915102252) (lf 99517413499013) (lf 99517413499013)) (node (lf 696389) (lf 1130485979774369812) (lf 696389) (lf 696389)) (node (lf 8121032745) (lf 7453232285785140805654) (lf 8121032745) (lf 8121032745)) (lf 3285391)) (node (node (lf 58827026571307) (lf 117659824472116) (lf 58827026571307) (lf 58827026571307)) (node (lf 112713566560397) (lf 1130512369261789222) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145137) (lf 7969849220534656024624) (lf 16175145137) (lf 16175145137)) (lf 131952938975276)))) (node (node (node (node (lf 1335443) (lf 126456051843126) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 8633913996089433210934) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728595) (lf 1130534360165761072) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 8781541999571487998020) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 6641602571436743295004) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 7896125303430559924288) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509781) (lf 7969741112153366380552) (lf 123709622509781) (lf 123709622509781)) (lf 3195149)) (node (node (lf 1826977) (lf 7822338313941447966760) (lf 1826977) (lf 1826977)) (node (lf 35738356244535) (lf 126458870415456) (lf 35738356244535) (lf 35738356244535)) (node (lf 195720049868836) (lf 7969759128750899150860) (lf 195720049868836) (lf 195720049868836)) (lf 3260743)) (node (node (lf 100066833784994) (lf 9150638997438796218412) (lf 100066833784994) (lf 100066833784994)) (node (lf 15436792007) (lf 1130511268676403222) (lf 15436792007) (lf 15436792007)) (node (lf 131407411765419) (lf 8191327230915257237530) (lf 131407411765419) (lf 131407411765419)) (lf 3375485))) (node (node (node (lf 13221568645) (lf 126456722931776) (lf 13221568645) (lf 13221568645)) (node (lf 4228259887) (lf 8486457137089800208438) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522516036) (lf 1130534361642156102) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 16712130791)) (node (node (lf 954862087519248530) (lf 7896017197248293535772) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015642742935) (lf 119859653066816) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696388194831515674) (lf 7969876220142187741192) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293463)) (node (node (lf 15100813469) (lf 131952670539816) (lf 15100813469) (lf 15100813469)) (node (lf 4362592289) (lf 1130494775062216712) (lf 4362592289) (lf 4362592289)) (node (lf 131407277777063) (lf 8559964871516177481748) (lf 131407277777063) (lf 131407277777063)) (lf 3408215)) (node (node (lf 26940786647049) (lf 8043618184630142189620) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 1130531060154433562) (lf 1663051) (lf 1663051)) (node (lf 62129856929871) (lf 8560081973902582349860) (lf 62129856929871) (lf 62129856929871)) (lf 119857237147676))) (node (node (node (lf 1155085) (lf 128657088397396) (lf 1155085) (lf 1155085)) (node (lf 91882494649641645491191824) (lf 9150639002936354357302) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232775720983) (lf 6124985639985762959368) (lf 52232775720983) (lf 52232775720983)) (lf 136905574121688)) (node (node (lf 50031738707987) (lf 9150422815860589019164) (lf 50031738707987) (lf 50031738707987)) (node (lf 8120705077) (lf 136353133035596) (lf 8120705077) (lf 8120705077)) (node (lf 53332690034775) (lf 5903624713299868942348) (lf 53332690034775) (lf 53332690034775)) (lf 3162411)) (node (node (lf 15235113123) (lf 7084387488397454164012) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 1130491476795719692) (lf 13624713411) (lf 13624713411)) (node (lf 8121032807) (lf 8560172037099036901396) (lf 8121032807) (lf 8121032807)) (lf 3375461)) (node (node (lf 128104984289445) (lf 9150503893848021368884) (lf 128104984289445) (lf 128104984289445)) (node (lf 128657491853515) (lf 1130500274499485732) (lf 128657491853515) (lf 128657491853515)) (node (lf 202317723713640) (lf 7969786166841337839658) (lf 202317723713640) (lf 202317723713640)) (lf 136350717116456))) (node (node (node (lf 148439304618000) (lf 126458870415456) (lf 148439304618000) (lf 148439304618000)) (node (lf 3691405347) (lf 8634031091878768312378) (lf 3691405347) (lf 3691405347)) (node (lf 9076798002144061571222) (lf 8191029983444245594120) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3219847)) (node (node (lf 18143888187405) (lf 7084324435803647606824) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126004372998078634) (lf 119861129461846) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101305049) (lf 8559964867118130970636) (lf 15101305049) (lf 15101305049)) (lf 3227961)) (node (node (lf 810742502000967812) (lf 8855301941074556616748) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747289221) (lf 1130493676355878932) (lf 117111747289221) (lf 117111747289221)) (node (lf 136905372803241) (lf 7969786155846221561878) (lf 136905372803241) (lf 136905372803241)) (lf 3441009)) (node (node (lf 10994736874783114616866) (lf 9150566944242804670516) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 13758931085) (lf 1130534359494672422) (lf 13758931085) (lf 13758931085)) (node (lf 974931) (lf 8191327243009885143088) (lf 974931) (lf 974931)) (lf 105565196386356)))) (node (node (node (node (lf 1089541) (lf 1490998) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 7896071254737473241142) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430150867) (lf 1130522266477199422) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 8781695121958818873412) (lf 1859763) (lf 1859763))) (node (node (lf 46732801187861) (lf 7527046286976412385308) (lf 46732801187861) (lf 46732801187861)) (node (lf 134152566636692) (lf 112163071557696) (lf 134152566636692) (lf 134152566636692)) (node (lf 1117015867454570708) (lf 7231889363602151653384) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3162383)) (node (node (lf 1564823) (lf 8634031081983163662376) (lf 1564823) (lf 1564823)) (node (lf 11732417495893935570990) (lf 131956831289446) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1892455) (lf 7969849200743446724620) (lf 1892455) (lf 1892455)) (lf 3490121)) (node (node (lf 1384489) (lf 136350985551916) (lf 1384489) (lf 1384489)) (node (lf 4765294601) (lf 1130531059885998102) (lf 4765294601) (lf 4765294601)) (node (lf 9224444023324234301610) (lf 7969786161343779700768) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473789))) (node (node (node (lf 11074183301) (lf 1572928) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 8043744286519220420662) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522401300) (lf 1130534361910591562) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 16577781943)) (node (node (lf 152835740327954) (lf 6863008536317934354460) (lf 152835740327954) (lf 152835740327954)) (node (lf 1107989974220161190) (lf 128655746220096) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224362949183415074970) (lf 7969885227341442498568) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244315)) (node (node (lf 1335331) (lf 7527082324569524437036) (lf 1335331) (lf 1335331)) (node (lf 11806208975238779502624) (lf 1130511267736879112) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 127008828350631) (lf 7969687075554907602964) (lf 127008828350631) (lf 127008828350631)) (lf 3440987)) (node (node (lf 57727112224777) (lf 7527136372163099492404) (lf 57727112224777) (lf 57727112224777)) (node (lf 58829979623499) (lf 1130496975696117792) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503521126143666995278) (lf 8560262117887677497380) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 1277980))) (node (node (node (lf 9887797121270329483268) (lf 119861129461846) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 132503030833321) (lf 7527136375461634375738) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232641372183) (lf 7231790284410349322248) (lf 52232641372183) (lf 52232641372183)) (lf 1007675)) (node (node (lf 1270064576834265106) (lf 7896071240443822080028) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1405189058732671016) (lf 117661971955796) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 15101321435) (lf 6493920523659648335884) (lf 15101321435) (lf 15101321435)) (lf 3309867)) (node (node (lf 3557105701) (lf 8043618180232095678508) (lf 3557105701) (lf 3557105701)) (node (lf 14161600707) (lf 1130500272888872972) (lf 14161600707) (lf 14161600707)) (node (lf 8121032807) (lf 8560181044298291658772) (lf 8121032807) (lf 8121032807)) (lf 3506533)) (node (node (lf 1044931881915957412) (lf 8265096207105371308084) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 42336231399437) (lf 1130514568150859812) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192107241) (lf 7305793452179133595690) (lf 132507192107241) (lf 132507192107241)) (lf 105564659515436))) (node (node (node (lf 2214731785) (lf 1835104) (lf 2214731785) (lf 2214731785)) (node (lf 12148170915) (lf 117660227125306) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 6125039683181291503624) (lf 1777753) (lf 1777753)) (lf 3293443)) (node (node (lf 88521223348365) (lf 94569274638376) (lf 88521223348365) (lf 88521223348365)) (node (lf 9224227823600260169882) (lf 126458199326806) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1013431976714764448) (lf 6051252709085342334988) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3359035)) (node (node (lf 30239724216359) (lf 112161729380396) (lf 30239724216359) (lf 30239724216359)) (node (lf 116561454579844) (lf 1130507970007253012) (lf 116561454579844) (lf 116561454579844)) (node (lf 1117024664621465768) (lf 7305793441184017317910) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3391859)) (node (node (lf 129205167022243) (lf 8855491096656953032756) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854107422429315212) (lf 1130512369530224682) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 7969876249829001691198) (lf 811091) (lf 811091)) (lf 123157382692916))))) (node (node (node (node (node (lf 286739) (lf 102266795671606) (lf 286739) (lf 286739)) (node (lf 128655344099490) (lf 136351522422836) (lf 128655344099490) (lf 128655344099490)) (node (lf 7449731143) (lf 1130534359763107882) (lf 7449731143) (lf 7449731143)) (node (lf 2007267) (lf 8191327250706466537534) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 1917034) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 8855446063959214129210) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 7305649318299359805448) (lf 66526963769431) (lf 66526963769431)) (lf 3383707)) (node (node (lf 990879889489084564) (lf 6863008542915004121128) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362575925) (lf 8634112174264247173210) (lf 4362575925) (lf 4362575925)) (node (lf 15504007363) (lf 7969714092754625363980) (lf 15504007363) (lf 15504007363)) (lf 3309887)) (node (node (lf 10847144912192706764834) (lf 8043744281021662281772) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 56630687883331) (lf 1130488178931875862) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076604459) (lf 8560262110191096102934) (lf 61030076604459) (lf 61030076604459)) (lf 3408249))) (node (node (node (lf 1409392645) (lf 128655343566906) (lf 1409392645) (lf 1409392645)) (node (lf 792728653582860428) (lf 7822338321638029361206) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134467) (lf 1130514570298343492) (lf 14430134467) (lf 14430134467)) (node (lf 2007221) (lf 8560289160376162697290) (lf 2007221) (lf 2007221))) (node (node (lf 117108525670547) (lf 8633850931400998748188) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307680295) (lf 8855392024062220468288) (lf 34638307680295) (lf 34638307680295)) (node (lf 136354476007636) (lf 8560081958509419560968) (lf 136354476007636) (lf 136354476007636)) (lf 3195157)) (node (node (lf 53330676293661) (lf 9150566937645734903848) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575611) (lf 136355548954736) (lf 12953575611) (lf 12953575611)) (node (lf 108203214782563847118798918) (lf 8560262104693537964044) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490125)) (node (node (lf 3288670247) (lf 8633895980591412068404) (lf 3288670247) (lf 3288670247)) (node (lf 5973254153) (lf 1130496975293464602) (lf 5973254153) (lf 5973254153)) (node (lf 15906726061) (lf 8560262115688654241824) (lf 15906726061) (lf 15906726061)) (lf 94568469331996))) (node (node (node (lf 2751602697) (lf 131955086458956) (lf 2751602697) (lf 2751602697)) (node (lf 35737416622121) (lf 8855419040162426601526) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330671253) (lf 5460866824533992112136) (lf 121510330671253) (lf 121510330671253)) (lf 8121032793)) (node (node (lf 118209782145171) (lf 100066027552796) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362526773) (lf 116561923440716) (lf 4362526773) (lf 4362526773)) (node (lf 15101305045) (lf 8191327221019652587528) (lf 15101305045) (lf 15101305045)) (lf 3244321)) (node (node (lf 11476967587) (lf 9150395803058917769260) (lf 11476967587) (lf 11476967587)) (node (lf 106115624206496) (lf 1103509461182251016) (lf 106115624206496) (lf 106115624206496)) (node (lf 9076870068535266394278) (lf 7969714097152671875092) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277151)) (node (node (lf 97318121824421) (lf 9150449850652492824628) (lf 97318121824421) (lf 97318121824421)) (node (lf 12175328519692063694914) (lf 1130514567882424352) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 131957436268774) (lf 7969849215037097885734) (lf 131957436268774) (lf 131957436268774)) (lf 105564391079976))) (node (node (node (lf 112160656171140) (lf 136353804124246) (lf 112160656171140) (lf 112160656171140)) (node (lf 131953275011240) (lf 8486367067296275890234) (lf 131953275011240) (lf 131953275011240)) (node (lf 119311441748119) (lf 8559955857719852957704) (lf 119311441748119) (lf 119311441748119)) (lf 25502367804)) (node (node (lf 14698373275) (lf 105563585773596) (lf 14698373275) (lf 14698373275)) (node (lf 34638576050203) (lf 9150639019429028773972) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556818520) (lf 7969660049559096819724) (lf 193520556818520) (lf 193520556818520)) (lf 3260721)) (node (node (lf 99517413499043) (lf 102266124582956) (lf 99517413499043) (lf 99517413499043)) (node (lf 5704818755) (lf 1130525561656688652) (lf 5704818755) (lf 5704818755)) (node (lf 8121032745) (lf 7305604289999667413014) (lf 8121032745) (lf 8121032745)) (lf 3441003)) (node (node (lf 1400875) (lf 8043744285419708792884) (lf 1400875) (lf 1400875)) (node (lf 14832738507) (lf 1130500274633703462) (lf 14832738507) (lf 14832738507)) (node (lf 16175177961) (lf 8560262121186212380714) (lf 16175177961) (lf 16175177961)) (lf 123156845821996)))) (node (node (node (node (lf 1204357) (lf 117659958689846) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 7896044233139708969014) (lf 26941055131661) (lf 26941055131661)) (node (lf 1835212) (lf 1130514568956166192) (lf 1835212) (lf 1835212)) (node (lf 2023651) (lf 8781695118660283990078) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 6346436651858344083484) (lf 10134659219) (lf 10134659219)) (node (lf 4094074901) (lf 9150666026733141884986) (lf 4094074901) (lf 4094074901)) (node (lf 8120901717) (lf 7231871349203642138632) (lf 8120901717) (lf 8120901717)) (lf 3260681)) (node (node (lf 1319067) (lf 7822257249148155150376) (lf 1319067) (lf 1319067)) (node (lf 4094074909) (lf 128657491050586) (lf 4094074909) (lf 4094074909)) (node (lf 1053968771877191842) (lf 7969732107153134878732) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3162439)) (node (node (lf 127004935774371) (lf 9150566939844758159404) (lf 127004935774371) (lf 127004935774371)) (node (lf 14362927298) (lf 1130496975025029142) (lf 14362927298) (lf 14362927298)) (node (lf 131407546245323) (lf 7969849208440028119066) (lf 131407546245323) (lf 131407546245323)) (lf 3506553))) (node (node (node (lf 9463472261) (lf 116561118134336) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693858444) (lf 112162400469046) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8043744303020015894674) (lf 1130514570432561222) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121147447)) (node (node (lf 117110136283269) (lf 6862999529118679597084) (lf 117110136283269) (lf 117110136283269)) (node (lf 65425170161687) (lf 117660629778496) (lf 65425170161687) (lf 65425170161687)) (node (lf 50033349713947) (lf 8560145008904202862600) (lf 50033349713947) (lf 50033349713947)) (lf 3211543)) (node (node (lf 1297089473536073744) (lf 9150638995239772962856) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 1581121) (lf 1130488177992351752) (lf 1581121) (lf 1581121)) (node (lf 128108608643239) (lf 7453160227091591118868) (lf 128108608643239) (lf 128108608643239)) (lf 3473749)) (node (node (lf 7046766631) (lf 7084387492795500675124) (lf 7046766631) (lf 7046766631)) (node (lf 1477237857080344584) (lf 1130512368456482842) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 1080994218401956012) (lf 7969759141945038684196) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 105563585773596))) (node (node (node (lf 11275411588) (lf 119860995244116) (lf 11275411588) (lf 11275411588)) (node (lf 62126769446953) (lf 8634112154473037873206) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002017000365523092) (lf 7231754255613330292744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905708437736)) (node (node (lf 32437539397651) (lf 8043618171436002656284) (lf 32437539397651) (lf 32437539397651)) (node (lf 8120705079) (lf 119860458373196) (lf 8120705079) (lf 8120705079)) (node (lf 14832803997) (lf 8781695088973470040072) (lf 14832803997) (lf 14832803997)) (lf 3227943)) (node (node (lf 12013854883) (lf 7822239236948668891180) (lf 12013854883) (lf 12013854883)) (node (lf 5033730115) (lf 1130484879725854732) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 7231916391796985692180) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473761)) (node (node (lf 128104984289447) (lf 8265060178308352278580) (lf 128104984289447) (lf 128104984289447)) (node (lf 129207314768067) (lf 1130534359092019232) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040935654) (lf 8560172046994641551398) (lf 16040935654) (lf 16040935654)) (lf 126455112319016))) (node (node (node (lf 385041) (lf 131956025983066) (lf 385041) (lf 385041)) (node (lf 3691421747) (lf 7822338323837052616762) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 6124994647185017716744) (lf 135804250415255) (lf 135804250415255)) (lf 137455329968348)) (node (node (lf 18143888236557) (lf 126454307012636) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276715) (lf 8634058128869695373398) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321433) (lf 5903633720499123699724) (lf 15101321433) (lf 15101321433)) (lf 3506485)) (node (node (lf 810742502202319010) (lf 8043645201829859950636) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5704884293) (lf 1130488178797658132) (lf 5704884293) (lf 5704884293)) (node (lf 136905372803303) (lf 7969741119849947774998) (lf 136905372803303) (lf 136905372803303)) (lf 3309935)) (node (node (lf 58827831877675) (lf 8265123228703135580212) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871693) (lf 1130514568285077542) (lf 130305886871693) (lf 130305886871693)) (node (lf 1085498367919587504) (lf 7305793455477668479024) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 136350985551916)))) (node (node (node (node (lf 1597587) (lf 128655075131446) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 102266795671606) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1130511271360757822) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 8560199085085080240196) (lf 2056403) (lf 2056403))) (node (node (lf 12013723795) (lf 6715389547731715719196) (lf 12013723795) (lf 12013723795)) (node (lf 134152566751396) (lf 8043699256020504772672) (lf 134152566751396) (lf 134152566751396)) (node (lf 136903762043093) (lf 8191102041038283653128) (lf 136903762043093) (lf 136903762043093)) (lf 3244301)) (node (node (lf 1269911) (lf 112161460944936) (lf 1269911) (lf 1269911)) (node (lf 35738356244527) (lf 136354475212896) (lf 35738356244527) (lf 35738356244527)) (node (lf 1603338648525766692) (lf 8560054939110678544396) (lf 1603338648525766692) (lf 1603338648525766692)) (lf 3293511)) (node (node (lf 126455112851618) (lf 128654404042796) (lf 126455112851618) (lf 126455112851618)) (node (lf 126458200121538) (lf 1130512368188047382) (lf 126458200121538) (lf 126458200121538)) (node (lf 129207851638955) (lf 8560262112390119358490) (lf 129207851638955) (lf 129207851638955)) (lf 3391869))) (node (node (node (lf 10000375941) (lf 128655746220096) (lf 10000375941) (lf 10000375941)) (node (lf 7449485359) (lf 8634031089679745056822) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522515988) (lf 1130522267282505802) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 16712130775)) (node (node (lf 954862087049461892) (lf 8633886960198017777692) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505322663) (lf 8634112159970596012096) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956933029675210) (lf 8560172030501967134728) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326231)) (node (node (lf 15101075617) (lf 6715425585324827770924) (lf 15101075617) (lf 15101075617)) (node (lf 35738356162593) (lf 1130496974085505032) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805324288167) (lf 6125012668180596998164) (lf 135805324288167) (lf 135805324288167)) (lf 3490135)) (node (node (lf 57727649128485) (lf 8633913994989921583156) (lf 57727649128485) (lf 57727649128485)) (node (lf 50033081294923) (lf 1130534358689366042) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856929839) (lf 7305793448880598712356) (lf 62129856929839) (lf 62129856929839)) (lf 128653330300956))) (node (node (node (lf 42334217805837) (lf 131955623329876) (lf 42334217805837) (lf 42334217805837)) (node (lf 91882494649641645491159056) (lf 128655075131446) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 48934106488855) (lf 6272559592575707807752) (lf 48934106488855) (lf 48934106488855)) (lf 2056315)) (node (node (lf 1270046982634954770) (lf 102265050841116) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 8120606761) (lf 8043744303011894837332) (lf 8120606761) (lf 8120606761)) (node (lf 1576312652513886286) (lf 6051198665889813790732) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3195179)) (node (node (lf 1351717) (lf 7527109346167288709164) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 1130493675819008012) (lf 14161584323) (lf 14161584323)) (node (lf 860263) (lf 7453376399873705295892) (lf 860263) (lf 860263)) (lf 3391845)) (node (node (lf 128104447385737) (lf 112162266251316) (lf 128104447385737) (lf 128104447385737)) (node (lf 1053962173263995074) (lf 1130507971080994852) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1657386792662138928) (lf 8560081977201117233194) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1376296))) (node (node (node (lf 1140957193) (lf 128657893703776) (lf 1140957193) (lf 1140957193)) (node (lf 3691405331) (lf 9150539925943575281722) (lf 3691405331) (lf 3691405331)) (node (lf 9076770979996205891734) (lf 8559964864919107715080) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227907)) (node (node (lf 10478020867438799962132) (lf 8043555127638289121320) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1126004372998078618) (lf 9150593984532266614870) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709890961569) (lf 6125012663782550487052) (lf 123709890961569) (lf 123709890961569)) (lf 3277113)) (node (node (lf 810742502202318980) (lf 9150449846254446313516) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 116561924366530) (lf 1130494775867523092) (lf 116561924366530) (lf 116561924366530)) (node (lf 136355549880550) (lf 7453340372176197894166) (lf 136355549880550) (lf 136355549880550)) (lf 3457393)) (node (node (lf 10994736881380318609451) (lf 119858847760436) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 15906480269) (lf 1130500274902138922) (lf 15906480269) (lf 15906480269)) (node (lf 1007715) (lf 8560262124484747264048) (lf 1007715) (lf 1007715)) (lf 116560312827956)))) (node (node (node (node (lf 872488965) (lf 105565599039546) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 8043645207327418089526) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 1130525565012131902) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 8560199086184591867974) (lf 1728691) (lf 1728691))) (node (node (lf 10182836931262867980292) (lf 7822194192156302082076) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1499191) (lf 7896161332227578953792) (lf 1499191) (lf 1499191)) (node (lf 123159866687700) (lf 7305676339897124077576) (lf 123159866687700) (lf 123159866687700)) (lf 3211535)) (node (node (lf 1826967) (lf 116559507521576) (lf 1826967) (lf 1826967)) (node (lf 1432179870104240174) (lf 136354877866086) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 61029942616135) (lf 7305793435686459179020) (lf 61029942616135) (lf 61029942616135)) (lf 3195211)) (node (node (lf 26940786663461) (lf 7084369478396991160372) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047159879) (lf 1130534358420930582) (lf 7047159879) (lf 7047159879)) (node (lf 9224435015574619766954) (lf 7969849211738563002400) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3506557))) (node (node (node (lf 13221666949) (lf 116561923440716) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 8634040096878999814198) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530389) (lf 1044953869060997208) (lf 119311307530389) (lf 119311307530389)) (lf 16577650871)) (node (node (lf 152837887811602) (lf 7084369465202851627036) (lf 152837887811602) (lf 152837887811602)) (node (lf 1107989974220161174) (lf 9150666030031676768320) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101305051) (lf 8560181037701221892104) (lf 15101305051) (lf 15101305051)) (lf 3277083)) (node (node (lf 2617548835) (lf 7822230229749414133804) (lf 2617548835) (lf 2617548835)) (node (lf 106115691323553) (lf 1130512367248523272) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726941351) (lf 8191048004439824875540) (lf 135805726941351) (lf 135805726941351)) (lf 3473755)) (node (node (lf 3288670217) (lf 7822284277342989189172) (lf 3288670217) (lf 3288670217)) (node (lf 58829979639883) (lf 1130500274231050272) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503521126143398363182) (lf 7010528451209908797478) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 94569274638376))) (node (node (node (lf 95118293049477) (lf 123159664394326) (lf 95118293049477) (lf 95118293049477)) (node (lf 132504104607917) (lf 7822284280641524072506) (lf 132504104607917) (lf 132504104607917)) (node (lf 65427317907479) (lf 7305577260705321746440) (lf 65427317907479) (lf 65427317907479)) (lf 2056427)) (node (node (lf 12550643867) (lf 8043645193033766928412) (lf 12550643867) (lf 12550643867)) (node (lf 1405189058732654632) (lf 9150566961834990714964) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 15101321431) (lf 7010429357724455305228) (lf 15101321431) (lf 15101321431)) (lf 3522861)) (node (node (lf 29140078338053) (lf 8486340038001930223660) (lf 29140078338053) (lf 29140078338053)) (node (lf 15235342531) (lf 1130507969470382092) (lf 15235342531) (lf 15235342531)) (node (lf 8121098345) (lf 7969903248337021779988) (lf 8121098345) (lf 8121098345)) (lf 3539301)) (node (node (lf 8560081976655523119240) (lf 8486457135990288580660) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 182524098199620) (lf 1130525563267301412) (lf 182524098199620) (lf 182524098199620)) (node (lf 16175194349) (lf 7969876238833885413418) (lf 16175194349) (lf 16175194349)) (lf 112161729380396))) (node (node (node (lf 3288473609) (lf 128658296356966) (lf 3288473609) (lf 3288473609)) (node (lf 12148170899) (lf 8634058113476532584506) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 7305631303900850290696) (lf 53332287348821) (lf 53332287348821)) (lf 3318163)) (node (node (lf 121506840682645) (lf 7822230227550390878248) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362575931) (lf 9150639020528540401750) (lf 4362575931) (lf 4362575931)) (node (lf 843875) (lf 6125039685380314759180) (lf 843875) (lf 843875)) (lf 3473723)) (node (node (lf 56628540153895) (lf 7896161321232462676012) (lf 56628540153895) (lf 56628540153895)) (node (lf 954875284410613892) (lf 1130512368053829652) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136355549880488) (lf 7969876227838769135638) (lf 136355549880488) (lf 136355549880488)) (lf 3424627)) (node (node (lf 102266125508770) (lf 9150639001836842729524) (lf 102266125508770) (lf 102266125508770)) (node (lf 5302214727) (lf 1130514568553513002) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 8560172060188781084734) (lf 811059) (lf 811059)) (lf 128654940913716))))) (node (node (node (node (node (lf 548883) (lf 105565330604086) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 7084387493895012302902) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1130507971886301232) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 8560262132181328658494) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 136355548954736) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 8634112156672061128762) (lf 12550824083) (lf 12550824083)) (node (lf 8120901719) (lf 8560027915313891016712) (lf 8120901719) (lf 8120901719)) (lf 3178761)) (node (node (lf 990879889489084556) (lf 7084369471799921393704) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362575917) (lf 8855473103149164445786) (lf 4362575917) (lf 4362575917)) (node (lf 15504007331) (lf 8560009903114404757516) (lf 15504007331) (lf 15504007331)) (lf 3350935)) (node (node (lf 10847144912193109426215) (lf 117659287601196) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 56630687948871) (lf 1130491477466808342) (lf 56630687948871) (lf 56630687948871)) (node (lf 58830516477995) (lf 6125039693076896153626) (lf 58830516477995) (lf 58830516477995)) (lf 3424633))) (node (node (node (lf 2483134469) (lf 136351925076026) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693907620) (lf 8043699250522946633782) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134419) (lf 1130525565414785092) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 8560289168072744091736) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283283) (lf 8855211860285916020764) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307680279) (lf 9150539929242110165056) (lf 34638307680279) (lf 34638307680279)) (node (lf 1794139) (lf 7231979435594699227144) (lf 1794139) (lf 1794139)) (lf 3227925)) (node (node (lf 1297071879269613584) (lf 119858042454056) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 12953575607) (lf 1130480481410842632) (lf 12953575607) (lf 12953575607)) (node (lf 108203214755541699262988326) (lf 8560289126291302236172) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375445)) (node (node (lf 26940786663433) (lf 8855256909476329340980) (lf 26940786663433) (lf 26940786663433)) (node (lf 7046995977) (lf 1130500273828397082) (lf 7046995977) (lf 7046995977)) (node (lf 16175177933) (lf 8560289137286418513952) (lf 16175177933) (lf 16175177933)) (lf 98966515908636))) (node (node (node (lf 1188972292932182020) (lf 136353133035596) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 35737416605737) (lf 9150566945342316298294) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406084) (lf 5534653800828964536328) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1693419988264484952)) (node (node (lf 14429905047) (lf 7084387479601361141788) (lf 14429905047) (lf 14429905047)) (node (lf 3691421737) (lf 8043744298613848326220) (lf 3691421737) (lf 3691421737)) (node (lf 15101305037) (lf 8560262102494514708488) (lf 15101305037) (lf 15101305037)) (lf 3277089)) (node (node (lf 12013838499) (lf 98967589650476) (lf 12013838499) (lf 12013838499)) (node (lf 12953452704) (lf 1130531058946473992) (lf 12953452704) (lf 12953452704)) (node (lf 8781695141208057757862) (lf 6493992585651732906004) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3318163)) (node (node (lf 92919941079177) (lf 105565196386356) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410282221763) (lf 1130525562998865952) (lf 120410282221763) (lf 120410282221763)) (node (lf 131957436268774) (lf 8781505954281794551846) (lf 131957436268774) (lf 131957436268774)) (lf 116559507521576))) (node (node (node (lf 112161729912964) (lf 1753174) (lf 112161729912964) (lf 112161729912964)) (node (lf 131954281685164) (lf 8633941019886220738618) (lf 131954281685164) (lf 131954281685164)) (node (lf 122610110881991) (lf 8781316786604770230280) (lf 122610110881991) (lf 122610110881991)) (lf 2056429)) (node (node (lf 981886983818403986) (lf 8486484144393913319452) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 94905178124558541550665770) (lf 128657088397396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1585320401457315872) (lf 8191020978444014092300) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3309873)) (node (node (lf 99517413531813) (lf 7527136367765052981292) (lf 99517413531813) (lf 99517413531813)) (node (lf 5704884293) (lf 1130531059214909452) (lf 5704884293) (lf 5704884293)) (node (lf 860201) (lf 7969687076654419230742) (lf 860201) (lf 860201)) (lf 3457387)) (node (node (lf 25841543503907) (lf 8634040095779488186420) (lf 25841543503907) (lf 25841543503907)) (node (lf 15906480331) (lf 1130507971215212582) (lf 15906480331) (lf 15906480331)) (node (lf 132507057856689) (lf 8560289142783976652842) (lf 132507057856689) (lf 132507057856689)) (lf 126455380754476)))) (node (node (node (node (lf 1335429) (lf 119858981978166) (lf 1335429) (lf 1335429)) (node (lf 33538124898341) (lf 8043618185729653817398) (lf 33538124898341) (lf 33538124898341)) (node (lf 1966284) (lf 1130525564072607792) (lf 1966284) (lf 1966284)) (node (lf 2023635) (lf 7969885260326791331908) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 6641584557038233780252) (lf 10403094675) (lf 10403094675)) (node (lf 3557072917) (lf 131953878499386) (lf 3557072917) (lf 3557072917)) (node (lf 8120967257) (lf 7305658325498614562824) (lf 8120967257) (lf 8120967257)) (lf 3293449)) (node (node (lf 1319063) (lf 7896071247040891846696) (lf 1319063) (lf 1319063)) (node (lf 4094009373) (lf 131956025983066) (lf 4094009373) (lf 4094009373)) (node (lf 7046996005) (lf 8560027917512914272268) (lf 7046996005) (lf 7046996005)) (lf 3211591)) (node (node (lf 127005875314855) (lf 119858310889516) (lf 127005875314855) (lf 127005875314855)) (node (lf 15436669122) (lf 1130500273559961622) (lf 15436669122) (lf 15436669122)) (node (lf 130307900334251) (lf 8560172040397571784730) (lf 130307900334251) (lf 130307900334251)) (lf 3187075))) (node (node (node (lf 10000343173) (lf 117660629778496) (lf 10000343173) (lf 10000343173)) (node (lf 3288719403) (lf 7896161326730020814902) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 1130525565549002822) (lf 1744981) (lf 1744981)) (lf 7986798679)) (node (node (lf 810733704834072708) (lf 7527082315773431414812) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642841255) (lf 8634058116775067467840) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765696389844703002698) (lf 7305793433487435923464) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3227927)) (node (node (lf 10625756967207516209168) (lf 128654135607336) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 35738356260897) (lf 1130491476527284232) (lf 35738356260897) (lf 35738356260897)) (node (lf 135805726957799) (lf 7969669061156398088212) (lf 135805726957799) (lf 135805726957799)) (lf 3490133)) (node (node (lf 57727112241161) (lf 7822257255745224917044) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532535097922191368) (lf 1130514567479771162) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 1957999) (lf 8560054952304818077732) (lf 1957999) (lf 1957999)) (lf 116558702215196))) (node (node (node (lf 1376393) (lf 123159530176596) (lf 1376393) (lf 1376393)) (node (lf 91880723694654925561987088) (lf 126456051843126) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1761367) (lf 5534689829625983565832) (lf 1761367) (lf 1761367)) (lf 136905708437720)) (node (node (lf 50029725442067) (lf 8633913981795782049820) (lf 50029725442067) (lf 50029725442067)) (node (lf 8120623145) (lf 9150639015030982262860) (lf 8120623145) (lf 8120623145)) (node (lf 14832738461) (lf 5534689831825006821388) (lf 14832738461) (lf 14832738461)) (lf 3260711)) (node (node (lf 15235080355) (lf 8633895976193365557292) (lf 15235080355) (lf 15235080355)) (node (lf 5033746499) (lf 1130485979237498892) (lf 5033746499) (lf 5033746499)) (node (lf 1908841) (lf 7969849205141493235732) (lf 1908841) (lf 1908841)) (lf 3490145)) (node (node (lf 128104447402121) (lf 8486421107193269551156) (lf 128104447402121) (lf 128104447402121)) (node (lf 119860459299010) (lf 1130494776941264932) (lf 119860459299010) (lf 119860459299010)) (node (lf 1974385) (lf 7969885243834116915238) (lf 1974385) (lf 1974385)) (lf 128654135607336))) (node (node (node (lf 647185) (lf 136354072559706) (lf 647185) (lf 647185)) (node (lf 3959857203) (lf 8633995063081749282874) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571270) (lf 7305586267904576503816) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3187075)) (node (node (lf 33537319477275) (lf 128653330300956) (lf 33537319477275) (lf 33537319477275)) (node (lf 105015911276699) (lf 8855419057754612645974) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025179297) (lf 7305586270103599759372) (lf 123710025179297) (lf 123710025179297)) (lf 3522869)) (node (node (lf 774711505958748292) (lf 8486367059599694495788) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5704818693) (lf 1130491477332590612) (lf 5704818693) (lf 5704818693)) (node (lf 132506789404841) (lf 8781397859094644441110) (lf 132506789404841) (lf 132506789404841)) (lf 3375473)) (node (node (lf 58827831894059) (lf 8634058110177997701172) (lf 58827831894059) (lf 58827831894059)) (node (lf 14832738501) (lf 1130525563401519142) (lf 14832738501) (lf 14832738501)) (node (lf 1007735) (lf 7969876242132420296752) (lf 1007735) (lf 1007735)) (lf 1409068)))) (node (node (node (node (lf 1597603) (lf 131953610063926) (lf 1597603) (lf 1597603)) (node (lf 11068316686594672508964) (lf 7527136373262611120182) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 6107603027) (lf 1130512370872401982) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 8560262135479863541828) (lf 2056371) (lf 2056371))) (node (node (lf 12013756563) (lf 6862963500321660567580) (lf 12013756563) (lf 12013756563)) (node (lf 134152566751380) (lf 8633995066380284166208) (lf 134152566751380) (lf 134152566751380)) (node (lf 136904298930391) (lf 8560036922513145774088) (lf 136904298930391) (lf 136904298930391)) (lf 3260685)) (node (node (lf 1564827) (lf 7896161319033439420456) (lf 1564827) (lf 1564827)) (node (lf 35738356211759) (lf 9150639029324633423974) (lf 35738356211759) (lf 35738356211759)) (node (lf 195719646969892) (lf 7969786150348663422988) (lf 195719646969892) (lf 195719646969892)) (lf 3342663)) (node (node (lf 126456052383911) (lf 9150666019036560490540) (lf 126456052383911) (lf 126456052383911)) (node (lf 5973270597) (lf 1130514567211335702) (lf 5973270597) (lf 5973270597)) (node (lf 9224444023324234498250) (lf 8560289133987883630618) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3416479))) (node (node (node (lf 11074117765) (lf 131954281152576) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 9150539923744552026166) (lf 3154468903) (lf 3154468903)) (node (lf 12544182333624451366932) (lf 1130525565817438282) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 16712130743)) (node (node (lf 954862087519248516) (lf 9150395794262824747036) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135801968320663) (lf 126456722931776) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675162) (lf 8781532959386884407304) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162395)) (node (node (lf 123708011454621) (lf 6862999537914772619308) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362575921) (lf 1130500272620437512) (lf 4362575921) (lf 4362575921)) (node (lf 128108608413863) (lf 7010456383720266088468) (lf 128108608413863) (lf 128108608413863)) (lf 3342681)) (node (node (lf 2751766537) (lf 9150422829054728552500) (lf 2751766537) (lf 2751766537)) (node (lf 50032947060803) (lf 1130493677161185312) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856897071) (lf 7969876235535350530084) (lf 62129856897071) (lf 62129856897071)) (lf 131951865233436))) (node (node (node (lf 9887652997286160605188) (lf 136353669906516) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 91882494649641645356941328) (lf 131953610063926) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 52232641470535) (lf 6493920521460625080328) (lf 52232641470535) (lf 52232641470535)) (lf 1007723)) (node (node (lf 1270064574820999186) (lf 7527136358968959959068) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 8120705065) (lf 8265105231896812109908) (lf 8120705065) (lf 8120705065)) (node (lf 1576312102422495310) (lf 6124985642184786214924) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3244331)) (node (node (lf 29140078338083) (lf 7822257251347178405932) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235326147) (lf 1130494775330652172) (lf 15235326147) (lf 15235326147)) (node (lf 66528037642343) (lf 7969885233938512265236) (lf 66528037642343) (lf 66528037642343)) (lf 3424613)) (node (node (lf 128104984289417) (lf 7896161325630509187124) (lf 128104984289417) (lf 128104984289417)) (node (lf 128657491845314) (lf 1130511269615927332) (lf 128657491845314) (lf 128657491845314)) (node (lf 202317723713584) (lf 7231979454286396899370) (lf 202317723713584) (lf 202317723713584)) (lf 98967589650476))) (node (node (node (lf 2214731789) (lf 131956428636256) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 116560715481146) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061472918) (lf 5903651732698609958920) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3252619)) (node (node (lf 88521223397525) (lf 8486276985408123666472) (lf 88521223397525) (lf 88521223397525)) (node (lf 1126004372998013082) (lf 123159664394326) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101304993) (lf 7010456379322219577356) (lf 15101304993) (lf 15101304993)) (lf 3309881)) (node (node (lf 1368103) (lf 105564659515436) (lf 1368103) (lf 1368103)) (node (lf 954875284410613892) (lf 1130496974890811412) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131957033582760) (lf 7969849206241004863510) (lf 131957033582760) (lf 131957033582760)) (lf 3482023)) (node (node (lf 10994736881380318601250) (lf 123157382692916) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 121509793800333) (lf 1130507971483648042) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007699) (lf 8560289146082511536176) (lf 1007699) (lf 1007699)) (lf 117659824472116)))) (node (node (node (node (lf 1409359877) (lf 116560715481146) (lf 1409359877) (lf 1409359877)) (node (lf 97318390243469) (lf 8486367065097252634678) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 1130531062570352702) (lf 14295916739) (lf 14295916739)) (node (lf 9224480056518695862450) (lf 8560262136579375169606) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182981046450943836164) (lf 7895981168451274506268) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4228309031) (lf 8043735284817523802176) (lf 4228309031) (lf 4228309031)) (node (lf 1117015867454570708) (lf 8560054936911655288840) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3244303)) (node (node (lf 1827007) (lf 8043744278822639026216) (lf 1827007) (lf 1827007)) (node (lf 1432179870104207406) (lf 9150666053121420951658) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 61029942616103) (lf 8560172032700990390284) (lf 61029942616103) (lf 61029942616103)) (lf 3260747)) (node (node (lf 2751782949) (lf 7527091336166825705524) (lf 2751782949) (lf 2751782949)) (node (lf 5973270537) (lf 1130491477735243802) (lf 5973270537) (lf 5973270537)) (node (lf 9224444022773874507946) (lf 8191210140623480274976) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3539325))) (node (node (node (lf 13221798021) (lf 117661435084876) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 117659958689846) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237829) (lf 1130531064717836382) (lf 121510599237829) (lf 121510599237829)) (lf 1117028512710705334)) (node (node (lf 152837888065559) (lf 8043600157037493141532) (lf 152837888065559) (lf 152837888065559)) (node (lf 1107986125593821334) (lf 131954281152576) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832853205) (lf 8781541966586139164680) (lf 14832853205) (lf 14832853205)) (lf 3522845)) (node (node (lf 2885984291) (lf 8043591158634331406380) (lf 2885984291) (lf 2885984291)) (node (lf 106115624206496) (lf 1130514566271811592) (lf 106115624206496) (lf 106115624206496)) (node (lf 131407143297191) (lf 6125039689778361270292) (lf 131407143297191) (lf 131407143297191)) (lf 3490139)) (node (node (lf 7046832169) (lf 8043645206227906461748) (lf 7046832169) (lf 7046832169)) (node (lf 58829979607107) (lf 1130507970812559392) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503516619794991923246) (lf 7969786164642314584102) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 98967321215016))) (node (node (node (lf 112711552835717) (lf 126458199326806) (lf 112711552835717) (lf 112711552835717)) (node (lf 132504104607913) (lf 7896071256936496496698) (lf 132504104607913) (lf 132504104607913)) (node (lf 103367511432038939215151174) (lf 7453151213295266594824) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056411)) (node (node (lf 14698127515) (lf 8486367050803601473564) (lf 14698127515) (lf 14698127515)) (node (lf 1531963) (lf 119860995244116) (lf 1531963) (lf 1531963)) (node (lf 14967070935) (lf 7231790286609372577804) (lf 14967070935) (lf 14967070935)) (lf 3178801)) (node (node (lf 3557138469) (lf 8633913990591875072044) (lf 3557138469) (lf 3557138469)) (node (lf 14161633475) (lf 1130511268005314572) (lf 14161633475) (lf 14161633475)) (node (lf 925801) (lf 8560199058696801173524) (lf 925801) (lf 925801)) (lf 3359079)) (node (node (lf 1044928033423917192) (lf 8634031088580233429044) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1495237412451287052) (lf 1130531060825522212) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175194345) (lf 8560172049193664806954) (lf 16175194345) (lf 16175194345)) (lf 116559775957036))) (node (node (node (lf 3288604689) (lf 1884262) (lf 3288604689) (lf 3288604689)) (node (lf 12550856883) (lf 9150566947541339553850) (lf 12550856883) (lf 12550856883)) (node (lf 5973401685) (lf 8560009900915381501960) (lf 5973401685) (lf 5973401685)) (lf 3416479)) (node (node (lf 121506840682637) (lf 8043591156435308150824) (lf 121506840682637) (lf 121506840682637)) (node (lf 4094124085) (lf 128657222615126) (lf 4094124085) (lf 4094124085)) (node (lf 876643) (lf 7010483400919983849484) (lf 876643) (lf 876643)) (lf 3162431)) (node (node (lf 56628540203047) (lf 8486457131592242069548) (lf 56628540203047) (lf 56628540203047)) (node (lf 116561924366468) (lf 1130514567077117972) (lf 116561924366468) (lf 116561924366468)) (node (lf 1925227) (lf 8560172038198548529174) (lf 1925227) (lf 1925227)) (lf 3506547)) (node (node (lf 128654404575394) (lf 128654940913716) (lf 128654404575394) (lf 128654404575394)) (node (lf 6375989323) (lf 1130522265135022122) (lf 6375989323) (lf 6375989323)) (node (lf 13651140118577370775602) (lf 7969885257028256448574) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 131953475846196))))))
set_option maxRecDepth 524288 in
private def p31358 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44408b811b023e199c11382091de219841a3832b053a3ba2778c65f0cba01fc3398ec517893ba611d865f0cba3ba45cf8b87178e021c203867300e62f1434f8e790cee2f0c357845b01813ba619c89769313044408b811b023e19845fa8ba5171a30045dd8235010e101c03f80730d3e19dc35783471dd20caa339c23b0cbe19742008585131207cc36a86730d3a01cc03f8b9f09562f1a75ec1b1036e2cda5ebcbd716620e6c5ec4b8386561b26088834683d3198432e83d482c3199c330865d03d23af475081610d5b089c1eac14b0409058675081e90cc2197c32e8ef102c20cac12c811f022e064c6208bb5002e0f5c61d84ab124d05867788ea102222f3475e8be1053a0acc5ce8ef501761aac337868702c2072c5a4802103df01ec023416183d2081c0f78ebd17c2086c602813f1d423bc414e82b3173a3bd405d86ab0cde1b240b086ad0ce619c401583d5004201345a443d58cbe1974005834907aa30ec1a683791855058600d803502c20a3c5c1402b827e0fcc1f48c2b187600ac1a6800a9df3146c1c44ef7865a049a77ac087022e2ed2778cebd17c207bc0cd81b71db62d22750cebd17c22fcc0cf8bf31de2304c75081e903de086c6028237023e046c6208b9d1d5a01cc34f86770d9a0a8c75d4ea183d207bc7788c1302222f34330807b169200b408d8ea106563bce12c804c9de33af45f08bf3027a07a410386670cc219741218227040a003c7798ef100fa012c5a44ef39d5a047c6204ef1846219840398eb90d3e0cb433b832b0d9a0a740c04ebd83de07a41038661043a087c6028c13045e047c0888c41179a3ab403f80730d3e19dc3668ebd17e6069475c8ebb1ddf0cb414e832a9d7b07bc0f4821d180a087c609822f023e3104756811b173a04445e6807f00e61a7c33b86af0d3619bc36f8117176a021c10381431d7a093c776c19b03263ba614e80ba9d7b04445e681ef03d2087c75e417582ea3ae276ac339049d1af63c786ca83df2da40f48ee702222f3403b86690cce3ba4602822b0d7a047c08d811718822e745da810701da021c756865d1daa01cc11b8bf3038a064c14e80bb0d5a19cc35c80d503de23ba35ecb6903d204445e68117176a03b47748c050cce08ac0a18bf3046e005c03b865f0cba047c08d83d718822e7461d8ead010e12ac35e4eeb8f221ae2774cb6903d23b9c0888bcd00ee081c330865f0cba08641028be1002e009c08b8bb501da015c348866f0d6e047c08d83d718822e7461d80870956035a773c6670cc219741148ee5845a3b8e0a2820482eb3ab40ba41e9822207a2770c78f0e191c7e3c8869c8d7b035c35c867307831a7403941e98fde3b246028bcd023e046c08b8c41173a2ed47568eb1010e07a403b807b16d22d24016806707b20fa41f98c3b185612ac1a680d707821af43b5871e83d3198432e8ed500e607a40f58a8a9dbf1b040944ed5810e3b5276ec22f067201fc76e4ec39d861a8a76ec12700e63acc3604edb805a013276cc687008d3b5e04380731dab1a6c34e869f0cde19cc33b86c10d721abc09480d709a602f2769c1811da31ac43b586ce9d9f02ec0238ecd8d561e3c34346a58d861e443524ecb8f421de2764c6610cba0802763c02d00953b161f483d29d870604760c67d0da11d8e3cb87629d7f1b44039867d0d453af619c8c1282eb044c620416d82da003c0ba4ebb8282060275cc24f1d6f01cc75ac6df1d671e3c34d4eb181d203ac0768b8316d23abe01a80629d5b197c32e840307fe3aae6198e7918753aa60a181929d4f182c301864c8eeb050c0ca46818d021dd2752c03300993a8e24387e09d43185c30582be9d3f19742e6464f8c461254327414f829a053c30f46838d061e3274ec6230cd93a6e314855b0c8d03d606880f49d33191c74bc67f0f093a563128e948d0b1a143c9c7930cc9117e317838308bd3a5613b82969d2718dc74744e789ce1e563a4867f8cfe1e54332464b8c42192a748c6210836125405584489d1f1884327477d8efa17fa395c7890e553a3614b803b02dd3a2e310856d0c661932744c7270e731e8439c464b8ada192a17bc66105ea0bdc14281fe8dd31e24374450d802600542864e8782a607fa3a5c7870f121d2a742c47f082a10ca1bbc00d002a0dda741c2f91d0305140ff4e7f898e04e473ec111068139ee1ac83ce9cf30d641eb4e778c4a0a5273ac6cb1ce71e3c36f42f98cc20be237fc78f0dfd39c61c78639071939be3b586b09cdb09e414a4e6b8a3239a633287570f121e620a3c1470292187a238c639071e11c2733c60d0c3211ca732c6330ca11d063c787409cc702340584e618b5619b2329c6210ca513c627884109cbf19743308a8a9cbb15f42bb86330c9d396e0e8804c9cb30754026447788ee183c2384e5789ee19b272ac4eb0cd9394e59f84ab1685394623984710c72393a726c3531c99393e1a8838e9c9b0f8c1e74e4b899e19b2724c659077612bc33287391c8f1e843c94e45829607f2721c7850eab1e5c3aa4e418b5638fe263866c9c7b19641dd84b29c7714fc71948e38c32183c0c9854891a3238c17e830911a1238e471830314d138e6184830f12e5229e4718307114d38de20f8421003116d62d985b500e538d612585d89c67052c0cc4e318cb2134c20c84ae9c5f120c7154e2d8496085a715c3830755) (ReplayFast.packedGroup 6 0x1c5a7e7c65d0cc2086c1004fcd8cba3da45f98fcb8bc2172279ecf3d00e53f2603d810d17713f1e0428083174604545c54fc597ea0b946034fc38cba198410c82029f833dbc0934f958c26182c32e8f949f7f0b9406a4fbd810e02ea7ddc2e503e112c620c84d309613ee6086810a9f6f08141154fb580f6049c05d8fb39e0a1b127d8c6170c160aea7d7cba11f5b087c1304f45843e3d127d5c7fd10a6026c3da4fa987362eaa7d3c6db00161d1c33d4fa5801a00b408580e69f47178c2e446838d061cba7d0c669021a098410f810a8f0f1e243c34f9f8d4601ca7cecba9022a2e42394c7970e513e6e1eb8c189ea308145fb4e73865a3d4472f46d38da639cc1274f998cba19847a88a669f2f19743308ebb03023cac5d24f518cba3d441898aba9f2b17242a24f819e420d1c7c04f93983210046104f918cba22127c7cebd068d3e361048ba081f3197c33080f89f13197c330801d003e2d745bd80f9811e03e407346fb87e6019a342c6850df51b263648f8911f53e2e5d28585175d3e261218f89066e1b240d281b1037a2f3c7878b329ca7394c5964f898d92090c32e811b022217341a38f1f0a6625dc47d81bf06722f2a5c1c1bf187d1b26121866117061b247c3c6170c16046c15f4f85845e08c45f146c984863c843648f818cc20cac0c78e9e9ef73e041178eb71ef630bc5a18f83874230fa7c0cb351eff300c1d08bfa9ef7100c1ff8b3d1ef630b27b3c40307fe3d9a5b6cf7f16da2d340758b5096db03cc0768b6c9eff2dbc5cf80f116a53df603f8b529ee31e3c3694f539ee23d4c5ac4f7b9e323d6a7bcc65f0cba2ff473c8bfa9eef197c32e83d31eb60f647bac01d00b13dce0ce81a716613dc610a820d17a13dbe3628f6d8f021a2a7b5cf5d0cc2197c32e80bb017a0a74227832b065a04b427184e117de116c2698beb161a39e42c28bec9ed3197c32e8401080a3d9e5f68e7917d53d960398f0301813d760438f5c9ec707b450a4f618f421bea7afc51f0a4630c27aec11717452be622d8af8949b0a8c5264f5b8cbe197473c83d307d22d827acc07f00fa2cba7abc65d15751b8636a86e104a13d562298aec9ea708245aa4f518cba29527a7cbed0a4630b27a6c7910d253ade75b82509e97197c32e8ba3175e148c73c8bac9c8f17fc3328e470ef13d262898ecb8bfe3b2c3a94f479cd2144a3ccc7990cc93d1601b80629e871e4436a4efd9dfa1b327a0c137068d3cfe076807300b23cf634d878f0d213cee1f98f398072019a79bc02d00c53cd60258f338cd200b401781089e6310042028c2c9e5f1a7c0394bff980619145ff4f2d8da21d1c38a4f2b82760812794c14103053c8608d8f209e4f148c1a783889d8b197c32e8ec49e4b0604791c0871dff3bfc3674f21866e044478fc6610c2e182c15f834706553c761a78f1b88b60e2278cc01d008d3c5e018804a9e2b00cc0254f078cbe19742008405181a39e46054ef58b0a0d3c25583c49257007403a8eb28cef00bc02546739cf230ba19bc3371dce3b240b0867316b2044433b46e78226300233bcbf500f208d4330834717760cac159811f022e2e3460086e7174919ce0b083371dce19a4330823b125604441a3832b053a0acc08f8117020e3bd41068f07080e01e41068673170e2e1419c86769e0f2f1c5d88f070cef03b444c4673847601cc34f86770d5e02ec3398087176119ce32f865d017602fc002808708b619cc789cbad1cf22eba77acb53169e2d945a8807f080e3bd2337c07d037a01cc34d869f0cde19dc34386af1e23011c00080ba9cb300c472c425384a601ca787c03100993c3602b824f0d261b863c886e09257058419b8b5b022224aa77ac0871e013b7635780ba931300bc024492b847619841a38bbd065601dc159811f022e2e3c6078ba70dcf101c0768ed6866f262401b81e902c2199c330811f0236045c088834706560a7477a8337038e07242f6892b170e2e3c5cd83390dcd24ae4958407068e3b745de8ba717ea2cdc043823b00f63c02785cf0300e53b7611a8f0b06723c2455f82070ba2018c60180e91db93c2e5cf8b2f010e01f4780cf0100e53c163c086ae92570d1c6078c3f1e0e1b9e2e88abe866f3bd40f48143006e05540ca86e7046a3c14495854f0a6e05bc1038337178e30bc2028f08866f101c11a86551e122cbc5e1807d1d720cdc1cd8e6a9e1301fc19c8eb89e0f0ce45e3492b868e199c32f865d0c26182c2f685431cf2244419c8bbb17962f142e8858512553c1601b804c9e071abc77ec7810d3d3bd61a381e9028600dc0cd81950dce3bf429b804d0c2a182c23c86610cbe3bd40de8b2f165a2cf459a8b430672101422d8a5f1556034476e4f018d423bfe73780ba9dfb066c0268efb837a06fc5a346e7977a2e9c5fa8b8f181e08ec043840701761abc33b869f00e601ec0268b3684a71a8c129867d8cfa1b9a77ac1bd16553ba62c28b969d7b03ec7574c098f1e1aaa4c4c66703d2089c0b0811f0236045c088898904763ba4604819b1db63af2774cbd317122e845db8bdd00fe101c76b8b7381d203ac031803516e530260b081e9131208ec0888117023e199c113865f0cba3ba45de8ba7181e101c7788b37005a019c1f483f3181a30242c284ab1246073c2878c109de3008403d8eb3808e01cc75986869dd305840f48989027e)) (q (ReplayFast.packedGroup 6 0x1ac45ff8021202a2efc5fb8fe300f608ec0238c2103760ee460f50178482301280ac2a11ffd404e2c28f7b9f462f325ffcfff022e2ffc1508bd497ff045c7ff81e9200a400c389876b0d621c443c0869f0e1a1e3c3438691053a3e440868119008219740a181930332066c0e281c917fe40342c290090b9214fc2e782a1177e3f8c603807b03d63dea808c1e90cce173c2f6853f17f6302c5e18c17047201f4807c33504a92ffe7ff8f910232045432f86130c16197433086151cf20f4c1eb84790a860f6400a85c901ce2ffc0748ec508b62d8403a8f74a01b0a8460c4bff8cce180c305864d0cbe197433083d31d8a102411484a310ca20843f081ed17fd400e14e8fff022e400c1508ef8a017010432f865d17b639e41eb835317ad3be632f865d183239e41eb8c17002e0d2422d8ef90331401e22d8a7aa00707a47ff8f91022e400c2c2900585422fda801c29d1ffe045c8019005200e146c78e90090a7e0a8460b500985423082803c65d033217340a18be0a00b07a47ff810d022e197480385cd03d2146c78e853f182e2f0c8028bfaa00f30845e68c05200b08e477850038336064c0cb81430a363c748008c3317c214dc0dd8c42a00314fc1dc8bd9037630c27ffc1791f2204545c581e9171a3fec5cb85851e362e727fdc65f0cba39e41eb8b951fdf0d4c1cd8b929ec70ccc18f4f1b8cba173429f83b917360e845ca4ef78b7a0c7c2e78689865a09a21dcc65d0a6617320bccf91021a046408b81150cbe185c305866102ee0b0c0bc8689170e2e445cc807b047a3f9c78d8ef700e62d3c34d869d0d3e00743c787910f021a4433886cd1e5606845c48fc3171a05041dc80e701d23d8c02b4f2b8cba198475d81811e562e3278dc115022e1a245c8823d021a2e1c03d8f91068a3fbc5c74689821a01043448f1b1fe701ec7ac8bbc9e371a240bc8115022e185c305817705863e4408681191e36069c0d08c0f177a3f5c7f0876b1faa3ff278dc1791e363f4e11e8ece9dfb19743308ebb03023cac5dd4ecf9e221d1c3688181000a000c767468982f2046432e86610d123c6c11e8fd31dfa3c443a386d11d7606047958c009e231a3c3598f109fa71a2478d823d02f2043403d807516a603e47e78b6f1776020c77f8eba9dfb1a2478d823d02f2197477e876b0d421b3c7e981869fe3101c7564efd8d123c6c11e8179022a045c30b860b02ee0b0c7c8810d0cba3fc47ea890b1fe6096c2e48a57179a16c42da8efd030d3fce3308a151d9225440f68bba9fe305e408a81170c2e182c0bb82c31ff93c6e0bc8115022e185c30581770586043408c865f1f122efc60e807b008e1a343b58fd514911a2608b819b035e1a2478d8ff1183d3c6e0cd868904d204340d081af1fe605e408a81170c2e182c0bb82c31f22046478d8fe10ed63ff47fd810d02323ffc7ea8c410bc230fa7ffcbcb0bc22f327fec65f14913fee086819b034206bc7f98f91023205e434482691e363f843b581410b0a3fec2f58c3e9ff708f40bc8115022e185c30581770586043432f865d080e01cc524869f0f021b340c485231faa3fe65e28e7917853f5636386b10cbe198405d80bf0102134c07380e902513c6e78d8fc30bd6300a78dc5eb17bd1a26086819b034206bc7f9817902321974330832d0d1208f478d8ff917a22f74102813b1faa0c7a7fcc1191f86300460185eb1f8619742e48c051fef101c039831f0d421dac3814ff597763f0c5db4ff380f601d45db8bcb16a6087c7f2c5eb04c93c6e11e81791f2204647f0876b0e060c7a0bdc65f0cc205ea344c1791f22043408c81170cbe19845df8bd500f63f0c5fb8fe10ed61ac4363817b8176049c0408fe482f33e440868119022e197c32e817905521a245df8c1d034e06840d7817b02fa01ec6038bd5183e3f0c5fb85eb0b923084203858500e6306434f8e7907ae1e0460b83490e223c6a7f8c5eb04d105e67c8810d022e04545c38b9100f608f40bc83451f423fbe0d38fed822a04345c3811717220cd408c8b991fce198475c82071d922e340f68a6a9fd73e8c5ce4179822a3bdc5a7801d02322e647f38117172208f40868b8700f601cc34e87910ce21a6c3c786c10d0e1a447c8865f0cc2011c0cd81790772039c074812700ae0cb41038260877304540868b870cbe197400a8081011e0f5c0058b6b172e0ee407980589def045408c8b991fce045c5c8823d021a2e1c03d80730d361e3c360868701f22dac00f8047033606845c48ef71e893fa67e78b4e9fcf197c32e83ff08062e5c73c8b948d13043408b865f0cba19841548f89177e01ec02386870d121e3c3c8869b0d561a4c7f18231046e301c5fb8ec91f9e08141038b5d0026015c7f2c0e901cd3f8e08b810d177e01ec08c8c1d0cbe19747f18b7b010602f422d8c171cf230641ff80729fc7045c0868bbf00f6046460e865f0cc2023c07380e900e60ffc2018f7718313e8660382a9171d3bde074810d022a2e245c38ef71f413f8611b81410cba1a8436780730312146c2dc85cd1d5a31027efc08705ca0aa47eec0d51f7a3f6e78286ba9fb339cc533471f801601cc38f86708db71a8c0f887470db53f5e32e866117a63b8c5fa4fd58cba1c0438287810e8e1b3435181891fa701cc28d84070b9a3ab27e8cfd117693f0e0a28fc29fa30b9460247178e0e) (ReplayFast.packedGroup 6 0x1927c2c65f089e13842768c1b08aa3da460b4f0b82f2198414e832b05522ea404381230172048403d865f01d23c2c09486c50f021abc05e844f09c213b460d8455074a305c60a8f6986a20e32785c669024605e40838661053a0cac15480b90242197c27184e11ed2306c2338c1707363c2a7b4c4e3074a3c2e20683f318291aee32f86bb0d721e043c886af0d863b7605e8129089e138c27043eb865a19840bd829d065609161508be682f70cb403d80b902f205ec18a8ba31f7a1aac358878f0ed61a4434386a107d601cc1228bcf17af00840db8046848b01ec1228047003600745ab8f4500c62f9410e8f84848b05e45d1832d00f6066c1228be51e8a09845ab820711df007447743eb8cbe185c309860b0cba3da47b38bf317de173408f82c317ce3ff419a8e73077a2f945f68fcd1cf2152218ac07b02f21c4c18a8ba7030a2e847e18ba5046e3b3c0cd81af04d217ac5d9418580f605e432e81a1027a3b3c788823f0e8e2ed43688184862b1c4c18a807b1f7a1aac358878f0ed61a1c35086cf07d62d6c0f5801d0342011a389c07b034e08c476743eb9f7a1ac43b586cf0d561e3c3438691062a01ec32e83eb0e263b3c023823f000600843498185830a146c2e6471380f6066c0d081af04c209a41038bd70e2608fc34985e118063f0c5ef4bd78cba198409d8003040a2d64477c0ed00ad1c4e35080730d9e197c32e86610312146c2e686930b722c3454580d111dd1a4e6028fc317c10fae7de86b10ed61b6436786a100f619740a0823700e63b3c0c4819b0a3609842e6820703e607c47f085b905ca047c610431580f60c547de86ab0d621e3c3b586870d421b3c36c83170336069c0d081af03d63f3c13082691f5a081c5e88bdf028208dc2f081f300e606242dc8be083d719747eb8141046e01cc0c48f070a361734609417b865a05ec334812302f2041c18a8fbd0d561e3c34386b10ed61b3c18b81a1034e066c35787810d76021c07481eb01ae035425583eb1fae303c0f2811f1f890fae7e78fad17ba2f4408f8fdf17a90c5e03d865d1d9e011c1188237047e000c0108fd7030a3f3c28d85cd18090c5603d8179062a3b3c1188237174e3f3c5d2431582f2066c0d381a1062d07ae074807b02f2197c32e81eb0ed61ac43638fbd017e04a45d7844f09c639e42708bad08b62ec20f5c669024605e408380e900f602e43468315008e066c0d381a1062e07ac0438fdc862f3ebc5d343158d9e19a40918179020e3b14010800317b60c5c0cd81a706290c5e03d865d1d9e061411e823f0a3630642e68ea083d719a40bc81070082011c0cd81a7034207ac5ed83159f5a30320f5c65f0cba198473c83d307d62f5c0308fad04023c7c7e2417b8cd2048c0bc810701d201ec05c8ba3010e3ef435886af0ed61e0435086bb01aa035c0bd8ec517d905ee30b860b09562fbc08f82c317ce39cc18a83bd00e505e632f86170c1619743308115022e046408681791ffe0c5c0bd82c31f922f9c5f78bb9202a400c5f18ec9040a081c00980e701d207ac19a8ffd17ca3f547e7876b16ae1a5c02b41eba02a3f240938fb50d8e3f1c3b58b750d2e03e402b8b5682f7197c32e90211fc607a418b8fff021a045c0f58bf7177601ec34980730d3e05ec3c080011db91a4e0f4865d048208cc6028fa317e905ee7ff810d03d22eec03d811717ee408418b865f0cc21a6c34f878f0f021a4434386c10d5e011c05d817b03360204196833501ce2fd407482612052081c02b41eb8d260c5c7ff811703d600047c480bb04723c2a0f5c69320420c5c7ff81170cbe197433081eb01ce004c00a808107ae02ec35586b10f1e1dac34386a10e26011c039819b047208ec0ca8c191842146c29f8f1d182d1a4e086804100f63d6403a9013177907ae086804103d63fcc08b81eb205a03a481083171f2201cc35090290ed61a4c381820d03da0c84603502d847208bc60341eba042045c32e81eb202640a40398239047640ae7d18c20a0530c5c7ff810d022e045432f86170c161a7c35087810ed61abc05d8083204e3f5415e8a48a04f2d4c07c8b6ea0273e44086865d00f62d4c7629013178907ae0748f91021a045c03a8693040e07ac039869b0f1e1a1c023819b204b0d0c130469380ea408418b8fff022e015c34a86930f021e44357869d017e01cc227845b047208ec60b8c21204714fc1c9502183d20c5c7ff810d0232045c60e8bc7180201ec11c902100e61a6c34f878f0f021b04357833302f5408608c865f0cba407480fcc371cf20f5c61783530736309a18bcfff0232045c18b82a11839407632e83fd080230bc620901b8a7e1732386c585186d0c5e0bc810d022e197c32e86610e1a3f245f38bb91ece40548018be31d9208141038013028a039c5e780e9062e1e44349805716ae3f3c5f28335046606cc75c43178d3a1b0c0398317024d400e0bc90151ece3ffc08b8be71f923e4432e823900e61a6c34f878f0f021a1c388900317da16145f985cd0b92146c78e8beb0a622fc402381c12033178c5f25015803a007c5ab80f916e9400e0bc865f0cba39e41eb8beb06a60e6c5f44f678cbe19747b3470d8cbe19743868fe387fe101c2018ead0b9a14fc1dc8c2d18620f4c1f18bff874e308a386c1e91ffe043408b90030e1a1c44389878f0f021dac34886870d3e))) (q (q (ReplayFast.packedGroup 6 0x8c435846ab9d7e060a34cc17502f62e647f38b8b062a197411b8699173a17342e4851b0d56060c36887470d4601cc791c07d0d63178c5c746ab834e06bc5c785b917351a660ba817b173205e45c2865f0cba3fec5cb818589561614586417b82ea05e430b860b0cc2047c08e82c317222e145c5817b034e06845c78b891f862e34172818502fa28520c2c175023a2e2c0bd81a7171e06bc5cd85b902f22e1408f8b9103422e247e18b8d05ca0c5411e8113170e01ec3308699030a2a2234ccb9d0cbe184c305865d0cc207dc54386d50a9a1e4473c869d172e100403945b98cba3f2a0c2c65f0c26182c32e8b9d0a9a161473c8b9682f705d408e811f1722044c5c3833302ea04745c5831502f22e1408f8b91047a044c5c3807b0c2e182c161865f0cba05ec0c1851b0b7217345c78b9d0a462e5473c8b97080201cc34d869d0f1e1e4434886d5030a2e34172858503ed16e618a8b8700f62e4412183451f323dac5ce85b91ef50c5632e8661027605041028b8c82f705d408e811f172205e45c28b8b02262e1c03d817b047a185c30582c30cba1b4436587470f1e1a8c36f83151f420d1412a8f990b9e16d42e48b9c862b04740ba8179170a2e2c08f8b91047a1b443a386cd0f021c0434c8185171a0b9418e418582f204745c28113170e01ec32e866104023f3c10388ef169d05ee11e865f0cba198479586d10d961b343a3878f0f021a8c36f870100e60c6c1728b8d040a080400b820707ae093c5cb8b8f08023faa0bac6170c1602e40bd81850d563c8c188823d05520b0c0d58f9702ea3ed403a831502261ac477e8b530d9a3f3c3c08bbb0e023f2218ac311017205e409082a9047a1974330831505ca3c940c0813b027a08147eb8bd116b23d140988a229f6b0aa40d58fd29e3f197c32e8401080a3fe20bac17b030a1aac79182a90172185c3058311058606ac7cb823d048601f473a81750d623c7c62046b1855206ac7cb831102260d143584f1f847a198478f8c011f5f0b9450a4f1f8cbe197433082050402005c10383d71d72100461b4175847a0aa40d5807d1cea3e5c0bc8f1f062a3fdc32e866102ea3f4410382009ceb19742e685c90a36173c73a81869f2f08f40bc8f971e4b1b343c08701063d3c8e0c281ab02f23c8c5d48f2503093dee11f807d00e61a6c34f878f0f021b7c3668255030616c47ab4f6b846219742e685c90a36173c0c18e759cea0952791c17b030a05e432e8111173e06ac7918f6b046208dc11f8bbd17762f34764825d0b913dae0bc8b9f05463c7a7a5c20517751aae0bd81790d563d2c5d48111173d3d76089811f177d3d2e0c281ab0d560cb40c28f231e4b0a8c792477b8f2e1dec2ff4f259ea23c9432e8231047e40ac6034f23830a05ec32e866102220cac14e8f1f046208fc7bd8bbc9e3f3c8c77e46ab830a02e430b860b06220b0c35546d980fa3b3a358c2a9047a044c7de86b10ed61b3c36c8efd0336069c0d08bbd1fea09840a082e516eb081c0f847138d5e3ef2355c2a910350c563308804848b197c3308ffd06262a020f5c65f156506160bd8bb902222f9c0bc8ba30cc206145f182e5105106160bd8bb902262fbc05c811117ce185c30582c302f22e8c32f865d0cc2081400b83d717da12ac1508a4882f705e4334865f0cba1984091807b02f6091408f818517462fbc7b381eb062a0a74195869717e61aac12c871317c608147e78fc3002e2d5c0838bcf07ae03b40db8bed09562242389c23b00e61a6c34f878f0f021b043578f6a8d573d9c32e866104022f8c11d8ed701d203ac0768b751d5e2d5a34bc65d1f450c560f5817b048a061408f8bef1ece3d740bc8ba300f619747de8fb50d6203b43b58b570d423f3c0398be304763e8c5f941eb848a048c05c8f1e830b0a8c03d81790e2607ac0c28ba717423f0c5d2823703563b3a0f5c71300f6021c7de8fb50d561ac4076878f0ed61a1c35086cf0d260c540f5469383420c5e0108046862b01ec18a8b551f8606ac5ac82371d9d0c560d58316848b05ec0bc8245062a2ea40438fb501d23dd218ac2450d2e1c4c0bd807b02461974330823d1d9e066c0d081af0d2608047a580871f7a3ed435780e901da1e0418a8701068a0c6c1728b591e8a2f427a5c179174e3f945d946938d2e091403d823d1d9e068438980b90c2e182c161817b024605e4334865f0c2619743498f91174e2e847e1821f174a041c18a825d0b922ed47c585851cf23d2c2a68a4e8d2701ec11e8ecf0342048c32f865d010e3ef47da86b10d5e03a43b58781062a1a84380834504ba01cc18d85c905ca03443498a430b66291234bc245024602e40bc812102f601ec5d18be7010e3ef434b8fb50d5e2d5c07480eb0f022dd43808eaf1f5e2f8c11c8fc985ca0c6a122c2a304893f1e32e85cd0ada17227d7c2071f9e08745f28bcf04663e160d98021049e011c785cf6d0dc51a5e0bc8ba302f601ec32e866101da049c1f586c705ca1dac5f186970402081c00e805687d7021c35d80d482f71984196817b053a0cac1f582a91e163dd27a8c65d0cc204ec0a08f509eeb048c05c81790242197c7ba8c1507360e9460b8c1b08ce13b42704f7582f22ea404381230172048403d8f85017a1aac3c786910d823ebc09484e3081a0f641f98f7516b93ebe07580ed16f62d7401a8f8987e6) (ReplayFast.packedGroup 6 0x173429f866f0b9e07a47c082291d8a3d9c6008c0317f62ff408f81c107fa243c75b4f678cce010c0f48f8104523b1432e85cd0a7e19bc2e78179045e3f2c08f8f671f6a0cd45d68baf07fa094a7e5c0430cba173429f83b902ea30bc61b83fd1d6d3ed6117866700860ee40f48f8104523b1432e85cd0a7e173c091865f0cc20d147b3833505ca094c5308a67077a30e41d08c2c9f03048c36483451ece3dee19a89769ecf010c32e85cd0a7e0ee478dcc1f0742305a746c33505ca254a337c0430cbe19747f1866e97ff39345ff466f8b9e010c0f4866f066e243c0de817a9857180c30b81431d1a05b2337c04303d20ee40ba866f02f6243e816823317ed1b2e0398eb70d361e3c36f900f17ee08245ea466f8c2a010c32e85cd0a7e182c268811b08f2048c1dc817503d219847c0834706560a74337822f171a2fec22d8339121d19be021866f1e351a660f48c03045e05ee039869b0f1e1b7c19c825482eb010477d40438cba05ec0ba811b021e010c2e485cf0d321b2c5dc8be717de3d9c03d80730d361e3c36f8c2b17ca403c0e085df17e130ae32e8fa300851b2e32e804302ea043c0bd866118561b2c5e3807b1ef61a5c60783351ed604ec0a0820518013d2e5d281410d553c4e32f865d07fe100c78946cb9ef61a6432e80430b9a146c2e48175021e197c3658eb51e561aac1ff84031ff13cae03e85e317793ad632e8661027605047a546cb9ef630ac34c865d0086173428d85c90cbe184c305866100f63ad42a78549070239e4365813b000605041028f7907fe3aca365c5cf0d56060c1ff86cb0f1e178c36f900f18193ad603d8f7b18561a6432e80430b92173c34b8fb51e5601cc19a8eb504a93ed632e85cd0cc20ffc2018fb5066a3dac09d8141040a3de27dacc110a62302a7bdc1a7035e3caa2dccba70b722eca795c65d0086172434b85df182130ae34c865d0086173428d8175021e046c0bd8bbf1ea2307403d88ef0d56069c0d78c070b72307a477c65f0cba0ffc2018c191cf2305a34cc65d008617240ba811b0d3208f411885e3180d1a6632e80430b9205d408d8be704664062021c1750236010c152c2a5047e09045f342a597e608f461040438d3205d4087811b02f61974330804317e62f346108c411d5a01cc34d878f0d0e0a946028205028a1a4c5f0445784be0d12152c179176a3ab4039869d0f221b5435c865f0cba0b940a081f1040e3ac406c84ab187639e41eb8c3306a60e6c61540438d3205d408d817b02f2197c32e804317de30745d882a518020b9422b8401080a19ce3398c3688af0a9460081410cbe1974039869d0f221b540fb8585203d0a9632f865d0cc2081400b813b028a0f5c5ee8c3703421004355851b0a460e3c61740438d3205d4087811b0cbe115c1a2804311de0a947958bb917ce2fb47bd8be49f2f0cd45594f2b9f2e3cac0d381a11fad3e5e08d810f068a197c32e8661027604f47a882051fae2eec5fe8f7b866a3dde2558ab29e57101c03986a10ed61d1434f87810d9a046c08783450d560604291829d1ef63ddc7958bc5095609127bdc51b080e19743308c19182e2fdc2558205002e0e5422784d69eef3cac19a8ebf04893cae203865f15663dec75fc4ab181923be0ba811b021e0d1420381790cba19845d18ba9173e2e9c5d281a7066a081409d8f7a808705d408d810f08ae0d14203817900862e8c5d48b9f174e05040d383351ef5115e203869902f2197c32e84571f222e8c4778f8b1cf20f5c5d68be986a63ea2477c1790cba19841028fc3002e04ec5d081a10d56146c291838f1759115e203869902ea043c32e866100e61a7c35087810ed61b343a28043054a115c5dc8bc517763fd425582050342135c0098efd089e0a740644457880e1a640398043054a1a843b587450d361e3c343869102ea043c0bc865d0cc2115c5f48ebf09562ff41008fcf040e23bc5b14ebf8d3205d408786130c16135c26a844f09c63afc5fd8393082217ac2a24ebf82f219a432f8fcf1f86041c47580ed0d262d525f4c6690cbe2fb45f184ab1f9e041c5ab80ed11d5115e203869900e6010c15286a10ed61d1434e87910e3a05d408d865f0c26182c32a8661070215345f48be717da12ac1a783c51502135c584850105c60b8422c84571c8d2fa620380730d3e1e04366869b0f1e1a4432e86610a460cbc10282011f9e3f0c09d8207030606844778b54865f197c5fe84ab16110a9632f865d0cc20ecc1eb801706a608145fc839b1ef1010e203869900e61a843b587030d3e1e04366869b0f1e1a440ba810f0236197c32e82a51cf20f4c1eb83d906a63b141978be900862d840768f7697d32fa45ab802301da0162021c5231e52010c1cd8f3f16bd0cbe5e182ab87362f02152c65f0cba0c54152818518310a9632f86550cba1984172831d15020c84545832f095612a42c18bed05560a9472343158cbe19743308315177d1ac62c28a7c8d3305d4087811b02f605e432f865d0cc201ec03e8075173e2efc5e38bcd177a2d4c7e78ec517760c565e282e50b0a12ac53e417582f605d432e866117162e6418a8fe70d322e341028017028a2e240d086b1173a08fc75f86ab00fa01d47f48b8e9d7f146c291838f17291ac60ba817b173219743308699171a08145c58145171206847f383150b9a172428d8f230d56)) (q (ReplayFast.packedGroup 6 0x2dd405e845b16ca3d145ee81b71de12dd65a78f4517ae2e225b9c185170e1d1622d80bc84a303a40458711077205d402181e917ee30845df823b01d603b40398b7b16ba1a747a28eaf0f222f5410386710daa0942389c20703e207d409f8be10b0a402a344c1c5057a3aa222cc3b902f2197c32e8bb517d20f5a171cb8d169e2e2475782ab827e2dd2045c04303d21c441dc86fb00e61a843b587450d3e1e04357869d0f221c7435c869b0f1e1b0432f86550cc20aac5da8689180a2ff41a7871317762dcc5ef8b5f180212ac1e28a8101ae135c2c082e305c2022c22c8e4697bf010c0f480e901d62ddc01a8f890cdd1a261dc82ab176a010c0f487110df601cc34e87910daa0b9434481f1040e2f7a344c3b905562ed4172804303d21c4437d80730d421dac381869b0f1e1a1c1c0817502761a241d083168d1307a437d86130c1606540c98543053a17ac344831a97bf0ee41558bb505ca010c0f487110df601cc350876b0e061a6c3c78687070205d4309860b07420c5c1328c110bd6150a18bc19b038a073418b8bde9823065c130829d065a0c6a5ffc61509a2182c1c084790cbe19845408a7b0956116c5cb4bb5808607a40bc8bab9f223e2c5da4b938b0a0f125afc179008607a45af8ba496e7010c0f48bbb02f22e943348b59020e03b45aa8c0116bf04745c68fbd07d60c4c0934b558cbe23be25588ea8e27043c0898b8d1802116c25584d68df708e480b42ab808607a432f865d07660f4c1f18ec507b20aac337c39b17f10aae388817904720aac1cd8bab16be0b9400e866f1e7e043c5e0466f89a20e0430586610c2a11e48038b9285570aac089866e85570aac11c871102f21bec08e8bb1184e1c4c5b246fb84721c440bc86fb17262d3c5c2871380463cfa37dc1790e2208e4039869f0f021abc37d8fa88e230ee41c0804303d205e420284030d322ed4602816118823b146108113023a2da41728bcd173a03b41f543b98d2e05d20c2cf5d183a04445e34175808605d40c28c0707720cda0c2c04302ea06147838c1307730ee406d8c110742302a0c2c04303d205d45fa8179174e0b9432f865d0cc206146058e79181a036c60981c18b0a2a2a06dc65d2035002611c82e5000e002406d83bf03ed061602181e902ea2fd411c80730d421dac381817902ea2e9c02181e917ea0b940c281c117791bee04385b3854202ea0e0c1e917ea08e41728333063906161c0860b0cc218540878113171e11e48038c0e82eb010c32f865d030a17342e483b90a3614fc2e785b3046605d408781130df601cc34f87810e2207041d08c3f17363c7422d8c3907120d241eb41c182f2010c0f4823300e61a743c886b9175a30bc5fd8b9518620b9404381c101b63adc255820d1eb630b237dc65f0df630bc61883ff17fe30b237dc4031f0505d632e818500860ee42e6853f02ea1bea2d9c185008619742e6853f077205d42d986fb97960e845e145b3830a010c32e85cd0a7e0ee40888f1a830b05d40bc804303d2197c32e8337121e06142d9804303d20cdc487817502f2198437d82ad0e262e7c5dd834505ca29aa156c40105591c4e0bc804303d20cdc48780730d421dac381810f0b660c743898b8d05ca2e12389c04303d20cdc48780730d421dac38185b305420c7a37dc179008607a45e68fd1021e044c5ce8c411d5a01cc350876b0e06402418d46738412093a2d9c179008605d419b81e9121e0cc42d9466f8cbe197480f42ad8cbe197478f84070cdd0a9e15682a71c8d19be20281130ce516d673c8c368b6707a432f865d030b3d745df8ba918422fdc60e810f1722021c0c2825391de01cc34f87810e22197c32e8c191df239e414e8c1708b63d92128c04303d22fdc32f865d004204fc00581f3069216147cd4175867205d4021865d0b920cdc091834504a2094c0f4890f02f2197c33386610b6a16cc5da8c051fa23a345308a67045206f475c83bd1d8a30ea2dacc210b6716cc0de8eb88b6719742d98aba84a719742e4804303d2092c124825318422fdc2e889110412307c0e48bd484a7092c7ab824b0cc229ac124824b0cba17240bc804303d23f440f685b50ba2244434d8c0303921e3c5e88687062d0946021865d02ea172419b8123068a0ce455f4175824605e402181e90cce173c3378175066e17b41a2890f04a2081c1138229028607247628195032614dc14e869900e6094c34f83350f022ea4389868a8d333cc461983fd18751a2e60e811d172109462e7812302f2010c0f4866904a21a6437d811d00a6041c345820d1ef63dd45c8468b8cd2048c0bc8053020e010c0f48ba517ee03b419a88e484a300840d980470d161e043718251201e08245fb46fb808607a40bc8699023a1bec5c48bd517422d545b98bd105ca0faa37dc0430c2e182c0a181c9057a064a34ccbdd039230aa0bac66f008619742e683b90a7e3d9c1038f7f045e083434c811f187e05d45b286fb1d8a1a1c61b878f203a2d9e34d80728d33010c1dc80411df63d9c7bf820d040e010c1dc865d0b9a14fc2e78f810df630c434c8b6707fa3b1461c4f819ece3dfc106822f00860ee432e85cd0b9e048c343868b0f1e1e0434d86e300e6404480783fd16ba308e7628c188df70e9c02383a11846006c37d8b609eff010c32e85cd0a7e0ee40f48f7e9ecf199c02183b90cba) (ReplayFast.packedGroup 6 0x2d6c6078ec51d7d022e002807500fa01ec02181e90c06197c305865d177a2eec5a98ec5178a022c5e68585055a0c440c284ab008a248c0e68bcb0c9a158c58542ad800a01ec03a8b531d8a2f1402181e91776022c5e685850cbe19743308bbf055a0b941a68a7d17820edc1f98a6e855b001403d807516a63b145e2804303d22eec0458bcd0b0a01f45de806d0c2e182c5df831505ca2f1c08e8b87010e0aac3448bb68557008409f8fa703ed022e002807b0cba3cac2e44005808605e432f865d011600145d68e7901b62ed2002c005001105d632f866101a70b9454040098cbe21c2002c08b02ea010c0f4865f0cba001408781110226116406982530b6a0b94039869d0d421e443b586b90e060ee40048e790056033c15580d5810e0352155c2e50caa070461b84a91cbe0c74190858306120a9a0e0c2e50cba19840e040cf973212ac5cb402b988212ac337400983d2094c1728b9505420c82002c08b0086197c32e8317023e047400480d3000a0aac0158e7901b63e4c17282ad07d6033a156cb9d08022e5a015c11d023e022c02181e917862e5401580870d750aae0f48bfb01b60aaa069c0d3047208ec60b80db1841034e0f48bf717f6036c37d400580120c5c08e811f0116010c0f4865f0cba01cc34e87910d721b540158e7901b60ab406980d5000a021c0fb8ee91739034e18b8009055a1a7c3c086af0d361e3c360811f09a2197c06982e518622efa156c69f0f021abc34d878f0d82047c02181e917ee2d7c5dd402b972a2fec60b80871f7d002618b811d00120ee401580cf855a2f32015c04303d2022c1558071019e0344074817501d603b401584011eb62e5c5bf8b63185a3d147578bdb040e008409f81f10dae1e0433a86af001602f41a481f5889e0e32015c0ed00e2033c068865d0cc219bc7588b69077a0ed4103821f14de07d45f0802b0dae0b8e3c0867485573de42008c0480130c5c08f804303d21c3400480ef8df630fa004c317023e047438680d101d2022c0ba865f0cba01cc34d869d0d3e1e3c3c887810d821ae436a871d0d5e1c441558e7901de2f347ae8bc5001216141e181f507b20154103806916a503be06780d101d2047408f808b02ea010c0f4865f0caa03bc07580ed05c602f47de844f08320a7427084e3025a161c38985830b0a0a9c60c47139ce63dd22c3c29d0caa30843378e730b0e0a9a171cb6b169e3d1417142ab81d22f0c07580ed16fa2d847a28eaf05562f62388c04303d201cc34f87810d5e2e348028fbc8e1b03a40458175008607a432e85cd01b62f0c5fd8c1701da08e45b08f4520023bc45ec4317811605d40bc804303d2198412985b5062e04841dc8161047601cc34d869f0f1e1e0436086af0e1a1c445cc8c2b178d1c46386804303d2022c1298179062e04841dc8161047605d42da865f0cba12ac3888e79178a3b5c5cb471181162f0c76b8b948e1b05e402181e902ea022c2da8253062e04841dc8161047601cc34e87910daa197c32e80e901a21c345b98c2e8e1b03440748179008607a40ba808b0b6a094c18b81210772058411d80730d3a1e4436a865f0cba12ac3868e79178a03ac0768b7f16c63d143898eae8e1b12ac5e18c2d01da3d6a18bc04302ea022c2da81e904a6197c32e811b08b20b9411c80730e221a743c886b90daa0ee406a800503e207dc1038317185e310473c870c862f010c03986a30e8e1db4350876b0e061a6c3c78687011605d4255866f063a0cb41308267062e173c2aa85bc8b6b197c32e86971fe230bc80e85b48e2303a402181e90116094c08d845904720b9432f865d00e61a7435087910ed61b5438183b90e2230bc6208b73978e39e407580ed186e2e045b285851d5e081c0fa471188b208e4172865f0cba12ac337831d06662f0c73c83148cdf197c32e8eaa88b3197c32e8c17183a39e42558c1884a73de42558c008117022c22c42518b0a3062045c65f17be094c3308a8117be094c608808b04a219bc08f8f5d07d62e42337cbdf18221c441dc8b730cde01ca5b9c25117be2dcc0438c2684a32f7c60883b9019e094408f866f16e92f7e608808b07720e0402181e90cbe182c32e861502460444089818517ee30845f48b9108f2116c60c858509562bb2129c2531822022c38883b902f2010c0f48ead1dba01cc72383810cbe182c30a847902422f7c0b04edd982205d434d869d0f1e1e4436086b901ae021c5c3812909c60e8420885eb17353ab61298c1101161c441dc804303d2034c5b980730cde391e08f8c3f97ee08ec610466f808607a40bc865f0cba04840b0823b180212ac5fe83d706a619ba5b9c08b0cbe1a6c34f878f0f021b043578b7309a2047c7ae8c319dba1a2a5b9c69f0f021abc34d878f0d82304404581790cc204845b98c271857049c7778fbc984f304432f865d173212ac5cb8fef07ad304604587110772010c0f480b902361a2c5fb8c21047601cc34e87910e3a2fa477a8c1897d3022c32f865d07ae0e6c1a98c1484a7022c1dc8381008607a432f860b0cba185406880cd17d2048c0878111022606145c8847917ee308422d823b15da16141294be984a2047c1dc825102c2046c1c0804303d2197c305861508f22dd45efc23b17af2e34600845b15e52dd6128811b02ea03a4045871100e61a6c34f878f0f021a1c3578b7301da)))) (q (q (q (ReplayFast.packedGroup 6 0x43c08e82e31e6a012c007802d040a0c5417281750cba1984255802b178e2d942c280ed119d0c7632f865d0cc2284c507858500550c565ac8bbb0e223002171c0050cd2394c5a18b2f02ea2cd47e781070e222c9a155c2a9034719847d7418589521a6415281a318322f9c1568c171ea20d3c29182ab1722021c171858517ee1ac47e18bd5004e002c33887910d3a1c3c0398f1d00ee0612171c2ab1722185c30582c317ce12a41568c170a46184c2a6865d14990aae5f384a9055a305c291860b0c261534334865f0172043c3458bbf09562d842c28bf70d623f3c076810711cd068e30584a90c26153430b81a317da30ec7a78b6b095230ec7a7860b0c261534334865f021e0aac58482e501a22ff44768fcf020d068e25482a50c16184c2a686990cd2185c32e866117b20b0c18e8113065e0c540f28fc31f9e08041028107040e04ec1a481a317d62e2c5dc86b9179e0d3c04380ed004e01dc00582e300ad068e00282a916562e545c38b89169e2f0429180771736068c3554349800a0d341a48beb166614745e08bf086930d341a48bc11ebd0d3632f86611422290406888c08693001459e8b27165e148c07688c0862b182c309854d0cba19842c38b7317820c545f58be317e20b942c28348865f182c309854d000a19a432f866116922fcc5ce8c3317820aa46218521142229047e880d11f9e041c460431d8c2e182c5ec82c30952184c2a6865d0cc20c74386832f178208041a6820497b3182c25486130a9a185c087811d0e1a2f0415d834303d612ac5f7829f17bd2dae1618b6b172d0c56154831505ca2e325b9c65d0cc22dcc2c1c2e50b05161e0028b3505ca161a197c32f18012f2e00780509787184c3058bc2869b003c1a68bcb17b10d3630586130a9a197c1a68bf317d62fbc5f884ab0a3a29021a6c6150c1611e432f8bdf148228ec7af834d18652f7e2558c411ebe293a386c60b0c261534002865f16662d2459e8e530e192f6677981ea85c70b8c34a405b9e7a016a474c00516720e0432f865d08b20134017802d1e662db44744a6f853e29ba5ebc175179712ac06782a917dd29be1508b8a862b197433082a9172a2e745ba83148b0f001432e866116662cac2c38b48863b0b9453784ab063a31025e1c04d03ae1512129c65f04a629225b9c6130c162fec2a68b73149d2bb630b860b0586001432f866116662cac59c8e5315d90c762c2831c9783075c2f58576976b3b1c5ae432f8c26182c5fd854d16e60cba028c1d700a12e667ca85c48d531dac3544b81970201ca5c9c3fd01b6305a5c0c69b0d3e1e3c3c086870d5e3bb40234b7596ea2e725bfcc0d17ea16146094b7d89de11d2487d02d121e2fd25bac58517192dce602852317c52dae1548a4e96c32f9c156865f0c26182c32e854d182e148c5824b5f9f620d040f5c24503d52d5619a81ea95db0b941548a0e94fb197c5874a7b9f6604b253cc34f172529be32f866115011d0e11b8eba8e270aa4524471181da2d52386c52316111bee38786d58f221c7235dc03900c91ae65f18fcf16ad1ac65ae8fcf17ed1a26043866f80e63c0c05e45b58cbe19741eb45878552160e2c28a128953184c305865d0951135e19a8a66895317242e685e10a910fae1548ece87730ee40218bfa87730e041fe83b8878708cc11e8be48773010c5fe43498a3a2a1a18ecbef1882184c305865d0cc230bc2a683158a462a1a156c16118410aae61d86130c1619842a68f4f1511094614f8bec82f32d8c11480d3841a3a32045cec300e5010e309860b0cba07a42e485cd0bbe1522002c65d02f2001403e807500862e9c5a88ec51f462ed2021c00500ea01f4021865f0cba198404581110226034c7ad825105560ab418a8c1d186e310417286b0862b094432f866115020ab4021800500fa034c155825100ea3d6c04581130222043c32f860b0cba18541728b91184230642c2831508e63d5460d431581160444021800500fa0ab4172807516ba07a47e284f9081a10441f985eb182a0e9c60f42ad8086034c0f48bfb055a0e341c983510a6e2fe41d38c02855b010c00281e90116044c600810f171a021c128806f089e135c3a187810d5e02f2155c65d0b92036c2f18c0a84a3001403a80d31eb6022c0898111021e010c0f4860b0cc2185422c8253063a0b941288c37055611cc61a845314f50aae069808b000a01f403a8f5b04a22d8c60684f9081a10441f985eb184a0e9c61c425181a6022c0898043000a01f403a8251005607a4129811103821162128c65d055a1722069c08b02260444087800500ea010c0f4865f0cc20c54155834901a609421a6cc4108b62e72128c6150c160e0423c865f0cba30745c88c2116ba116c762825115d90d2630a860b070211e432f8bd68557185404581130c16043c1c084790222001403a807d008607a418b831d06920b941dc834d09560aac60743b987723b145b243b98cc2401a1a6cbff186d0aae02181e9000a01d40458113062e04441a482e5021e0c74043831500da0d3c2558c4116ca16141558bdd038a3d140988fac869330745ae84ab18450c760678ec5169d0c5e6008b5909563b145fe43158c2a022c089860b021e0e0423c8111000a01f402181e90cbe197433085c91e460c542f18fc5181e116c53c4315800a01f432e85c90116044c03a82ad8bc6) (ReplayFast.packedGroup 6 0xccc18e4043895605d432f8bbb06662aca015c043174600ac5d48ba70c2e182c1a0825281a70ef45aa40518a363d2a021c02b00a2306410081130086001459c86030cbe185c60e84ab04a2396433b8bd5052a2dec14787f88087044c0028b39180e19743308c1d0682034c5fb8043040a1734298800f028a06a2069c3ff17ce001459c8141065e0b840a081a509560ffc11886030cbe185c305865d00e6034c3558eb70d3e146c103820d0f02170c5ae86cd0bbe3af475d864d052e0b1416689f2865f2f9c0d28231000a2ce432e85cf0b86146c35582e180f22ed2100c05117ce00ac6038231177e01fc1008f9300e61a6c3c786c10dbe0ce40d282550b9e0aae20884e3025909461568c070cce17b460f85d114f908066038bbf17ce0ce40d28f5100fe3daa069c65f0cba19841ff84ab1d722984557820703da08045fb405181a6044c028421d8cba1984172832e80a300ac30b860b043a014460682bb04a20a9a028c21d0056185c305834d00a22fbc129c2bb06620a7c5114245800a2cd47298174843b00ac1a041858b622c22069c02b068a034c6068bc5066a0aaa069c02b068a034c30b860b0cba1984122811d0586094c100820503ee08740c28bb9177a2e1c15482a78662288a0c2c2070c2e182c16181eb095a0f0c32a8661030a0cd403f8f99077a11642c084a91716288c15382e114d512a675c819d14460aa45c4445997e62f840ce8eb884a7185c30582c3068a0f0c32e86610692094c5dc8bbb179a2e1c154858284a707ac19a807f1f320ef45ba80730d421dac38184590b0a094c5f1445997e630141548fc8869319743308b7f1f8a3f62122c02b048a0d3218ec65f0cba19845308a6709560b8e2c28c408557001459f865f0cc22acc53580d11e6a23920bcc179005a12a2129c2a9144509160158345048a3b1c002865f165e394c7cb4245868a19a4083824500a22f1a122c33500a207c45b241f78cce19743308ee5040107c607688e48313001432e866116922cd4597858505ca135a069c02b0cba034c3308205028a062409d800f0786185c305810f0b9a0b0c28d81850096044c08780051666394c7b98b2b048a060c1548f24831300ac32e80d30cc208140a2813b001e17342e481850312161c0d4c1db009906260028b33165e3d647b983351ed50616007800500962cda069c02b0c2e182c0698bed17fa061408782c305562e5a0c2cbfd028230340028b3f0cba17242e68345178a0cd403f81791ed607c40d48c3881a719742e485cd0056185c30580d3021e044c161818503123b1c57641898226043c28d83c3000a2cd45fa8be318022e340f884ab0552300c1228f250352061a0c2c02b04a6061422c40d38056185c305834505c6047416180d303120b9476380050cc22ccc59b8b2f16560cd41548a0683e300b42c34189823a19742e485df0691034e01583450c2e182c32e85cd0b920b8c08e82c303d6146c1e186690cce198411481070bbe0d24172831d03122ee40698b56831305040f88f29031206a41548b9a83e3050436886cd0e8e1e0435186d703ee07c41de820d1efa01ca18ec6170c160b0c3308be5177a3e8418e8b5a86930f0c5fa8be317762e34601833500fe0aa40d48e74862b199c1148005166a0d2459b42e380560b8c18a45878ade0132290c331140d12a6002804b167d05e65fe8c0d0cce19840bc418585ca00ac1e1865f0cce19743308229030a083403c895b12be12ac1de8bef00e6050436d445982260d321a4c0050cc22cbc0698b26862f1a8403942e380560d141e1865d0cc20d2418b82e5069a2d7c2558bc7066a01fc53383bd00e61a843b5870305c50d360288c0e862f014c18b8b5e869319a433386610452041c1a482e5069a11642558bc701a62d9222cc65f0cc229844ad8335041a2d4a1a6c65f0cc22ef45ad8c0f01da12ac46643498cbe2fd45ac8bbb180203b419a84ab11b90c560288bee85c70a7c7e4425380a230020c2cb6500a312ac5af402b800a1974330802b165a1a5c5d58205001e012a015c0050c26182c32e8661030a00ac59c869700a20b8c5fb405180561a5c1568be71832001459c81850702185c309860b0cba161412982c317220c540898f5d069200b40288545183e147c52643498cd219745ae810701da0a8c46143159722197c32e84590546290a129c2ad17ce001459c83810cbe184c305865d021e047422c88e903ae151460f851f1609068e007804c8057061400286170c26182c32e86610d2e00ac59f8bed04a60b0c5cb82a903462ff4171c205002e0c52129c02b0cd2043c7d88bc504a60b945fe8fcf16c6041c07682511189094e3308251142900ae34b82a5030a19a430b86130c161974330802b0586094c08982e31f863f3c1028107002e0c54002865f0cba2ccc5958b49165e2cc459382a90802009c076807711863cfc1dd88be85c7094c08986170c1600ac16186970b0e3b1c171432f8b0a3f62171c6170c160b0c334865d0cc2041c17182e5065e1614739834314cd0cbe3308bf3179a2da45ce82a9063b03b445d42e397c62d645c68bbb055203b446242538c2e182c01582c30d2e06141c086130cba19841298205002e0b8c18acbcb0a8a0e3a171c0050cbe2ccc5958e530e25094e12982e517ae0c72129cbe3171a0aa4129402b8d2e06141c0865d0cc2)) (q (ReplayFast.packedGroup 6 0xd0433381eb077a0eec01481e9038e243c1138245019e016c5db8bbb06620a84104894a80b7243c30b860b022a0af47c8834100b603e403940cf8cc22ef45fa82a102e901ce1508072805300ac30b860b022a0af47c88043068207ac1de81b50336034c32e866114de0f0c067802903ee087412881891dc601ca0c4cbb916de3bf40418efe80e7198403f83351d7201cc503869f03da1e045bb86af0311094601586690cce03e478a83fa843b2ef41998a2283ef04545c38b8f00fe3fb20dac02b0086034c0da802a81a7185c3058115057a0d040028b39166e2cac069823306620a8410e890703d206945994029868a045430b860b0586034c0cd8f91078607ac1de83bf077609140fb8bbd17722edc1548eb51dfa1b443a386a30cf601cc03c9027010600a20fbc3c3022a016c07c825300fe0cd40398eb90d36081c3c78f370d8203a4093405b84a207dc02d83351ea63ae202dcb5b17a62fd4108802700b5094e5f28b7917a63e8409e8ed30311091608a8b87171e2e2403f83351d72081c1048ec91719034e0cd8f91000a2ce459b810d04660d147ac8b2f043a0cd4764820701a63ae210ec115000a2cdc7ac8b2b165e0cd410e8b29010604645a183ff00e61a6c34f878f0f021b04357812d017602f414e84d303d508760028b35166e199c07c8b27045208344bb4189810602ea021c043043a3e440e58188843b010c01581150c2e182c15e8f910326068c0c4c04303d206220f8c2e3180100a6014800a808700ac08680428383197433082048313001459f80ef966a161434b8b48808700ac7c8800500862ce460c8be7177e06240cd81d103ae2f5460f813d0382079476486b104b601dc07782a5055a3e4c28f86aa83832fdc2c286970559062600281b51671033e06781ea808700ac08a86170c160b0c0218189009506d60268189805e19a432f86611f4905d61998a0703da252a077c65d1731033e1dd80cf054228b206dc0311cb5033e5c58b8706660a7c50b40439f220454002865f16662cfc5978b2b047a0aa434b8b490802161459a8ec91f863f3c1038b31164e01dc013805b07762922015c0050cce00ac0f4804317522ebc5968ba51756036c5d683fd019e2e9c0778175038e0d045d08227066208244bb4175974e2ea430b860b0682043c1988b85057a0a840c98907028606c45d040ef974e2ea40f48ba5047200145968b9f00fe0cd4077819b038e3e3475c40ef97522e7c5d38335068a00145968f0f174e07a45d286671742089c10488f31d3e06d42998bb2819f010c01581e90d2e2eaa021c02b03d20014301865f0c2e182c3338043019e2ce460c8bf701de301c0ba81cf038e19341a08bd5044e0a5410481790956044c60e4179927e2634169896c82eb033c01580430c2e182c08782bd000a2ce40d1819281df00140e08b38819f010c01581e90c06182c33380ef02f20b9406781f1039e071c3268341044e0624089817483131984606821d17b505d630b8603052a0b940c481750cc22f7410ec3310412254a0c4cc0f02eb12ac0ba40cf82f20b940778043005607a430b860b0cc2091408782bd019e0d240c4821d04a62e5a0c4c661173a0cc41508a06819f185c3058661057a07ac0cb85330226033c0c48c0d04a7403429041898cc212ac0c48c0f17062412122c0ef068107c6021802b03d2044c1224179805607a40778bf500860cc41a08bfd04a61b9a077c02b0d2e03bc0bc81c18396013a0bcc005167e07045a440ef805607a40028b3503963b6c01581e916b2001459a8bfd0cd2180c30b866702f22f4414a80ef005e3ccc0198b7717f20fec078828f07b622ba0c4c2a1019d05e60e58f0e82eb197c3308a6114fe0b4c4d940ef83960132021c02b03d20014333865d008603bc59c8c19180e2fdc0ba82ad0b0a05e4026802f006200b479982271ea62db44524179855a07a45fb8c07000a2ce4333865d039e071c2f68c1f17aa089c2e88209132105d66038bbf00fe001459c81e9121e197406d8b93182e17242e785df183e0e6460a8033009a066c0e386ca81df010c1a2802b03d200140778b3f02f22f12077c02b00860d140778175031207c2170c14302dd07c61a281e9121e2fd46028bbb080201fc19a81f1005a01340cd81cf038e300c2e886ca83e32eec334810703e22d62129c65f1eed05d60158043068a03bc0f4890f0cba036c2e485cf0bbe05d40c4c2e50312012a128c07f00ee2d6a0c4c6690cbe199c32e8661005e00b4799803316da0fec46688cf077623220bacbf517760ee4601807f00e61a6c3c786df201e066c0da8f0f17a103be0f480050cbe19743308b35166e2cbc18a82e503120cd406d8a6714c2172459e83bb0bbe296c5a383f307322cea021c02b000a184c30580430d2e03bc0ba8b3881df1a5c021802b000a184c30580ef167e05d60e582e102ea17ac12840ef8056010c34b80ef03960b840e582530bd605d2170c6690cce0134008802d00660e341fd84dd0819094e309860b04a3150c100c1a3032906a629b819482eb072c1a1826881df07a40028b4903822cd2021c02b03d200140218b3918322fdc5df8c1d03960ffc2558697055a03bc2c288e9182e29e438e87910d3a01cc03b8edb16b9010e01581e90cc2010c5e28bfd05ca0d0c1998a6a808700ac0f486970686010c5e38c0105ca) (ReplayFast.packedGroup 6 0x2bb465281ab1b812bb60df81a5037a325a3cbc4230f2d1d86264849308361d8253fc4ff0a2d29f622c85a3079d29e629f819894df020c0438cd094c300fc00c4a4d8a0a18ec30f42f185e207f2520c32304fe0bca50ac1170209284e4dc830b12c9284627d84c7081d283e465830914b926ce1508d6c932313f4289495b882a11f421a490f8cc613f47a44907898a19b2482c4c5088d02de21184b6816702dc00680b291e7107422348ed8b4219b2474c359071d1d96357876491cf055473b437f807a0de21bac37500220dfa46ec59b0d021762466c6790b39230e31a8e8e918312fc20e8448917f1ca43aa85110bf610ca45dc279053122be13c8296914f18f415e48a18836112a448c41b08911e8613b82988f3f1894336479d826e0d0a3cdc4c30f2f038c25b47918e5610d23afc6250ebd1e3e12f83468d2f1a5c2cf478982ce1c42300c6010cd91e0605582988eff1634336477d84ba0d1a3bcc25d06891dde0fc84d68edb195439e476b84f20bca3b4c0ab05351cbe12c834080571cbc01582a31b851d9e27f858a8ec302ac224475f8b4a19b23acc41709651a1626084b4824f049c34280568eaf0b9419047518a060f6a3a7c233066a3e7c026831a8e8f1324085473f8e7e37c41d28dec8e7f0e6c1cf8dee8e6f00b403247358bc6171a397c02b1ae91c962d583fa8e47074c7f2426184c2099c2f081de8e43108c25e84d909591b5e01e86d68313142c0c4471d89963a7238dc4cd0cd91c4e1ae835b0c3d1b4e11186d28e2309dc73b470f888a19b2386c5a309751c2e15180ba8e0f302476f47058bc20992381c5e90cd91bde265866c8deb02c405b80911ced1bce2d2822a8d0b3d3436141b5803a03b40da42e78d0a0b9a34ac057013a1a8434a46ef8b4212ea094cf6f025119ee33d87428dcf0a8c7de46e18996112236ec5e50cd91b6e00b83788db3188433646a9817a3f6c06b400b8d52002a36bc44306f51b4e1fa80668cf71b3c2e182d883e708bc37081f2812b004c04a829702e5070633d8598827f082409f81c086ab0d5c1aa861e8da3011c7668fbc8d9b1a1c160c6ff063d0ae615c86110581191632282da8d97101c77b41c1845e0702039c01100e511c623884728d8f08cc80746bf899e39fa002c0051ca5162e32b858a8b13195c2c444af8cb212ba173c65b05cd12ce32c84b285d7196c17542e98cb60ba235cce39114d1ade1838e2c8d631e243be46af8f121d5a353c7970e41161e3c085868d471e0437946a18f021a9a34fc78f16cd1a763c787688d371c2c37746998e161b7234bc70b0d7d1a463a8874e8d171d4439f467b8ea21cd233cc7510e5d19d63a887248ce31d4438d46658eee1d9a32ac7770e4519463bb87588b2f1e842cb464f8f421d82326c7a10ebd192e38387368c071d1c3b645ff8e8e1bda2e1c76b0de916e63b586c68b3f1e7c332459d8f3a19922cdc79b0cc916663bf85fe8b2f1de42ff400b8cf2002a2c3c675001506d603d81b4896319642584583899a3a422c0c6350c9d14863108e648533189414c44d78cba166217ac66105e911263118448896f197c25b44bb8cba167225cc65f097112d632f84ba895b197c25a444b8c46112a223c623088d1136311844c895319742cd44598cba167a1edc65d0b2d0a5e31282968537189414d43c38c4219321dfc6210ca10bee33082fa85e7198417940278766009a1dec6330c950ee63128e6c869b0d641c64349800a2d0a197c00516810c760028b3e862b001459e42e3800a2cea156c005166d0a9e0028b34854b00145994295800a2cc2129c005165d09460028b2a848b0014594421d800a2c9a0fbc005165907c60028b3883d700145a341e987ea19b20e0c6d303e506d67e080468313142400c41858b4619b20bac5ab044d03e607c80ed01d6338a07ccd0301e2350a077c23300fe0cd412740d385523ef2067c5cf082101ce00b817280b713e42084051834e1b62026c7470e09010e1518ece80570a7c1508d6a804f00a408b8f910052034c330865d065600ac764825d0b92070400781110236047c7e18fcf040e009c5e181610cbe010c0394027800a009c595404380521984069832b00563b240e0800f04b2047c002804d1ca500ae7c880290cc2034c08f832b0cba00ac028802d00b6010c5d585c904be013202dc02901a61984015832b0cbe184c305865d019e00ac76d80518052047c08882430cba016c5d18b9f17622e945d58b51046e3c4c2dc85cd00ee06b4028405b8052034c330802b0656197c309860b0cba03bc02d80cf84be075c2e480ce80b7034c33480290222041c077866100560cac32f865d00b6161475085c904ba03e446681ed114103e64c48b6c80b7016c5dd40ef8052047c02140d39f0e00a2067c54502c201ce0c28a7c80b7197c5f18b5901da22440d6819f180639645e8404389561a5c0f84027800a2cb45978e5316622c9c043802701da01dc02b80d70d221e3c35b402b800a03ba014c029008630341a086170c1600ac08a82bd172e40341538c18805300ac086802b0c2e182c08a82bd1f22010c1a080d3036a066c0148bbf180e016c5f381e9038e243c5fb8bd50b0a08241568b931e11016e19c80cb1f3a3e4432f8661054608c450e8a07077a3c2410381ed1d922fda014c1b5033600ac02180d30c2e182c08a82bd1f22))) (q (q (ReplayFast.packedGroup 6 0x38b439684329d5b0c2c7564ed5860e1672769c40907a530e632b8c390f313b3e0af8dc09d870b344b44ebf88b6339a3b3c1e50ecd391e723875a91f7056c47d4ebb84fe2904191863717a20aea75cc2c912953ade1918eb584be0d02758c63b057d2da62118b689d5b057c2b18dc09d5729041918bfa9d4318dc73f4e758c7639d25fdcbd117f53a763cc86af1d23158c5c44aa3946a0b1455143df87be2db428b4e8d8d5e2fd42894e89806e01aa743c611078519d61b6859d0f32304433a86af07be08445f44e7f8ae60f0a73ac56d078539ce3578be89cdb09fc19182f49ccb18ec5fd4d6d8132391a553c03700c928de4f08a37154d26866b689a09cc313fc5c146eb8dd60a4272fc8831cb72aec729c2d313fd391e33c843a94572a641628a2a942f0b2450b499f93760b344cf4e3985922952376c6ed0d3619e42cf85f7087138b632a83dc9c23233421d4def882a37b61b68b409b870d641e8460781c612dc3038b90946f0b1451b4dc18cae13fc7a34d8d89960f8c223841f083a0f5a6c5c6330a992eb613784191759362631c854c9aeb18ac3168a3e8e971d2c3234d6f802205c26b6c2d3059228626b5c2d31075350e1698ab2943b0b2450e4d41882a1ac269bc259045926f62128018934326f416689a09a370b344d14d05802a004405a4c2d85fe0c3446a48b5985a22d2681c2c9148533fe33c875a99f315a432349a7859a269a67bc47b1d2532be1b58518994b0f0c32986350939310e04d87ba884f109c30f4759882e1d64744843298830dac45f8784987f026c3d64c3b807e0dea61cc6af171130de16a87ce8a4b0e0c2924c3586d63a12619c38d0a991e4604d879094430b4c5104c3195720b145294c2f88fe2172616c2ff061a233a3b2c7650a2530ae1b58a7e984f1e143234c2585920b543e04c238abe2e22610c15b1cd5307e12e8340983b0b2451a4c198592202a60bc857090a212a609c2ff061a232a4dac9b50fe5304632b87930c9e1d9a510c2c91441303e31689aa936b0b344d548b5936a0c0c45a4c0d8cae27fa094c07b025102560468094981701e4786470780f61c1a021c1ab00852e5e1198b9685d70c041754c0780fe3b523abc2390ead0146118805081eb0c0c07a4bb3810a2eca5e0cbbf17812dce2608b72971b188c5c64c0584723eea363c07f0d8d2ff62618bfc980715444c8479789861e5a600c65f0cc2039c00a865d07ae045c014414f8a5a053a5ffc5911d0d2ff607184b897f709fc15d4bf98bb2048c121834697ef15c45af4bf58a9e0f0a5f9c3690a212fc6151818094fb29f426b4bef84f20bd25f6c1c51d512fae10480ee830304f40cf8180941f283c17e830311b1236e17e830311b52fa61b68a7e978b0c341878944966f2f1459b8d8a97cf13142244be58c5e18ac58e4be38a321dcc2ea4be1827a08f40c04bdf91360db444e4bdd828a05ba5edc4bd17b3107425b4bd78a0e00625eac81b10060b244454bd38a620e3a5e8c14b03fd1c1e3838fbc911f168c28483c907b52236446815902b6224a446c88d02be223a302c1430331053e30686050c2618640e6814f03292f3e267810a979b132c2264bcb882e10ca3cac79509d12f1e279866c824f01dc09346a989561aa25e2c0f301d633e25e1c4cd11212ece01280f1013d04a6094804687572ecc1d5466f80fa069c118869f0cde1a1c000804687470e741d18cae97832f0470783a91c212f061d283a71c3d2efe1cd83a1073e385a5deccbd072e32d25ddc5a90cd92ee6013831c976f18643068474976b18947254bb38ce21e322a5c23d07d5151e2a5860d0a8d2ec62658890975f057c28c4bad89fa07025d5c4fd0a212ea631a83c2974f18dc1e14ba5898619b222fc0b10535070631781c108bd2e8e0eb804e8b2b164c2ca8542974308c43554b9f827a08fc0c14b9d816a02bc2668446973714dc5974b99829e064a5cbc331037e0952190c2410641030604380c0972b0244007827b015d1aa604380eb0d512e4e3128e608e7b199439e4b918cc219b25c7c6290c8d2e3620d8b8b8c7a187a5c4c36b170f13fc2884b85884612b4474847897070da42b1851096ff12242af8b7b86d622fa218c5fb0862145a5bcc30f16d52dde3358b75820e041401a806696e70f2c1fd4b6f8a220f745b6c6750eb52dae02a859b0caa0f825b4c63d08dd2d9e13e80a705311dce357877296cb059c1124b639af20a7c6b74b6182b214625afc63307852d76466895a96b7125c4614b5986da14425abc36d0b3316645aac67908652d4e1dd8e308dd719443754b51898a124c4484b4f89fe144a257c3bb095d162e27f81ed0776162a398c69b0e611bf620e84b48a5314a430f42eb83da0bac2c486650df92d262cd86510a21054e32d830102a5175e2cd86810bad2cee32d815296732cec59c8d4101e233fa59dcb3b1b112d1e33c8434968736346ce80ed1a351a0e34184348f231e443cc4b41919a10ca59fc6470f0a2cf63aa867f0bea144a59dcd3701e633da59cc0eb01da337259bc0f11a092cd60a58194966707141704913828607140ca42e786d2244a0a9c1ed05cd05460a881530c3d2cc630f815305f12cbe0a181c903291bee1fe834f07121bec1e24b2d88023c9a595c3ff0d3d2ca611e8f2e8437086c0334b27843205140fe4b05802a293471b80b095db) (ReplayFast.packedGroup 6 0x1e6427f8b21125d11f633f874908fa1392590c859082e219c557c81b0d6309b431886b0925f2bcc5248adf04da18c46a0459f81c6167a258c8030d6e09e47ca829701c6026405589c509622bcc5ae8ade8dfb19c43ad46b7842e1adc557892f0df92b4631a83c30b02153c56889828dfb262c2c186fd15eb18d42c083c313c6153c568c4171f692abe7ec86b6931718d413c8f951cee0a5c1e180f712b71c8c1a346b78d6e12c4401892f86161fba47dc8fb128d12c613c8f95052e032c04c80ab10ce12c439d872b12b621623b2c4cf1e451ce64f8830b13151bf64c7830b13e91ade4388699842e19560718fd50c3a167e19282f48b073c9c4ff42178caa2bd44e286b71fba160c10b859f155e166c32886990dfa27fc4ca8b21058a29541b48ea1175e159c49746fd8d6e3f742c1865515ea085c2cf8aaf138a166c32886990e721bf47c489828e73195435b8fdd0b062bd410b859f155e27142cd86510d321bf477b8e2c8d332754568897b02be29fc37e836b1589167e57a86b71fba160c32a82171576271c7a886fd1f762aa210bc7651092271455787930e72085c4ca8b53130d085e4e2859b0ca21e4c39c859f0d3238c44ff8b2115fe057c25882c50196295413f8ea105f224bc0f28247042d38c61dd8e3113d63bde0af8ef6955f0c147b94a9597ea3b3a37ec635099a12547a783bf06c62a5232ac5830d6e2bd437e8654952b153c7eb46fd938a2c344c789f5159a0c1c77d4655938a26fc54a8aaf12da0c2c0af859b0ca219545f486fc8ceb0eec33a4f998ca2239c5f44f378132055414c4e4983920f0a3b2ca9b155a2acc55d89c70832134c7a88e488b071adc57a883b0eca160c4e288710fde21244428f3710b11d9657a87ef04f227141838f991fb51ade26786611e463f74444420b89fe175410582130eca16222ebc3070b3e1a6435b85850bad3f763f78af510762714183867f0ee2157c71a4be38abe2f8a7edc7930e7221c425888669ebb3d7416282d10f81162627f85889fb3137c3cb4b318cc22cc47864af581c63f5430e8f0d001e3a0c215841d09860ee457a4fd78cae39a45c34fd581c60bdc3cd44b98986038c5f782f7022212e47e9c3ed020d3f460ac87be8ee71dcc2ec4fcf86d63b6a7e6c5671dc53f2e1b5855f082e3b8a7e4c2c510153e4e0718f929e93105c7a44fc5887233fc5c34fc38aaa264237ec36907ba29fc1d9815f12d225b426680e30df93f061dd83dc9f7f10547714e739ce61e627ddcfbb138212241b58f251db53eee7c4882a8ecf05541dc475982b23ec2332c3bb06da2f2c3ac872d019619943b382f89f6b12247724a9f953e276249dc305127510b63308f0d05f2004c2164fb38e260e52216c017085a05427d8c36d17963ebe67f85189557195c1b68be90eb6194433c859b086610545554fad801e004c51d4fa9820a041c01a80b49f4f038c7ca4ed58cae3b5279bc279060e1e4c39c8f991e6d3e9616788069f4719e47a445d784960c1c2eb4fa1884a187a7cec7991f371cac7a44f9981963e4a7a4cf4908693e5e04c8e949f2b09e47c9ce8307713e46241884a9f1b2aec18389949f172acc183898e95572aac18389849e93026414b4e2d93c612247164a3b816a3e1a518ca3b058e247a48cca31058e246279ac67f0ee22fe43ca4e859f0e00e40844a9f9e922a7a273c4351e6a139a528c24b0ba91dbe326876e9387050c2a449a78592294213ac657164509ce1b38e84813b269c4e1400b886a09d4139800b013938b620b8e2d077627fa7c4c417077612247164f8780ce042279bc4171c79271632b8f3692eb25d44e2830712893dae4f789411db539466078646982f043c7284af5816a3daa570c8790912215a56bcad70912305a56bcad7091a2bd256bcad7090e2b827c1c38d0a8d2bd623f8af49f0318b47bfc629149d3df606e8e6c927724ec18389ba9ef717242a14f7984f23dde05582969eeb27d426989ea9ee7271c18389469283250418389c09287250c18389c29ed70bd47b3c11102093d960708f0c9ebf121c42e4285850a0a1c00c4f5d900e0b1c3e24a1b8c5a18ac50d4f599eb20cb47838f5b858a20627accf0710713d5e32c865716153d561eb83fa9ea719643c987391c620eec4244f51860a0c2c4bb4f4f883612542234f4b871a152217bc11f05ed3d261628a309e7f0b245244f3d8592292a78ec27f1e392fee1918a410c7a2fea79bc659161914862b885209e6b026409181049e67057c1858e6a9db7196476d4f3184fe18dc78e4eab8c763aaa795c32306853ca63168a549dd33ba45574f2786161fa2792c305061625c2791c5a70db117e62fc82908dd316a45c845fd8dd217f41484f1f8616266a454c30b11513c765fd82f292eb0c1418589749e3718ec283861e9e2718e42514f0d83fe0be2783c2d30592201a781c563091e144c77fce430c8d23d60af88f49dfb188c2d384cb17213bce37486af05223bcc28b437f897e10741bf4efb82be1e6477cc6af1def0da453f4ef58c72187a1bfc44711820d4c1bf4ef386c602642264eef84be076a776cecf1305306660c89e29dd30b145214ee586d63b8e5c48b5596aa1d6a2cec30b0b393b7e1b58b409dbb12241b584329c9719847254edb882e2d0276bc36d117d3996191818f1cc9254616489509d9f0c2c7674e2d86da)) (q (ReplayFast.packedGroup 6 0x86c5918b110cca2b4a10dc00b041612e434c81370992038c10d4917841612e442b4915801604dc264821b9e1a0be4083800f04360d1a34cc27515d61a6448a895104ea2b4c3328acf132524560f28ad891ff002c26480e31f5a3c3234cc00b0992038c34c473b86163f3a39cc7391236277c1638a348e731ce448b89d7058e28ba39cc4191306278c51c891d0ace175e31885d689631ce4258892314860b1c4f744b1896228c44f244b186d610542198ee30e5a194453f84b10ace23fa39cc91913b112e625c800b0992198436c85ad026e188438183468973221439c80e30016132433086d90b5a1cec35b84b9122a1994549893b1f9d245654e89d7058a28bc75082d1122d12e620c8739019612e43328a9b13aa0b145168ea1122a0dac7e646b78d6e2b544c28ac713ca057c55546b7959a263c56f89f506da10540af86b68e771ce407189270e762b6c3328ac88e771ce406584190972199442444b993062b1425c8e3d1df21cea493cacd15e62b7c1b6841508663e6439647398016132434cce831e1a39dc7d6420b8016082c204869885ef037417b46999106181e5818aeb164a11f620a84b2885b169c00584c909b6181a105c20b1109084e20b84330e5a1a0476d82130bb1082e005847d085a13243308f2304151a2e005813709923e547d445d789fe057c1368698841719641058417124e18cc25985d68417002c574820b0abe18cc776873913c510b623e842d15ce2aec32789948baf2bc458d442d8cc2002c2648f2308fa10b42eb868a924f0dac5fa8ee28d172afc4cc864f860e3f3a2ebcfcb085912ce1b5855f1dc510b6330800b09923c8c5748659085a18cc105c98304162b8a216c4a70c4210b4065865913062aa456d8ed508321a2c25985d7097305540af8e7713c511f6330800b09923c8c25c859f138a11f43198b0d15be193c5778b07082a2bc2327c64f131d11f64e28ebb08fa21aa39cc1371cee0d1c39183c288fb1f8c27f8adf0c9e29145778415124e1ce423e89f0924f0a5c1e180990a9e0dac7e2464f84162bcc584841517ee249c0ac85611d9e2d3c32789f489732bd425c46b1882a3b7a25cc00b0992198436c84b910d613fc005866109921b6425c8ab3138a1ac45eb8305125e1e625ebcab317ae2fee20a8af297af1f8c76a8679086a026414b89f48d63002c26486610d621b6257ac3291e611ac656f84b98d62002c26480e3097204cc7d44af186d615547714acf95ca2ae456783071bd92b665788def1595295e2cd8651168229fc5724951882e106456c420b8aa216c4105473d899a1122242c73d1c79085e029810a8017295c57a8217001609fc79e4217801612144a8821704fe38e210bc485042e220a5aecc1d13bd254600584850dd709e43fe464382be0c2c3758a7e890b295c57a800b04fe254476786430909295e00582791005295631c861f13ff14145eb49b59e3600623b1c3710899002e005887a86df00fc1bc8365802e05ba005c88506de085c005836517f62f521b2c7631ad62bd2005c00b0ec60d9457a8d6b0fde0c2c1648ecf0aa615942ae89b5147e2bec7328920936b3d4c77e88888ec70dbc4014365936a0d945fd8763136a167c79f8af4890b13fc4ff43658016121457a836506de2bd44da800b090a1fe44c78b0d15e6057c315898b0592154c5248eab161127fe0af8f02936b002c24287631a862bd23b1c36f001627d4242c41d1fa90dbe7bb800a86cb121442d41e595620c1c4c640f782c605a400c400b95ea079442c80f70ec63df44da89c5091603a427f89330ac63b3c4fa89ab1ca2105c31687850f063b8c2cb872906ca0dbc005476381ee2bd442c81e501c639b417c8e830ec626d652a82c913fd1d8e7ea84130ec63ed2499c951128d1d8e0718e6d15ea153c2ae85650ec624cc50182c914ad24ce5e88eee8ec7240c164890a81ef21640f28af51f4e22147be848b01ee0ee40aa898b076718b440d40f78c4a122c2ae856510e219941d98e771d060a5c07b878f11110ece48a88fb1265079657a821703ca271442c83b317d23a7472f44e785a627d2268cf0713690ece42c83b3091627143cc872b1e9221c21d9cf8d10b23e2c20b848b077205542b1876283cb2bd40718e8303ca2aec1dc8e5283cb2bd45ae848b01c60be40f284c30cae3e4c5f4879918221cac1d984b517fa104c26884e697d33d447b94b5d81c63a0c55483b916a70b4c4f14b21940a3d6c5604aff86da391c5f44af5842e222a50ec42514991e4e183855d11ce37023b3c76705a6346a3b3ca1d137d1d8e5a7864f9f461d6a2eac4171f3516261b68aaf1e6e10ea107c7671315082e105867f0f2637043b8864f0baa08242c4420b84161dc43aa8763169e083c2c44ad18c62166250bc15f0616285c5108aaf8cae39ca4c5c6471c862d3a4c3c7550e522d3c79b843491f7169c72548f582be23ea3b6ccff14fd0f763b683dc8d6f2d545f446758cae19d210bc21710f51ac60098f648d33165c3a98b4e88fb1ac43cc42178d32271410b847d13161adc47a888509fe18d43cc88711d1a057c56848f593fe2bd44fa44b182b623d223ec4b10d6e085c75d869908fa13344e2888509fe1e64590898708322aba4c3c98715fe28fa590c98f14922bfe0af826d1d1a183c779447d9d7627145908b0d15fe2b9c269847c9643) (q (ReplayFast.packedGroup 6 0x82a258c85708fe21920f2ce810ed5027600584b1026e3cac04e81e50593200c164881a85ef04dc17b446f88ea047423744b1896235ac04e44b183ca200a04ec09d096204cc00544b18016132417bc2f709f510b6264866c8417037400584c90cc204cc10543df8a4a200204ec00b013a126444542758c223a3a10dc351072107a60f08f1703b507967bc809c82f3155458c409d813a3df404e81e90caa05e40f28b5d0c860dac2c18eda83d302740f48179001604dc0f286251efa1e3c47d8fa7043609d4216894f14520f7c484442d859e1f3a1efc5650eb109d652182cf1245086e7be800b026e1e3c51a82cf123507a604e8f7d02f207940f4827504362d7213ac9a713f5086e794855d042f310432341e982f2002c04e81e50992198431282790f3e16b42cf8f2910a621ac20b81e9013210d433c878d0c8e157444041e9826e13240f4810a82f3002c0f281790c3a09ac304827904fe085c25c8275126623ec1ef821b06160b2433a8a2c8437105c27f86571356086c4ea43df8ff20c2c0af82c9155e289a13ac27904fe306210bc6610016132404e81790c1219b413f82790c3a04dc0f285ad0962306449982171d5a09d20bcc09d03ca05e47be859f1832199410b4275882e12cc501421794920b244fa4213882a247a0bcce7701ba3a0a04ec1e502f209e413f85d5042e13fc32b817904fe09e4304826b03ca027447d821304ea0b4c32b84ff04ea267c1b683df127e24d420b862d0b310f7e18386750ecd09d613a8a171d7109d64df899d1376105c10dc62d16ad084e30488fb0435027610b817904fe09e40f2821305a6251c16985d70139084e0bc827903ca190410989c6842f07940bc827904fe26820bcc1e502f2214c72d87e915760c1c7c989c504ea21aa0bcc21703ca1a2c27383df085a05e45f48fce82f319040bc44e78b121a2c327858903ca085c34583df085a0f7c2734665882e0dac2b18ee28b13085c34583df085a2acc332882b0812002a1efc62511f60f7c7c985890fc619943ee45898cae0c1c13a83071082195c466858887bf3e4c31288fb07be20c2345c21703ca1a2c5548b5303c910b621688fe8d1720b43ef83070c4a23ec27f86570b3619445c1883c8bab175416682d31349190e68189ee8bab28844e043df8cca20aa10bc1e5042e0f7c0f282170baa2d4c72985d705a6251a2ebc3070aba30e22eacabb12ee157476789c687bf2afc1698a02842f07947c9821710b10bbe07b8e7684eb105c7ce4217842e09d43f5821704ea271418387990baa21b213ac8850f261fba10bc83715763f2c559420b83d2041a0f2c00b03ca1874135860904f209fc105827511f60bbc09b8217097228141ef8a53058e1e3c49643df826e0f7c1b5876d0a4b057c4cd43df948e0b1c3c78924842f002c09b84c913022b9456189e102be13fc25c8add07760da432183df0132085a25cc4db0f350bbe30488fb04fe09e44ba821b146e0bbc61885250972266a292c98d0e562b2a177c97505dd12e60af876d06da28aa13ac1e5041609d2177c9d313fa251433a89f284eb09e400582750f2e2bac17784b913261cec58544b980161e5c1778b11082e0dac259876d02be265a177c9fd14023f2c4f941e9899207a213ac27f04f209ac1778aeb04ea181c4c98afd0616057c20a836b14ad12c60718fd309690bbe4f089fd140227a44d4865709fe1492109c27f1eb1082e0058b5b0416002c26486610db216b413c82870c12084c09b8fa905de0d1638183448427082c00584c90cc21b642d6821304fe18441e185731eb9084e105800b0992198436c85ad04fe09e4143826b181a084c09b878f1f52038c25887390ffa105c27f84b8842709e41058c0d042627444f389df128237ba109c20b043609e4606827f04d613fc10986b7082e12e64ea89eb13560db4568421b84f20a1c30e800b0992038c25a83d1002228ea109c27913c5082e0058b5b00160a1c10d820b04fe09e42eb86eb0426271477484170971175e55189de8417002c143820b043704dc34582ef0685082e304800b11f609fc13c826b0436082c2eb88e7122e245434c49178c222a522ebc5d7101e0b144184915860a3f3a473c41706d612cc4a18eda8baf13fc32b89e513e2268c292c4150c623b2c611421b8c1223ec13f82790426086c4b4893d058a2532277c5b10a49086e54f87f51f92195c54e8aa5143210642af85d68427002c105c4c90cc21b64308861d01c61e6c25a83ed020e13bc74741e58416086c44188e70426082c10d81e501ba2452395c15f155d079600587971eae079433289790c9e2a620f2c1e5131a2b2c3cc8aaf0e56057c2c489f291cf082c10d88568f2f13643cb42138416086c48b859f0426239c572899316161cec4fe48e78426245c2cf800b15d61024588841706d612cc3b6899702be2802109c9170b3e189447d88e715ca264c5858b1f0abe0dac5e582131f5d239e48b8aeb0016167c5888417099219843cf813707ea2f3c04c84350e5a19441b588e714fd245e7ec8857122e264c55c864f1615245e7ec8857122e169c3308bb5162225d47e7476d8eda2f2a48bcfd9122e215a48cc36b17c5245e48b898d1f96265a48bc275122e0c1c58884171dbd245e5588fcb15791a664b68fcb12e512e61b58f6b1e4a2d0210dcb5b0015082e10584b9122e) (ReplayFast.packedGroup 6 0x15e06a801d00ee0cb409586c50d863db47a68057040e1ec41d0801d022a3da408b80d715622aaa06bcab11a65035608a8f6906c631746958d59003a04a43d887b90ad611741d5408996a23da403b8f1500a6268454f832d09c62abc09586c50d861b047758f4d0112317400e805900ae03545ed8d591c9a23bc6aa40d5840e0f6426284ed023a11244608d2b125e03540438d550f660b7c1db83b50b0e1a7c09d81e703fa352a044c32d00ee2a7c2718f1516a22abc09586c31e9a1b54775805313420c641888707011213b408e8aba81132f6c6318e4d0806317c1a784ab078a035c06c80010112054c02b470786320cb403b8a9f09c6131478a8b5102462abc09586c31e9a3bac3628f0500a6268400e8057023e13ec5ed84991c9a1c1c08d8d3111de34b2383c3a1073e035404387070cb60c0405e86311d321ee218cc32d00ee2a7c2718f1516a22abc09586c31dd61b0402989a111d62ae455984ed1182393455d839f1a9e357469783fd01aa1c1c18c869e9577318462784550f612ae655d808701ae129c7268ab909da2af4630839d18c92af61cf83a11ac12aee62783a11a6523ae54f8f1516a22abc02989a1023a2f6c5598e4d11d62ae655c83a118c612ac62f4ab99ac612ac6af4ab3865a01dc54f84e302561b0c7a686c51eda3c5455c8ab318c52ae6196807702561b04201869f15723164119823d048208e462b8c5318ce31540a581cd0a66065255cc32d00ee04ac3618f4d0d8a3db4559c01d00ae081c558c123067e17ac132819b03dd2abe7b480531342048c6288d39073e34ec2768d3d155e046c1a14aaf9a522ab622d87b09557358c22d8d5a9533131454c4aa382a207f254fc4c5024603a43118f1501da07dc54eca7b068d2a6608c84fa952b3dbc0234a938366011a540cc691ace0e7c6b241f7980207da53dc66d07e229ae381840e868b103c192834494b3003452c4a5785660cfa041c08314ad296600a837894af03cc01286a58d4a04b205dca7b0175294e1178254949b36f42c28dc6949316943324a478296064a05ac02f016929160b682e1148709dc01d8296947720ec43d81250f75139620384e48b7f101c2df4a379d8e076251ac5a9044d28c61e58684945f02340644173807e05ca515ce871ced28a6282838b0a9115762ae8a27967e17c42f78f46944302ac74a4a198c3a184423949858c4a261250bc65d0b461b62500c55d06d6123428c8e4319f127f6281854493f70c9c19f43ab8756191a4fac3cd095927ce71981da85d33d8417449f1807e24fa4f7c4bf17b11bde2d386f693db01d400e86d093d312fc33649e7813610ea2cbc26b0b2d1a0e341864693cb16a412e85ec8eef16943bb49e18a7e06520b8ce9502e101461518050892f18d424b49518b4225422ebc0610bad277e2d18b7292f312f44bc48f3897e23ca4ecc01716091b2e12086ca93af0a7c5f049d384663e7c33e8b9693a3148c5968f2d030d060e367868d008e000c0c143d1881217041e849c784b6059c0f14497892e0efa4e0c1671ced26fe13e82969377055428c49ab8cb60c0c33f49a982ce0ee247fcbc1196623fc66349a7818a0e3c23a47dd88da1f724d2c1370f1d1cae3958deb067236722eac4c30ba9268e30d860d0579268609b87468bab175408c84b4933f18ec2a4499d8b82081248bc9171581265631e8fa089672f9425941a19b76331c0d08dd0931f276c5e589ec931b3e943e2498584ee29324bec2fd126d25e626c80b68d4b1a9404f4975855a1b2410e496d8cb6195c54549658cb2196c54049518b82135a213c639084d253e08c811f05e9250e32f8942929b25346e98d17042236c24a6c94d04120854689494d9a1a08346d6494388da108c5c544b989723e0a4a0c2fd12c91b2676486c9041a0a9a0a2c145040524fe1a98018927b24d4401493b86020bfc4a3493585aa1f52499c25d040a089a2dac5b5005124be1af83ce925b1134493c61d052d249615f811b0575248e20480668fc71f8c4cd491f88b61a2248bca9106262962172c2e50f85245616b87d492130b3448548ff873232ea47dc65f1749239e06f84b6919b0c041838a6a90d718ec236861e90970d443b64841891e3d7a3f1cb2303da2a423eec63d084d1f060fe84ba8f2f028c00c476d84f609f400c446d85021db2232c46d08ca187a3c9c59915c11db614180188ed731d422d8cbc8417082c41c40a5899a38dc00c80a508911d9e2c18ae08eb3121c406473b890e1fda169c83b05a6222a39ccf810c8d1cae19883331b351c9618988288df712247c846eb90e2134c43346b790721a6640c82cb0fa51a2e16682d70f8119d625586fa837f2bb40e181bf035a322a332c4c90db1195604880930c3d175e26787248bab130c256458993560b3c48144b38c522bea17bc85908fe219a105c4b3090220ba06ec00b0992027423d82f7013a082c2c480dd0bae175432a40dd8c4609fc06e46558c860b4e16988028c87121c55640dd883618f406e8b308baf082c4458cf70139175613f8f768b1302742c1809d0b12082a2cfc55f1649139e27388528b1311ec74984b10c7a0ca478e420b841616247bc84d08b3312343ef4589841602742c1c48d10b11596243848d10951496246848712f912ce2438a9c841712cc59086210415139e23f8860897318e42a244b38c4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44c6688ce7080e016c0108cd5038a275c03e8cda80b7044c6738407021a29bc668824103363acc03e8cdb039a33a415085b30d6601343ab832119b20b7c1d4814b03fa339412d805a872b311466e824100f6155c67481cd0392336c66a833500b20a84366417b823e339c0bd8c45027a1a241ca8abe82f7101c0e781cb19d2336c11a85d100fe05ea344c11f19ce101c08b8cd114de311403d813d123e1a24670413d846a267409e41a3853a064c52381970286336466a823b155a0e540d18c44955b0a8466e46f3833631140b881f48b8f178429987050b8e2cd437941718aae33a46228143155a2e6c670839b19be00fc0b84557988a070c66e82a1158e33ac622807b0aae335401086d1008e334434381191812339c05f844f08b6408c6704557958e33ac622855715930e846704ac7988a26740e18cdd0542337403d8f11009a3d8a2abcaad053a311403d81230286337429f89e11226066c66d833f1e220cd4419867d0bfe0b6c2ab8b96957f050c66a4abd8ba20952556c12319ba2fb466d833f066a0a8440349d7810e0a84780499d988a01b411d8241046a336466e8cdb0236045c08f8ccf14de339c3808cd5004206ec0238687181202f43a2844f19c23da41d38cde8e032fb41948b268d131a245c0844f00463da466f451f847e147c355869f00063b621cac111023e334c5568ce6834706340d14201872a14fc1004395889e005c1ca820184023382367c3a1188900c60248ce9006600c428741f5836e335209ecce9039a336a045c2a1027a067c11e808a833b0a8466740c19e2a03046748f170a1d03060ce8ce10222030466e419d833a335c0e7899d002201220cec04f022233740eb8cdb053e043c0fa8cce8183067466b80c1009d16ee0c08cd4863f23a467141f584660cc40fa8c4500fa06f4788804d063d07d6025801103ea1c042dd41f59e0a07d405f45bb84660cc418f40c19cb233540cd89d70d9e39bc14f810d021e16ec0608cd094c30e8467440c18182333a4cec537071d1c56119869e86ab08e4797434b86aa2982100c11f1d7d06760ce8ceb0a66073c100419d9746336c0258f1519be16ec0188cd5033a335c0e7804e833b06741a585230e2a3b045cf45bb821e333c0898ebe8567291c15985bb157a333a2ddc6b30c06291c59a851b02960ca408f826907aa339c2e7899d0afe33ac20385ba957b0a7408b8abb9f7a33421f5c3eb199d0d2e291834b080a0e22297cb7d08f114a629785288db7169c5bb45cd891a1b6a1aec53f11d20e3c1ae86ef0b992ae673b8e95156f00ec0584a89860209c459d49318b52096c49849ad95660c0418389ac949f2adc5448313149d1c9640d872510752a7e54f8858956b031c31e847291cf130c4734ab3860a0c2c17f89529563278429f801707292abe203869e955b101c77849fd8b8227f20dcc1b91b56070c64041b9836e06e464b4aab85f2045c1794a9f9886200a54ec36916d52a6651c8a7706262aa234bc41b1de9027e59b809e81eb1a5c07a471f8c22186c2a140cd819a1c7a54ac0f119f9143e66a850f19bd2a4e644858519312a062d486d893d310a42c349519dfe2e1a498c167044d24be2a6834d07b504be54a812e82ef05dc0ec48ef831e15d2475c54d0ae91f762a685788ee73c2c12a475187c22db428c47418bd615f238dc48d0fe90fa61f4840e8e0f04dc27d46eb83f2290236dc48f109d1b560cc81d88d93122c43946c38dd621ea0fdc1f903f605ba352c4cb142d1a862d885d28d0b188c38d42af8a9a2e64157861e88cf119c1a645878d0a12b608c84ac8ad722fc61344ef801e1b6a26ac7dd003112be0db81bd09571dcc28c445d884624ba22bc55909dd0f164b78ab503da29921dbc66b020d0ed6311865f13d100b60168066873b16d41a98028869f3a442468efe868b2d442628493063300f422342ad883212ba128c50312a1079e0478093096d061e266844c825717043a841298f5a1ee416687a881b303cc0758cf481af08f40c340d5831e076a050c5730ca5020e0418cd6813f339469d80ed1a89020e69a80ed1a7d02062b3855f126101660108a9280af020402b8a9f00ee3c54029832d09c604bc36286c31e0a3d3404180a1013e035402c80d700520ab477386c881af0354044c623120d016626284430c46022420783d900b20004336832f04a20c5422a80bc811317ac044832f062a0e740f540898bd6097c3cf86530f7202243d140d58246131431186671539027e09184c500ae110c27d8053013d0286262812300ae110c27d84dd1ed1027e08c81068107015c01e83e306a60de2040c123010213143118a9c8103197c726811b0051015e03b8f15153e014c4d08057004a10bc271832d0106035406b812316a21314311812f0f721b1436186a11e9a027c5d980a100b202041ec80d905aa1e8c2768f690252046c22b840e825307dc1968077025e1b043a0812318e631a463784030252129c26a4129868a039a06cc4c509f62a6408e8c6881af048c19684c509c610bc24c84fb1532047463480850d49035621784e3065a01dc02b8083004a048c78a805313422d4454f84c5025e1b147b686a1008e2ecc05082d50f72126427d8a991ed20474540408985aa1e9a02bc1231e2a014c4d08b51153e138c0448115153211ec24c84ed01aa015c6278aad18c5) (ReplayFast.packedGroup 6 0xc7b483511c9e18e4231851b0a72187c3558ba1050a08dc66d8b2719b101360008cd70d0e3db46048b2919ba046c08b8ccf0dce3342024c151040901160008cd7035e01bc0228ceb0092339c20183ff19c2338c1ac83a711d2337c1f1840d07a2103a024c00119ae047408f8ccf0a963372022c06f00e2000466b840719ce047408f83eb19b900861ff831e8003000405d8c09008a336c0e681cb19d2311402481bb00423374673868d1eda16e40268cd300f60ccc09684e30822178c675813d080e3cba026c10f033a021a022c04500fe01f466980c11889012605d8c090092000408d8117019a333c5378ce100b602f4675820114f1011602283390662334c0888cdc808b02ec6048001008a1b8c3728f6d0b72008462280c1039e334c674812d00b20134670405989c6033466e80c719ce033c02c40c7823a04646678a6f0b65016620189d2809b138c00080bb0d3a0124026851b0a7e033c675805b199e04746738407046a16f2026c199002e0e3a022c2430092000402280c7009a338402c8cd503c614dc7198cd9045e19ca02cc143039229e4674805919d501360638c45017630240008045019a3374119824f009a0724530404d840e08cc622824301761a7437f8049000233540f1804d04120a8466c8ccf029638cc0ff811d0a3614cc2bf8ce70b7e33aa063c0bb1812012400080450182073c0e38cd319d2335402c8ceb018e33640a58e3b19c2033466e80ef040e07fc2c98ce307fa1c52066c11b022e047c6678a6f0e8a339a05dc0490002011434386c10dbe008462280c10396071c6698cdb19aa0ce403f812d09c602ec7198cd9018f08bc1048c068177011400081cf19d2072c66d80c119a60ce403f805919d6146c0c6853f0a7a338406786c704ae294c66e820719b2046c08b811f03fe16546678cd119ce15fc671845b0ce9016611a8abc804300040108ce9039a072466d8cd500fa0162010c001008a02ec66d81c519aa008406181ef19a60e840878ce1199e14fc02d8cea81770124000807d074e016466f83a9074233546728ce10c0a14fc7b48ceb08d6016c66740498002063c0248c450176072406340bb80923114000818f19aa02ec66d81cd018f33a4061c3a70742337c7278ce0810f043c0868086817701246228021053a011403e80470d0e1bfc60480bb009a337205dc11b022e021e55d8cce809b01f419882331f0a0c6c1038209010d0126000818f053a011406081cf0396012466789fb0099021e66c82df1c8901360608cd319b60ce4674804d089e02fc35985ff05b6156c419404d8182334c66d8339009a334408b8119067e339c417845b07263382026c0c119a60ce403f80871f7a02ec35984e30bfe0b6c322864109463392024c001038e1e840c7829d0182334c0e58cdb067201fc66a8045169a2d2c08d811514ae0ac415b80c719ba334408187f3105e1eb47d98833046633841c383851e121d3c0ab815d019900060008031809e3112000c0310002043c669807b023a339c08a8cd10236337402280470d0e1a343478f6d1ee2170c33e80490326291c09d814319b233545f58355180a336c203820704ca178c67540498002043c669811b19ba011414e833305b624d416c403180022d345a580210046335466f8143032a064c31d82b101860d2a000c045199e00c4675804f0346333c0228c45009a01ec0008ce5032202fc737868d008e0ea41cf802119d233845cd8cd4806300c40078049199e31140268ccf000206cc672404d99a6044466e811319ce0434668814d032a064c018851b053a33ac7de840704821acc4eb804d0c0601f40bd414d99a6044466e810d19a201140a6814b04723362000cc45008a01ec0008ceb0062050c0a58cd519b2008402386870d1e302433e817119ba155c5f582c082e3045c1008a6f01790006622807b008a09540d181f5000200847808cd5046a08ec0b88cdb0e0233620fac04500f6068c3688eb319a2090408b8cdc83233114227804519ca114c22a8ce719c2046408981bb156233446698ce919d601ec5cd81a30da2008466a4045833601140cd804e808b31141728ce9008a2cbc0fa404585ca33a4622851b0a6614dc29a8ceb19c210140228ccf023604540878cdd19a2334c120807b07360f047cf8cdf1e86180c2de85cf0322064c523813b19b23014103824904ca336a0c8cb4d169606440db82b101860d2c66a404585ca33a42998ceb0a6e33842028c4505f60114673811f02260aca17dcc450326050c0fa42b38de6334a022cce108b633ac28d829d017e1ad438b8389008a001c7808241046a08ec66e8cdb19b20c9c15942e583863112018c1950a6633a44f08ce100621b3a0ddc11d023e044c667855719a506ce622814319aa00840d981bb19ba044408d8117023e334c6678a6f19ce01ec22980471d9a02f20ddcc45028606cc0a58cd9029a0c440dd8cd3021a334411cc2fb05c906ee0a58cd904720c44622814303663354010807b008e3acc347867d17d6336c0dd85c719ce33a408e8557199d06ee2018ce10a7e0d742e541b399aa06ec0d982c199d2171c66d4255880a101c2008ce119ce119c671417b8d96336a02dc19b00b604440bd8cd280b7066c66e824100b603040e781cb19a633a466d83350ba201fc150825505821b7a02dcc4519ba09041ca8cd3021a)) (q (ReplayFast.packedGroup 6 0x185c30e8b990a91171e0e488ea8b7f2a8c25d45bd8cb20c3c73540eb9b42363c0758d528b77157c54645b99eea27da2d9c327068502062b18080838f071c78744758c7a11d45db86150c3a13564ca84d48b2b09dc15e45938cbe187c215c42b085200621afc35f1309161e1fb86ba8ad70c0c17f88b68ab7196c54845578ed6332a2a9c167053501362f5804d0e090c4e18988d48a97386c6ef85851c29151617f889686ab0d54481815902b6251a29fc42308e514f63db809b0ffd0216405881909022032012c02500f2083404240f18236043c8124085810a03c434a4103822a040a29cc61d083e108407b87808a6b0db47238b588a3f184430d85448a37155427e8bf28383120c20c84d303810c5e2b183168a1f137455a42cf859e244226dc9b911aa026c53b431386262392259c0751e3112c6426809b0ff112b620d8904892b215c3dc809b10010c4e18988c488d320dc3e882d10ffd02de26c80b688cf07341ea8224816f108c05b811508e1118e3988290880b11a408a80b687fb184430483fc88070c3418189b0880318441fec6170c3a0122117c22f0969025e04b80e687d7188c37b42e5847a0b921f1c6230d2d0f1e1e389e8839719740e5414d8c7205321eec20713590f46265876287833b9c4ba43bb8cba29221dac25d14690ea631c8a28872b1904259438981f606ca095c5a102550d1620d8344870f16a449943858b421f021b9c63318650d7611f89d086ab0a2447a4095801a025219ac56509610cce345869886630a0478d432186a20d6c226431f815e02cc01e88f286370db4245856a862f1e6474c86af0be22e0a17dc755170617d433f42e78dfa38ba172c2e5001505f62b38631070613f40be852685cb16ac72542df8c52154c74c42db8b4e0ed2158c2b118690b6608f879c8583132438342b78b562e4212bc25712090ace2aa84fd1cd22fca158ccff0a2105fe3198e8e817f2c7459285b11645001e03a801d008e1a1c6048ee108061d1422d8eb3000e02fc0bf8388855b137c47342ab8796161c21580b1007a00d44ef42a98b960f6a142c6fb185e213a13ac4cb088d095e60b84fa84ab09bc17f829081af09fc19180d71cd9093e13a8e7684831264329423d8b46392a11dc65b04e21dea0d7c1890ddd06b60d681ae847308e444c82fd112d08e61838301118d08be25680e68433003c00980b0842b02a405189fe84230dac17342018ae22e9a0fac07d03de0ce43b941db8f3217d428841cf812626f20e5c5a50db106ee13b8985136906e62d483b481eb0c0c07a41b3806a0192066c1b31116033424a8866819b132c424844f110a12fc26288710d860da406641b3910a06cc2658849097e0eec43841b38366132c42441b38ac60da427f8b6e835b06b40dc41798ac605e20d7c1b90356067c64341a789b6239a0bcc55f02f1022e04585631dfd068e00b81fc833b122c74c41918a1601c20c6c5a90db5060e009800d02dd06062658f2282f7169c71f41718cba23b20aec61b0531055e1b98bcc82a3290c388414d8a0a0e2c2a1414b8b5608b209ec2770e223a541a082bb00762cca09dc015002202ba080c6c910a1016602c8d191a1e082468a40ef822a128c31b82bc81b7140c2ba40d78c6e034e08a82bc819f07341a040cd87760f7415640c786c62542061c363137503060f68de4817b09641a340bb929e1e6a045c5630a31021e183867e80e30f2c386406f82d602b414c405b9cee0a6c04880350202019426580b080b301646ea82111b65016610a820d1b5d00c65228bec804314cc2e540038a76150430f4001800631140008cdb01b600846748f150a1d00060008003188a008478b80310486076a018c003006100860018c450182334c0008cd7169a2d2c02c8cdb046201fc010405983ae17ac132804d882239042074021809a339c02c8020809b013408e8cce809b0464668811f19ba000466b82a901a63b4402640598806016c670404d8002335c0018c451cb216ea010c003188a396466a83171f3e39bc760804d0042333a026c00119ae046c66e829f030100860018c451cb233540008cd7004229bc08b808b19b90086000870b19ad000e0008cd70042337408d8117199e33440018e6f0dcd000e0018ce90042337408f8ce70222334c03d804d19c2016c0008cd70d1a1a4c66a8059062d016e20383ff19d601bc67140598002335c11b823100b101360108cdd022e33440888cd300f6047c673811b199e29bc0018ce90002335c201845b0e8a19bc48f8e6f19b608dc3468cd90d26013466a4021800633a40008cd7047a016c667811d021e339c669807b0042336c2f5833300e21b04155407196561a7c6718407080633ac670806f86b22f4a010c05b199e043c669807b023a339c0018ce90002335c0d38335004204b427184110002335c11e85cf0bbe1b1c6758aaf0dbd008602d8ccf021e334c03d811d19ce000466b823d0d8216e434f81830806146c0108ce080b7000466b82a9047a016c0438cd3008701ec021405b8002335c3598ec10356000466b82a9000633a42a58be10e8601f466a805999b2336c026c2190e45000e0008cd7035e000c03d8cd3021e04446678cdd0552021c3598ec10186146c06b40458bc61042001cac90002335c0d78045169a2d2c28f8ceb0752339402683a70d26011c66f8cd50036) (ReplayFast.packedGroup 6 0xbf43d540858c5618b450d82fd1419014e4d4878900a6021402f8d750766158c1c086cf15360bf41668a0887032aa417e82cd1415014e02981670ed1014e3c48d7513520ecc2b1838100a60d3c50740539352059c0ee89e900a50e061c0883483bb15bc0ee4053876626a4029848711b620821c0c30905fa233a029c5630f1235d41d986470f0a1d544d488d102ce27ec4e0805311922a5a029c61b0c22158c323878b0d021e1435383690ba60eac1f085af0702014c2a684670e3d27ee7308a9b11930c2417e88c893eb3804656839b1bf90fa60b3855304b227cc4f6837507d21bd24f9c035005e119c0ec49ed84b2154c0b38769015a279c032846680bf16ac0b38553138209ec11586f500be3eda115c205045505d60b3817507aa279a4f4c5ab1382185c38e43e99382186c30e8167137a279c2b784670a6e0fa41b049e79382059c0ec8ec707fa2d924f2c36b06d220f20eec5a904b60774763822c91df059c4778b648803078c200873716c90f4629c83d113790216320808493c30dac1b48a6c93b3189420d8b51068a029c52a49338a0e24ca061c0c30cf90ece1d9871102aa158c6e0888491bf09dc31d818f057e18940628a1d01ed0ece46f83b313af121c43348df91be27643a2896d0ac6160c4eb49d98c72124c20d8b51068a2414053846f071627621cec39d0c4a212c52a49d990960bba4ebce990be618b479489d39dca28e246fc8df0c821d9c1d9c5630766195c44248df93a2274c330827907c6141428388de93a7158c4b683b293a3123c43d496f8e9e03dc14d495d871626d20abc27b0e9e055c3b6467b9bca19ec6e84025804a37d249bc2cd10690ece1d98e98901335d474c408584160b3404246af8f321abc33f87850c8e17c4316880b16b22022210c61d084222b620f82ee912709640f145258c821494183820a8fe716ac312816704b226a44e08401044d10665808419161d1ab649b8893060222b2090c32b02720482304c61d0c222e6428f40e581ca12d20eec6ad03b91526304854881b31fcc18382fd12b9020e04180d9152a361a46fc74f115d228e4b788a3060e237a4b7c309061e25ba4e1c25f0c0b078c30281e0927724ec50949bd936205a40b1897c937703c41a1811f08f126d630e846e936339dc14d80a90ed926b6466894112ed269e08f811b08ed25f63b68501052d25264be830705fa25224beca070602252a49cc2cd10750f7655983dd12fa24e2455c30911552636345898c91570c1c45542f384f20ee417981171d050bce13c83b91d020bca4cece77052e26560c18ab68dcb09ec37248e39386238a49bc30f060624da4c2c36d13cd25d6498816704b627ca419c833044d25ce5a8813b0ec5258609a878e921316ac38e4837902e0b3441b425789ba095a3e2c9090f8924d63b689338e9e0a5a494c763071611ba493c92705fa0c1c4b0492792e60c04534491f81660002231c30d08c5079619281e4922312f411748f5861e0c2c45648ef9d8e078a476c655016100de01b803b021523ae1a88f4a91cf09647a048d5891a2152463c343023e13ea462c6c31a4633146c189ed1b2522666918d9301da368a44bc65b14ed21ae1938796909b18f44d34833954e08a2417c111183d203628686548fff210c57f887c8d8f198436347f392de0c04532476b897a19b211cc2390ed60c0c18789528f83005c008816e8f43045415c40df8262130c06f8b74855b108c156479b84ee1c4452282ba8f2f04c41a14791883a12fc117808f09691e0612885c113fa2794722477b8c4638dc435477780222762161c32904ee0b0c08a8bee8ee7121c3e4474f815a1d3a069c27f01a60bd23b5c30904711d8e1a2876286330c64224476386f212b23abc08f01cd1d4626c8b688e9f029c00c4463882a026c23184348e8b22bc13c8e7702c605a44d486250cc2073c3a28a55042a140c05387308e8b073c77a474381ee10962128a548e6309e473b81691d0622bc391c08f01611c5e32f817a8e2b3ad4088878e84af106c26282568e17124c25642578926095a29fc4d90a7d1c1e26481370f3a1df408b840916e91c0605586fb17cd1bfe03084cf020d0b662d38bb485830b64160468f898e2e4a242c441052d034606884190909162e1b1809911411216242858a8cd719ac116444d889a1a3c210841f02d6059400c41099f72042237ec04b03bd1bee05589268def23bc0f143b7822e044420783f5076d1bce08b8f668dcb086414c46e383121dda15bc2b7047a037236fc49d1d251b6e2d586d886370db418d85f10be62d5428846cf9dae309a366c0990f411b2e310817a8d930c3c20b87908d8f18940bd46c1899e285a175c4ff05d508ae2d58061045512a60b38259053619dc0f140718b460f2c03884a90a06172a215c42b13ea006235dc1890c3d1ad60b180f70a12164a359c37104e91406054879688af140422b46838bde17dc34146ab8b461a7e263879e8d0f1abc343423b882a08ea347c68f05311a7605587810c3a061a34cc0ab0f02187422446978b4e1e7a158c36b09fa0ac234ac61d17cd1a4e2d88a508d1f1874226468989b22e12343c6590f31052e030814a8cfb02ac49381868ceb069464146738b521e7a337c4fd0aa21442322c3690ea118c633585be8c07172c26b45ff8ace155449445d1817e38322a4c61b0c22))) (q (q (ReplayFast.packedGroup 6 0x1de3c186c500ed1bee64d8cb70b0a32c2373ccb9197e161464e407785ba1bc460486fb0dce01dc096478787820d023c1c6a305b91d6601e803f053511f623e88588e8b12746528743049d1b9e6238c4b0dce31223a1c1d30e4f39f41a347019986327c2c28ccc8df731ac63d86e718ed1b5e5e08bbc8d57186430788e28d3338a46f385851c491a2e7118e1d0b0a378a337cf17009602b414d46638cc613e427683470686074c5b38e770c3a186c13d811712de27bc1b083e707a5198e2d6812588860dc4092464390f2120c432462f8996108413a844906e2029c0abc15705dd18ae4c48f0f053517fe5f681931cee2e5414d45f38c360d82282c61b0a0a24ca2ccce95041e18ec32a447d88fa219a2cbc64d0e4d14f61b58e47171107b60f689808a6b39dc14b803b1cc514961b58faf1869141e01e86d709ff005405844d1810a15f2260c637027b0c9c09e41e583ca0a6a257c59b0ca20dac28885fb16810c26723866e841709941a3420989fa14d2080c6290201076e3c287870eaa076a0bac20902e904960ab829681eb03d440a893701eb082c49c80f5091a202a07ac939100e082c23d8563098212bc3d4830909a203d427f870a81eb1ea41848811024a3f5c6e0836302aa23cc45083b9101e026407a880489ff0d8c7eb44c192721d6410544af85861342167c4870f61030e06187688417082c167868b100d0b3e10582ce87d3129423743338c220bf625289b485bf30fc41642cf8c820ccc167420b9272205449c82fd095e195c2b184d10016082c26083e91d2d082e10582df143d13065c78812895f24e417e84d10016195c2b1809d129212ba17ec4d10016195c49c85631f02288c4d4880505fa3a62257cf7f1d3112b629e885489170bf4183895488cf259c1808a5a88af18e420d8493125110060b381778b52096c0bb43e986120c1c44a4177844e08b47198a36808301040bb43d58b52059c12d822d0c46131404486e906563b1401441578c3a055a18dc48b06350ade26782b687a3158c2ff403184ba00c21e3c30111e90ece32e86aa869f133434c42ed89820f1a155c2ed07f903f607e8441016503d632d80f4842f130415541bb8c4a06ea107c277157104be03d812e8387070c25741f5837a07d2018c1d3006105d603e8f8482973b2455140dd8c5e115a063c3270575014e029847b018e002c1d980dd0e8a05d42cc85cd061e0c04160848d11950376005805308f6031c1d980dd02960b04420405381ba031c0ba83b30ac6083c02987df0602207a107c7e9060220920bac175018e002c05583d1052e185c38a85ad0d09079601e86f483bb28bc4df80c882eb0ecc06380dd0297052c18783010f55052e3d283030fb1037600580c703ca0ee2063c00b04b2059c063814b13520fa425440c7935209642a98167018e27cc04286f4818f26a412c89c102ce18943f98400810b26a412c817513ce27b41ea88ee80a70d3c2f98ee480170ecc3208053010a0374005847b018e08e40c3879307020c1c180848b14c5061e0558bc2818f11ec2e682790cc2106c1f185050a0e1d3c45d844b1762296407b400b81ba02141d9856303ba002c10780c70702061c3888e9502aa02645a7898b0eb617cc5a341878766021406e81dd0016252431683b3010a03740ee800b0ac6083c063834f0701031e51080ab0df625240c3862d018d07760428053076608e40ee846681bb021402983b301ba085c3b0839c87c30c1c4a0439d8b320c1c246882c842f03740428053076608e4330827913b21664246830f060e236206ec08500a60ecc2b180dd0472083c3b08381042e05545a7898b0eb617cc3168679086a3e5c4a442178766021406e805304721d841c085630e222524316821687030e044b4830114b90e0618382fd12ad037604280530c4a198413c81dd01ba0ee40b48e8301c21d0a0eec66111be1c4206ec3b3010a0f84029866104f227642b183b902aa262c2f9862d13a5021604289a902ce077420840859352014c1d9808501ba0e0424682fd10590e06246881e81bb014c4d4808501ba158c1d98789073a2dec1c0439d8f0a191c3168a2281bb0ecc4d4878905fa0b3440240858f12059c31c8b5108362d9c056849308de0cac1ce84ac80a70ecc2b1805301ba08e410784ff010a11ec29282c381561bec39e40dd81ba014c00583b30586119e3c58466841722f4187894a81bb0ecc2b1805301ba083c27f820b010913fe31d82770477063c4924085810a191c3c18785129208e43318951131613fc1b181550d3a18ac11d830114ba165c52f423b9d8625ac11d89528c5708e4042895106c6262c0aa869d09fe191c3c187851292198c18382fd1d8625642cbc4150b2e261a107c20f12e20c04533420f860e0bf44af40dd80a60ecc06e847b0a4a1c04455864281bb014c31580dd00a60ecc2b183e105861e2c50d820e8c570b0c02987ad013a0ecc161856307c218ac40e8a1b0d9e25a418788d8903b0c1c184889f17be3efc44e42c38c76063c16147ad9ef2014c1d9862b0766014c1f085630f5a286c1b489508f5b0ecc029878b860e0c2416688948c5718ac46b830f12cd18ae183830911351206455846791ca0c3c4bb43e187c225c418788e087c30c1c18488a48417190423d83ab0e02082c17e881f090220821d5c3ab103a0c0c3d643ab8612) (ReplayFast.packedGroup 6 0x7be2d1840e837b169469b41a183fa02c44574025834200920d5c031004a097c0d0c41103070ecc207404d869a14c422c40318c5600c4026818314560cd4250802503ca39dc1dc829b0c221bd43c088ff00220e420c1c1a1030639f20d0c347030700c42f1803104ba00942d08182809b013473e804d03421b9401280310b42097434583b9049e07f40d5404d83421b9401880250b421df41a38e77077217840fe804c8343068473e81bd115e068401880250b420974593868b05da06aa0dec1a1006239f412e8994834300c40d08024835709442bc41a18b421df41a385e1030726544578297164e013630d84d68063060c01886e50e22013419a84a1010206840f28e1706d61f1a0c1c57d009b00c4127849d026a0132079c1fd08b101360188a2b004a15dc14d86f50022093c73b861b0c3a1924388865d0c4a0d1c026847c806300c40128279115e00ec058808f03f60be2018c0310b2a0cd435180f309420554012865d0102331c0c181bd035637d46e8833d17da244c4d181ee83071f4c3e187a30fa20c0c2ae41278f6e1ee43d487af0c5a2802079c6030d4600c42ca83350102331c6d28347065a0a247a28b271a4a00740798183041e2fb430381ab1ba103ce103816b024e03b40798d950e463582301c0310b2a12822ffc18909ad1656012865307862d7c308860d052e00ec2ca849d016213d40e581828b2b0d1c1058b270b4a180a018c0311cfa0094593857d0aee18cc3518e8f067a127432484f50b2a072c5f687050aee140c6c5834d08b100c63128e5d004a1274105865d0c4a16945e34025806200940d2c6770535009601886e50e2200940d283b584be078c2b786d4834b00c41dc802500620694515833509421b941c382030e22064c515832d05121a8c0d686070ac61f4a0d2c031077200c4304824f066a0ed437282030d621c44351829b1d7a17fc4a68193034a1ef22ffc711067a17fc38046098f561ac22eec03d11d90fbe01e837a876b00c4012809f876a307c1558e7680633c5c04f80250062044475a403180621ed43ec8653066a0cbc012862507de169c2ee899d06ea18221f7c09f00621ed43ec8653066a0cbc01286250f3e395c088840d06820fbc2f18335065e18944ce860984ee18243c547d9804a12841e18b5f174e18444e1899c8f6b027c4178024806300c473e809e8f5713e424e4031813e009412f825d067a179c01886a305721a2c17683350e03117c40d42ed85da3a3a345c4a1093a13d44ce80c18c2e1b6204fc68b004a1df41a38343115e0a5c7a282ab022e184435883c309420cd404f87b90f6a1eac3d2856301811ac601285eb068d1a2e012878f05261df44ce45e99b42363c68f81b51969155e20485e9178e197c1e98bb887cb0f94206451d8e0231d42ab82a31479075e64b8c95191e326463681d70a3a2be233dce7704f61b52150ca4d05422d8c2c28d68834b19ec0d281ab194519ee64981bd1b7d139e3458c9288bf117c151829f1aed117e4d98dc4800f328c6b98df11be6345c0d5800687e7139c43086b110a506860c981a086cb220c44088531e522802012c02511090bb6308899c808f0d941bd40258c4a011c320856309420cd401282ed0d460fcc73b829b0c2e184430d802f11d90fce0cd832d0512071c0ea816302ce1cc4101860685db18ac012c0470c820cd42508563065a0a2433d845f0336014c35187ad0eb207940b1816706ea0dec39882ed002a080c05880e71bca181c1f98d611b2a244c0128d248f5b19043c9c33509421e2e1c988fe88bf1044023864109420cd4197845f06ea0fc434f445f8cf6011c320833509421e2c47f838d002a004422f478b8822011c32084a1066a0cbc3c5803f06ea0dec34783648f17011c32084a10ac60cd433d8e1708220cbc47f838d002e00440b7868f13c91e0e00a801101611b163618e268d17372c1cd8dce8cf719ec023459983d618fc2e28599178e16b41f3854b8e02152c1cd868a8cf719042ba80530af9181e6c28dd1054619ea28fc5c90a3d011e02386068d47077413b85348c0f0cd4303412d85ba170c34686a30d8a1d142e4834d0e0212cc0968d068e8b17242a340c784ee18ec06346fb8a7a26022ccc713003107be3128598808f1894023862b03de194c1e1860b0c2239dc6528bc709f20d1c110820a83df011c0f785768de306f40db81ab1b511b9e13286bc83df07bc2e4829b0dea00443888e770c36184430b861d008e189423ecb9906e507be0f7863308fa3a3c24e86bd89f20d1a23ec04703de17243198e8f093a11f427c834288fb09943198e8f093a11ec0aa854f04421af414b86170f3e1a7c25e847d10aa21147d8886c8d7b05ac11086330952189405886bd069a14ac5dc86548d7b18cc747849d0c4a362c3098bc689530c9c75441ef808e15da00fc01f003a00020ebca93192101de0cc81e0808f2fdc0cd832d0c4a0a243a284e3008e194c1e184a90b8a182c30887311cee0a5c0b48f17028a02c4031801506f60e4427c8bc70b5a0f9c03b82dd0d46170c362868d096604b468383a11a0104b603d812c80ef1c0437d83990dcd011e3a28047049e074c036c135068d011e3a2832d09c6066c14484f906860d1c08b81d303ae073414d86f50236006c01a807705ba1bc42e186bd0d1a07bc02384b300da33ec6768bf119f9)) (q (ReplayFast.packedGroup 6 0xb7437c85c30c961a3425980c7073e1244690845319dd031e6888cf10546206a026c0570062009404f80db018e39dc30e857501e639dc13d829b015a24d4308861d0772197425184410f3e16940a381fd009a053e1b0858d0a99051e0e6806c818f027c02b80250842031c079c62f120a102a063c05702ce147c251409f80620094352809f049e1264205409f8e86015e018865d004a189402b87111cee0a6c30e86110c36027c2d08171011204f42208445049e031c2bc843e818f16842e0892e813f009402b829b1cee09ec308861d0e2207741dc80310cba0cb4144809f14560204063844301e604f40d6848503fa181a079c29b088611140568e770cba18942d2890703520882063c0571cee187401280c7019b241420840c780ae031c018809f14561b9c25140c78062197401286250b4a241c208409f8afa009414d80ad1cee09ec30d86110c3a0ee4388865d049e04f4221844103961b642bb8935013e0d3429880f2813f186c30e83610b1a362a02bc0250062197402b83eb0b42022420640578062015c063803f013d031e0128057007e00c432e86250b4a0594483845a80b70f0c329861108860a5a02bc0c7004a015c018865d0c4a016c040814f0f8203342628ea9125a1d3c1c6816f028e1e2c2428265037d051e21e863f028d05be26286ab0dce111a066c7c109460334663838d1781053e32e86250b4a241c0dd80cd11e604b636183fa80b7031c01880250482016a063c57d00ae031c01885771d52140c3e08373041604443828340818f0094018865d0c4a1694483857d00b71a94205405780623a5402b805b02a2027e1b7816f17ba168c0c8850b1c9a12ea02dc0250cba18942d28165120e053c2054057804a00c402b857d00b62914063809f0dce166204fc4a3087d016e13b81511d2a00c432e80250c4a16940b28907037610fc28187770ef5015e74a8e930882072c2604031804a00c404f84c500ae1c4473b829b0c2e09ec056879f126a016c1b885ad076a015c1dc8711053600940188e7700b6110c127809f098a185c3cf80ad04f624d41b885ad06a2080c30d86110c3a07741968289027a04b40d68549090a0f44303412d8bb61f7202dc12d00ae075c0ec809f004a131473b86170f3e077c2f3861d120a1264018866300b60e4a0ebc025013e015c73b861d120a1af40968025013e015c73b861d120a00c431285570dcd04f63128b98825b009404f80571cee1874482849904f61c440c9805b0331015e02b812d12c2027a096c03100ae027c096840906dd04b604f812d1d52015c01284c50c4a04f4482860f0c2a186420f8e8f0dba3d2c3c584850e0606fa09ec057013e04b43128ea900c904b602b809f006204b4204896106dd04b604f8031004a04b4482860f027904b602b809f025a13e43c7412d813e015c0188625148a01962ab86bc80af00c4012809f025a00fc0eb84c509a2058c317893500ca16b41a9879f043a00a402b83c1067a094a268c1d7098a18941b78e5d048202040f583f10f3d075e2628443052e185c09284d0825b009404f8031025a24142108905083e183c30c8e8f098a18543cf85990bc23aa47a5839103ba24b4056808117ba16b46c6820b0b8a044c5e0851d03ad17862be862f0b591666482860f098a24b414980ad124a050c71b412d804a178c2f0809f098a24b424c80310b2a0a4c05380ad0c4a13e41a38bed1d0209940b1812d02f21664442412d813e0d1c01882650336138c19680530b3e0a2409688828bc7027c27c85b28bc3027c018851e8b2b3d147c7457b8afa15d40e480c68a3f13e44ad44d18b5a1e7a0c0c2750815027e04f80250822128c066832f07d6103204fc411004a027c1e1860b0302103204fc4110bd61c9a042c39307ce0d8202dc053111500c60128085006239dc04f861700b6088423ec68f081d088673b827b053602b449a8221049e15ec21f82ab86e2102a110c4a30aee28aa02dc02500620a6c0568e7704f6027c388808500b613140d4849909a2064c28f41ab868e0d041c482ab044906a630e8711049e111c2be81a880b700c404f8025035639dc13d83b91f6e39dc13d829b015a185c04f8711010a064c032805b0a3e1b6c2be403186ba009423e8031010a18942bb824107a207ac48382210e4d12163b987d288fb00c40b58165004a02141ae857708fa24d41a9843f035606ea23ec47d0e4d10fe329843e8377128c75381ba88fb009404280310aee05ac0b2822112262ee40dd8653087e116e2058371126910fe066878a87f7138471341bb89460f0c36c8611090900c60128031069a0fec0dd81b91da506ee0b58165126a00541a98e37120a126404284d1010207ac0dd8ea90e890fee393825d08210d76417877c806300c439341ab8b56102a0d4c84b0a91053e1b8874e8063059401280850c4a0974110803116be02040f58907029e06a474a82970326184430d88eb0a9106a611086250e1d053e0128f450182102a066c8410c85030626583fa8063088412e8025010a15f43198e8f0062110c21f80c1052d00c6012825d044202142be86331d1e059401881931772033436c40318c663a3c74a80c7087a053c0d483610e9d009601881ab004a39f43c742ed997631c46648cc51982116c151835c83430dd41bd83530b46005428481a1097507ee64783971919) (q (ReplayFast.packedGroup 6 0x39dc02c868f00360d1c1c4822d0b4a06aa00dc00300b21a3c0c1829b004a2d6c31281b30036045c19e82f1065a15f404083750326036a00dc0031cee18441a1861d004a0a6c087852f021a016434781b30c4a060c5cc861b16b615f40408193027a23b42ee82110036347c6c78d7f196a37f46e6829f00ea1b4209ec4930e160d443b14059830639dc13d86110c3a0a6c1dc8003004a2d6c0ef8347027a07f475e857d010206b402c87bc83bf09940c1c003004a077c12c818283bf39dc308861d05360d1c33d810f009a14ba0c1c00305ba0bf40c18003004a0ee41888e7704d60a6c04c8b5b03be014c26e811b143211ec591805b0b76054c2af899680b7016c0a9882685fb009431284930c5e0bc62628a6a85bb000c0a1c1350685000e01280030c16185c73b814305ba16041e18535114e0afc0e484a885bb050c00182dd05c60c9c60f42e383220c9c305879a85bb000c0a881430006185c14b8e7700761e240318787047f197c309865d038a2ee40e98e7903d6267c0bc41918c2e0a5c73b803b02ce018c12f83c11d69050e00186171cee1c9c7a2802508221c5432f860b0cba18540138e7902861e1a0a8c57d0321009e014831d07822fb4013400380061034208869702a21afc1a34151804a18d42f583c2808b0dac21d4003804a011413b81511d2a1c44206862508220fac2528e630005088626a81bf8a1218640c484a5109906ee2e2854a808b10440228347081a1afc34b4045882206fc12f825d008a06ec110829a83770114208825d04be06fc0dd82218f820e3a0ddc045037e088410f40458822097412f8221004a18e40788045052e06ec30e8343094a044c23940458822097c12e81bf04420bc4012838b0c72097c3128e770c3a186c5cc85eb008a12e2026c625046e00ec1498163009a14ac29d81e0846f078c29b81d8837f08840128237037e0d1a11bc221004a08dc16e414384ba050a11bc221046e0b8c12e823f05e30a4c4ce42e3804a1e3c0dfc113037d0b761998296859f3e04045423f804a0ccc73b4237844208dc11f81790aea39dc14b803b016212943b380151c3e331c1bd8bbe847f0ccc0124237804a088411f82971cee00ec10c8236847f009431c82fc846f18e40e783e883bb0e2c0ee4221881a132c34b8410843f1bd4008838e83bf15d473b81df04f606620eec50507c609f413d896e832739dc0d6827b0325075e12e838f028506fe08784a508ed06ee08f84a5143106a622e8359035239c40a541a99b860944474414381e226ec08984788087050c4958d07008633ca0a1c23f046e37a2001c63d057e050c23a81cf0e26000c1c741a58cba197c73c86690c1618542768ec508f204540834191810207aa0c3c1870ece0cba0b7c4c90e05051e18a82e307321d040f540f386d6215206dc2110bd100e66658c65007231fa063c8ff17820e8c36b406b8cba140c026c427084a006201ccc7919861aa463a40379e2e0692012c025006e3c5c14d4025806e0094054804a806f00940268039099e036c24e81370f3a28540128037009a01ac01c80db093a02a4079879d1e82031c10f826503a60f0c30583b70cc9031e012804d0072036c24e84cf018e1e72079c79d1e8204dc2678e770c2e199408b86d3020d036e092867c818f04dc060c117020d01ae0268025094604dc264879d094202ac50a405b8df6264a026c025058200dc2084039881e00de01b8025009a00e43ac8e8b00b612741ba837b1e821e743b2801706a62ee4193819880b7015c055805b0ed2049414b857306de185c5404039804a128425181250156133409b8105134a00e41b781170ef100e626680ab134200e4277862502e222ec1c38922809b00dc012804d1d1e182c3088765052e02ac1ba404d806e009403580c101560d3c0268448818300dc19a8375065e1a5a035c037004a015e26684cf06e900de035862500ae05c401280371d1619f424e89a51e821e7419381970aad00de01284a1094602ac34e81371342113401b892280d7015c012806b0ca619f419a832f0f3e0b042d3840c80d7015c012867d05820a1419786250db9015e01284c9099e1032026c615083e00fc018c3eb06f10096012866f00ae1c5401280310eb201ac73b804d0ed9027e2b1859e80ef1ee443785bd0fd901ae02b80250062058c3ac8935009b0dc4207403180ae01340358031004a01dc3888e770536077c30e827b015a24d4060819880ef013402b8031004a05a40b1809f018e01dc0f08e95014e09dc32e86250842062430f82b50681031e02b804d013e07840b18169006201ac0128421126a030606085030cba18941b080030a82408c13c8aa308b1027e02b816302d200c4012809f126a03061e4840e813f3d140188025081e168c060406b82ce224a026c031004a1894026806b05361114393865d14f501ae012803100ae013404f80f301b61d6432e862502ce058c49a842106a601ac457829708921844318406b809a1d6402b8167004a00c404f80f30af618bc0358163126a0d441a98015084215d40ee81d30392055406d854f03361974196862505120a4c222834b0a52189c22c834105e20d1c25a840b09c610bc063836301160b3c2438ea30a320c3c343885a81e7110c3a1829a818f0d8c27880c705ba1be432585190eb619c41d683b10922114422a8c72818f) (ReplayFast.packedGroup 6 0x17c1ea806d0aa6270430e827b00ef1d3c359840e80db017c0108003093204844e08617098a1d7a02fc02100be01b434a829680db0084262805f014e02b42238077034a000c312808b081e05c4050806c815b1874456408b814e017c01084c500060cac3128b5b0e160d8c03b813d034a115c4b28725011605c407a87ed0f722de4423408b82f215d46568e01073e381a03bc37102ad017e01084c50006189423d84930932017c14d8297125a05540b181690c3a09f41b1893f024a244403b817100db03d403640778116167c03b408b9aea022a02fc0210932131402f8003004218940b880f50f721fb44b6823908122a7442340658726019202fc0210932000c09080a7015a03dc00180210932124c21e847b047203444b280ed0b3e017a076c563101102b601084991cee02b40018120815b02b40a3840e80bf2024445402181da04a44e08279006e03e4010805f081504a607689c1006e03e413d85530e9e04a430e8180834b0dfc3c841918c222572094c0ed0aa600dc07c84411382185c5c9840a81db0084076873101da00840c881a5052e18440018128834b19dc001832b01ea04e43128725034a07c4290824f02d202c428686550c6a0a1451d8d9c834b1fb441388191512220a0c9c219000614d45178611052606344da419181da0544208418d84ce08dc04141878432000c29a829304ce078c2b8808281db00841798003082203b40508021030703d4413881904e2054a076c00308220084076829704d6184473f815381ea1c943f6882702a6220a076c18302d2018c22084110042000c09c86250cee03b436e8703030e128c73f86330c09061e07a8581111503b619581f103ee094c10e80ed0625060e0018411004203d473b86111cfe222a0c0c2ab030105de3198f1282df13f47a341299d1e048607a888a8043008401b841101f3059c0bb856f138d008607c841102a2028407c841102a200840b4840d028e0a5c0588093011e28c400a853502c6068400181390ece04842708eaf0d862264094412182a205a40a3829702c61974312806b02420bd41c78bb70cee0e1406383e50db9054624e84a50c6a39fa0a3c2790eda068c02c41438ae63292098cb43025104861c789a681f7005428480b1052e22bc308838506b226d207cc4110b421034078c65d0e39039625f83cd01c9039e395845f100d034600a84bf079a08ba02dc11502360bd2017cb390251008632e80030c4a0a6c73b83b90c3a184430d827b0656016c37a81e5005e00842d085bf1cfe12943b380d1069a1c946fd80db99560e6c6ff40d19cfe0fa410f81fd04a102460fe825114fa066413081d88043016c14d86f5005e004400183b91cee09ec30d8021042e102a041c2670da900860fe826714fa078c01081d880b739dc14d8091077209ec3a7805b01ce186c308861d0cba000c31280830b4216fc1e480d1145e138409040d18c4a39dc30e861b0c220ee432e85a10b7e39ec14d89b5088205c2041c0031cee0a6c1dc827b0e9e016c19581390e4a020c27086c31476367a041c581053602b473b827b0102184432e862503ba26d4220866d0b46102a040c57500eb066437e406d91061ee4432886f104e211c06887ec80cb0f4c1b0405b879a1e4202cc61b00921db2029c3cd122101261e4870c808f13843618d271996369c0da8d968087142422c402780d617240a64025962a2c442698b028037089411685a50091000e01b8003004e006c193879c80370094013800314423a5400d8053174e010c2f5841080871e1c07d8346804f000c0128027026e0b047a080430c2e39dc5f681a51771010e00180270f3a3d04312842d02de0eda013c0250006006c30b82970156014c5d48e77004e27040218ea9008e15dc12e877d01f61e1a023c61307163f1c6c44027804a000c00d8617052e02ac02980a91cee19a432f860b0cce197430a84111cfe011c3e0805901f6009c7aa83d280b33a2c73f802503ae0d1a029c4a5030d010e4d8816502d625f201dc6250afa15d401cc4251379006e00184110f2e04c408b818d176a1032001c02500062d6c00d8617052e00e402187890075010e01c801b0c2e39dc14b8003004a2d6c17185950f0e08fc0a840398036185c73b8297004a000c5ad803902ce00ee0a8825d1dce10240d940398006006c30b8e77052e16543c38025004e095c00d865d0cbe39e430b8e77052e00ec012800316b600e40c88047028d00e632e865f1cf2184c305815103a617240f5854302f1006e00181350b66000c0368003026a006c12e86250006097c01c87c117da009402c899d0c3a184413c814b01e213740eb8a1904a2019201cc0250006006c12e862502f6097c1dc8e770c3a184430d80f109ba26ec5cc814b143206a437780648037000c23e800300da014c132802500060a5c00d827d01ee050c19e811716b6074c5f683a902f222bc0cd8b2716a23d140aa844f023e103c34f83b307ce1cd408d8039024e0d94041869900860ffc20380f91b21014e00d8003004a0a4c02982dd067a267402cc493098a231a029c01b0076000c17e805309fe0dea029c2dd064a000c012801b05ba0cf417e803b0162005418881d301322fb45ad8b27081e1a7c26383b307ce231c23d85c900b20e3c0298b230b3e016c4138271103501662a381790376221200dc0030536))))) (q (q (q (ReplayFast.packedGroup 6 0x375a098c011002a005c2d081fd0bfd04a62b784008233000c2b9856f0a9e245c52780f50b4214241ed83530cfa01b454c8c411d35031e57281ed14e902b630e85f2805325942b18f810e723a643c283811dae02b2012c0030656001c0638113005210344de83510cfa04a416c800301ea0d6c19585c507162fdc48b85d50049044e1ac89bc818f000c1958007018e044c01482d9023104ae2cd8e111682194421841298bae049e4de85090093068c0244119800e031c267862503061722089c0c7000e044c08c87650c1639fa08cc0070006031c4de83c901ea0d4c33e89170226169c19584a50ece306c5da4113800e26f41e485c8818f001c063840b0207028473f8611052e02ac0a840f986c226f2063c00701f2102c2ef80c681f714241c240c785860dd401b80c681f3001c4de80f902ce1da425240f98022001c25284a3015619f42668539052e03e47c38611023211e207cc10f1e72040a068c91715320dac16740ad8916119a04bc24b1231025632c8ade812312342cd865101220b347e18aa08123289428d8a32811715d40bc85d0804b126c56b84e1004a381203bc917153201b42b1836b08761cb433c86510f1a191c2f8851080db245c2468a9880bf011c6fd405b808e3f0c53f8b1680a307f4386404786d20dac561402181a225ba00dc095019100360238da7067237da003c0370042000c0068279077222bc4e08169000e006c05080510162023c17a894f02222842028ce8f0c1e0ee40aa84c5088e0d8c329854f0a321d543b8883b0fde00be71a888880370084003800d04f222bc1dc81691382189424c80b1011e3a0c045800d04f2000c45783b902d2008400384990162023c4e082f91d062fdc330862504ce181432486550b1e2f1a003c00d04f222bc02d83b902d2058c0aa89c10cc200840018625003600bc058878307de023c74182f9129e3abc0488335071a120402f840902e212f41e7812b033218fc32a85910336031c27381d305da001c4f280511af9017e19a888b0aba20da017c00d04f227040108625098a00bc00688af0772058c00d816900a738dc03b401b801a09e445783b902d2058c4e080210006189400d80b10942023c741806b0116099c056401b801a09e44e080210c4a131400d802f82e20bca00dc00d0042131413c89c10c4a103c0c182f2801b000c19580210c4a017c017800d1382059c2a980f90c3a185c30881e5049e1e0c00d872500a60cd426e8a1880a737ec655839b1bfe27941c685ab00a5006e12786f5006a0cac3128115021e28bc4bc89650036090c39283ab026201b42cf856911a901b603688dd110d01b646e88d4801b00bc00682970c223a3c006829b02d2058c02f800300da0684090406d8006003414d829702d21db4135861702c600bc02f832b00421894036817b0e4a025c19a80eb93ca37ea04bc0fb02a501b600181550656044c3928127012e0cd46fd806d03920dac22f880a812f18440c8853f143205e42ba809709e203ac65683a500d9044e13e80030192099c0c880ad8aea1812006c05f0f060864001802f00420fbc0068b5b0ca61484050824f030e3a3c07b81c903a6183405684f7022607f42e581e714fa0bdc0c240ad96b60cac17b80e6801b000c02f8783005e0cac0108625001a13dc08781130b6a19b4048838d018e179420781830241024631280ac809b380c6ec85851c110036001805f0f0600bc19580210c4a003420480690b6a0244392804d097a13ac3ab8131066a02b650c8e6708ee0bbc213838e809b10243128a6b0dba031c1c7804d07190246001805f0f06008410c81150a6a28bc4bc826b0c360a4c048815280db37ec65583a71c0d0036001832b005e017c0c9872503e21e0c10c80210c4a103c036800d02d20bbc30e826b015a0cd402985a302a502b66fd8cab073606346ff406d8f0608e437a80b100c60554049808f024e2d0c19a80530b4603d444188570b3e30e2029ce5508e100be02f802f1382185c23d8003004218940298b5b17ee2f1c2d2896d075604a2029c5531382185c07c800300421a3c23d8099013e0eac029855b095e215a029c06d0d062162017c02109f2000c11c847b00be0cac0108625015a0a6c14b815502c605a4308827d003200bc73f83c317ee153c3928053027a051c1b1896d1cd504f65ad87250c36185c30e823908f60cac02984c7010a1b62029c61d1d12060402985ad027906064b28097167212bc3d7402f815a0a5c13e829b02c605a400c861b0c22185c30e805f0042000c31284a1005e11ac0c08375034205ec2e482670b8e3dec302402f852e1844135861d05360cac39281a5012e00bc0a38152805f3a2401741a589b21c841ac847883030454235897906c213cc5e383e7081e05c41e940ad80be141c3128021015a0604263818317ee2d6c23d805f000606164b6823902530fcc734818502aa04a473b41859f8630ac42841838cba06120c0c0ad00422fdc5ad80990006017c312840f1cfe15cc3088e7702aa05a40588015072211ec195872513ea13cc0b881578aaa1ffc428413d8cbe1daa094c6110786153c092c4af10b102b6001805f013211ec19580210c4a02b409280f5122e07c4441885702f6167c29e41258042189432e80ed8b462f1a056c00303060084312840f011713cc0b8406d8ac61aba02fc0030042) (ReplayFast.packedGroup 6 0x1e143aa89271806036201ac00704ee00d40c785351d6100ee13b8625042e0f2c14c816300a21864306803a806b000c2b1803507720554021c0430bde18a44518046806b000c2b18239006a01664b28047808e3a6201ac007000608e401a80478c5221fa021c6470f0a1d5459f86b91806228a01ac5630c8e1e1433f80430cb629dc01a86cf14e1010e2b187550cfe17d432d86570a2629cc0aa86cd0d0500ee0a58070806b191c1e58b3f03b605541b189df00c6003c01a815d00a100e62d180f0805707fc555402987960aa2013c84910b20c6c43d402592fe021c550401b8bee10d404a4015897a02da008c0150022036a00acdf9194e0e7c6fd4011874a0e5c65440078c4a001c01284c9002205c400a86e905e5005601280110812009400384c90c4a00440b88015004e0554001832b003604842b980a11cfe090430882970e4a0e4c04c837508f619dc0ab89f4803700540b38025000e004401384c90c4a05c40b4816300060cac07a856f17ee245c00d80ab126a0c8414b8f870e3e09ac06585af104e220c17587ec804f00940088409000600945ad8015000e1324312801102e203d448b876102ce05140b4815506560dd40238dd7018e009c14b8099014600a4156804700b61d6c33c8439082e21ba014cc150c4a00e2013c16902ce1324149806702110056001832b000e00942648625002205c407a8e770ed2185c308817b1cfe245c00a801b86ea128419a805e802b001c01284c9002239dc30b862502e205ec15683d31cee1874312861704f6186c14d80a90ed20dd400a86dd00e9005607c838b1379004600d801104f20ee40038003004a05544e08f790cc2189400a80f5004e199415b85ac804f02fc03b40158022001c312823d081d004600389bd004a00440038429034d0046012802716b6004400d8007099200542a982970212185c33285ad07da0fe41c980ac802b00940138b5b0022000c195801b000e19dc01489c10e4a07c433285ad002a0f0c307860d07e2021200ac007004a009c014800306562d6c33b801b0022270439281f10cca16b400b820307ce0054064881b1cee072401585c5110a0a841518d710b0a35e2014c025000e009c5ad801b0c2e199401483f10c3618740424029804a009c003861b0c3a2d6c055801100360dd40324027803600442e2800301ea0cac48b808a8023001c01280110cba07bc3324011800e004414b80ab0006006c013857500b1009e00389bd004a001c26480111cee058c0b482970146018432e8003015605544e0832b003600ec0bc80270086223c1ba80291bf9018626c842a8053011c4b28029073a0242021c06d01a1004600389bd004a13240088043000e006c4de801104f60094001806100960eec0414061800e006c4de801104f60202021c29302ce04240a38066804f172c00dc007004e2fdc00d82791ef2270402183350139010e0018007003609e47bc8bf7004e27044de804d0086018203bc88710ae1fb404b883880c30cd442b87ed1072193c4374043804e35d4003801b077205547bc88891402216200dc00317ee001c021801b052e02ac01380588037001c01280030656010c01389c11cee006c0e981c917ee0a5c0558335094204cc0734043800e26f40138043004a2fdc00384c90006018403b832100b101de03085530086009400380770e3d018602180070156009c0018bf700b30cd4250832b0e4a027c7034043800e26f42b8827d00060cac01380070192016408983510a6e14c433e83350942117c030827b0c36184449780430b4a07f202cc5710c361844012800700b2154c14d85c700ef172400881470266019c3a34059800615c402c8121111e103a02cc571004e001c05584a1066a09f40648003065614cc22f805900c303d440c4059800e15c40138025000602ac04c84c90c4a060c19584a1066a0dd403b80ea804f001c31280270cc209e41dc88af137a05a40518424804f001c31280591cee058c0b48061004e26f2030c00700b20a5c0518e7702d2058c0128b5b00060754195862500d600ec07a891703e1016600389bd000e009402c814d0322172403086170c4a03b2030c38b029a185c3b084c90c4a0dd43bf80ac80b3001c4de8059000600945ad800704f6186c13586390716171c207888f0456054a02cc025000e14c429989bd055a004430e86390ec21324312846f01860164276847880b3185c30e8625022a043c08385c900c22a8c02c40c386ea186c30b861d0c72132405683d3029e19b2026c0e3098610a41e684b4804b0094003862505ca1032012c007137a030c2088025023201344e083fd1261013600180070822040c01280c3023203d448b896d002e0cac101812906c60d4c1a88357009a2c7427e855503022d22026c14d0a8605dc321804d110504a600b8203000603d4195867d0286245c094814d15d60dac58e85551bf904a656b849b1bf604f46ec41198b42142409883db138225d41ac871e8187104401280030a9e15cc2b78129026203d44b680c306c62c745d581811cd1030e20880c3000e133c0948003004a04c407a81190ae60cac312867d15d60dac60a86dc827b0dac06340c3802e001c208812900060094098820301ea04642b9854f027a0dd402b80ab052e3a1413580cb1522030c3a982e9030323344cd413d81ea0cac33e80470fc6)) (q (ReplayFast.packedGroup 6 0x10c18687ba80870104003803913ee22e4181830f1372251c12c8341068e0c8c0918c0f0e9613a2020c56300a60964103803906ba001c0cd887b059222240208123067e010c191807480a70214029897b0113057c51340438e921dc42ec85d309ca010a042c00713aa014e18b85ef0c8e0bec3c240418f2a13a42f7874a80730224388893d0072022432080ad00720224388804100a600d444487ef02be275c2ae405381121c44401404181121c4401a80890e2202742b189e5153e160c42c86831c2100e60448711127a022402985630e22097c053803900d201043f787bb109221fc433838302be0da402a8d090436342a020c73b072a27544f5807913f20da41c187530eb613f432686710a4e01041d74053826a1df201cc0890e22025c0538eb7013a02ac2b1805312ca00e42c187ef0f7621640428870807300e454f89e313aa08244fc40398072123415989c880a71c844748052815b09643978323015a1bdc0ec40ad84b21cdc02581bd044a003c10240ab9d6e017a053c25f0ade035204ec49312e5025e39781110ef9022604480030115025637685f91cd5024600d82c8811730942c44089800e0b22043c41f0d65021632c86c8810719640e040818abe0ac203cc9d50a3627e203bc7a706061fc203ac7bb135620a2038c9cf06da2772029c63d097a014c202875080df10ec5e584b10f6501b661b87fc80cf1ff417f8a8a80cb04dc2648b74803b09fc1918a4117a20072031c10f0571017e35683c7061a151202cc41b11220c6402c405b96a20d1420d849300b304ec42680ae80a712f43444051823a27ba026c48f0ff5012612c8f20808f276c4e68367131d00ee20188b2807312344ee4035806a0c3418587a4806b1f5c18787a6805b001c48a883a8037000c00d402b8cba1aea013c0a304ee18940b2850106960d7c2eb4025931a1ada010c991150d006e00d82d71f49006e00387c48033105c109401580de39dc0b28934801b123c3f2400b8abe12ba003c007001618dc006400b8016222a006c277124a392402f400b80161e24003400b80060054006856f0016001c31d818f13f900360038277001a00641dc81630055006600189ad001a017c0aa896d0ac600ea006c00d0072005400680190d8e017c0b481630cba001c13b86410c4a08843208015001a0064363805f000e158c1ca849f15ae191c3c2801b00060084013812c804330f4240867e803709dc0e480208033003402f80150cba001c320801907d6049c0b481631d2a011c0584019801a017c0b48163000e006c00c80a71d29006e006805f02d20054003856304ee190419a84a108123a5409382170e4614d427086c5053a066c0ea8063009100360038277001a006c010c329003b1e8417a401b80be058c0b4801b1c6e001c510800d005a00542d0865d0ac6000c11c8e95014e0224010884100b1006e00d800700be003401680030069006e320800700be00340168335003a22bc04c839502aa158c00180270c8e1e143aa87290036144c4c88024806b190419a839502aa158c2408b3e805b05a40b1865d04ee189431e84d5057e142406280f6803b005402f816302d20144006857f0ac6173c320819b006a0cd4250804d03c200b400e404d802a001c02f800d02c6016c02680a301ee177c098404d8b4209dc29a82bf03fa18342ef84d6806b074c0e88792803b07f4029400d80be05a40b180150b421974003856304ee173c0018625038a07240e3804d144238dc744800d011224d409c8509171a187c15a80e509c21b0c6938df71b4e382c665801d046607d2006c05f02c605a402680070cba158c13b80150c4a003426a85090e9e3a52006ce4514423a240e381c9038a05a40b185a10cba3a540448003144204e40cd80a7006a1d5c27086c30019013602f81c70392001c0b48163002a168432e82770c82189403288af00ce13540c4808f05f22ffc026406786ea1e4a032c62500be05a400382770cba058c03284d5002a19040c480479d2a189413b865d09aa14242d08047178e06fa032c01500be058c0b48051038e07243d6405b9d2a001a029cdd11a4a37946fa8079028208340f9405186ee0df44f880fa809b07140e485ec809313844624043846a3c2200cc1890092006201ac019079a06ba00ac05f02d2058c01a8007002a3a5423d8052802b001c13b805b000e000c2b1801504ee39dc0aa887f107626443aa88850fde22243b88692807737047a384fd10f9005601a847b000e09dc312865d002a0ee4457816302d2159426a81cf0a1221340c44027809a26f200ac65d006a001c13b86250aca017c0b1816909aa14244de80150c4a000c0038563006a159413b865d00be058c0b484d50c3211ec11c850f0085005602f8169000e00d42b2863d002a3a540518050802b18940038563006a159413b865d00be058c0b484d50a1211ec01d8015004d011e049884c808725940808859033a21ea01ac00704ee016c0238035077205540038a210ac6000c02140618aea1bf202fc711000d00d60038277006a016e31d823a806b001c13b80351cee058c0aa8e950152026405180030c4a011c04e86610ac6062426a83950c8e1e143aa8513132217d4012c5fb0e5210d401240478006001c13b8e7702aa158c023405184ee189435a4047808e17c42f7862901b23d1a023c647167e) (ReplayFast.packedGroup 6 0x18dc02b401b8042013400680610c6e0f0c2b6854f1d1e11ec2c0800d037202dc02780ab003601b44fb401b89c2006c4fc89eb0b7202341a4890913a9006e43f88671052006c438406d90e6208c42e86c3175a21a2026c00d009a018602d87d4809b22245d3854f1d2611ec31b80b710f6013440140518ee22fe4274404d9052196c17f8f34808709dc058802f84ee1c4474a80a905c22492010c0210086019c0178ba70ada153c006805100c218dc747849d08f609dc31b8621133a1c4474a87c1015214041708149057e119433083e1009a0dac44b816f10a1018631b8e8f093a2e9c2b68277133a09dc31b86210e223a543e08f0f015214045ee82e102920aec15f846b08ca198432e8e9f054e0a9418a81610a460f12028c0210086019c017803b0c6e3a3c5d3856d0a9e28842c0806111561fbc1238a3b04ee2cf4399870908f60cec18882bd00da02e402885f10bf613f4361846110bd01b613b82bd01de01445f780ce80c3008441d404d809a225c735402f80ce010c010802f007621ec03680750fd62154079830700c101d62b0824d095617641b587710fbe0c1c59e406d80ea2a942b3806d06d614643ad8d6d1d2901d62b087db105a09241b584aa805f00840218067001a1f54510883b1156159c3f78b3d0ee200ba038c7db05a21f5a036c4891059019e01080638076016e41d82d11005010e0aa87110085015e0ca892480932484292891c808f1ff40af88f88043104401085eb174d010e0068354804300841a340418f7e1f1c3d187cf013614f2010c4111d1600341938020807700343ea40218c6e00840ca806280430a04052401f803e1bc433a8c80803f06c40cf81b7191500765d38577001b00340038043003a007c750805a803f3a840038eb7140a0bfc548401d803a007c0038802803f010c182883a803b010c003800d003e007402082590e5e3d041918074803b0034021801f0042001c5d38e9316b6153c24c801d10d622d401c8c2d010e00ea010c0070042010412c86eb1e8201d2020cbc500da0c8c3ce88a9116d00860038e9310d6035c02f80bd09ea072a00fc043000e0034063801f0042200402180c7003e008400682ff00820c8c548404185fe008412c800d067e2a440868e6c8043001c5fb8ba71d261cbc2e280bd0a9e11ec1918049024600844fb84e900f21d22010c28b05fe00843ad8691008213a4542404180421d543b8875b0d2201042748a8280831a840334021969e008200fc007003e0034400801f00860bfc06386eb001a209a00fc0c70b4a1bac32e8043000e18845fb8ba71d26072c05e854f08f6048c07e801f00821b0434288fb01fe06f40aa8057008e1d6a02bc99100e21462023c6790d2213a402340418dd6010200fc0bd0396169432e8259040e0cb40cd82ff051a0c3461686c10d0a03fc02b81bd03aa07244f0800118b635346a4801f0462302a063c043018e001c0068a05001a3c7a063c043000e035c49d404984b21cbc02485ab0db21afc05e404380860c9c0658043174e0d0c08780c6819f25947a340cb801a222a00ec3230e5e0072063c0cf0571029608782bc8113219c444805990b2020443f4051822a0142021c0891d4202945ad80070402160443f885900b21544401804310f5016642c88770aaa03cc02c40a581123a84052820110fe22240408866814b022431b80a5018b3a3c24c8858814b02247508410811b0da4173851a8113001c1694087882a11fc7724039982600e203ac56b136e0c34469406d80da251418089b680db0c2c17f896280870dac02140618912013202dca05060a2b02016c02d0d4101660218a02809b04ac2fa85f716aa145a021c48900862eac2fb80c70eb5010e708828f025500b63b780dc803709bc03a400d8086000c044801b0e360034021808908f60b0400d804d005a00d42b187ef153e21c40af86590139013600d8089001a11ec2b284bd0c7a136429f810f09f5006e021800d005a158c044805908f60b040b6801b00c213143118035009a37040c1806c80b3010c006808908f60b0402d89d6809b057c7e8400d8086000c00685cd01110036044804d0112021c02c802d006a00342b1815f08f6210443886591e66162c04e40878112021c016800c810f022402c804d099a158c185815f08f6210443888910cb2031202cc059127901863eb82d50f79016620e84bf011211ec18c88c100c204ec18f846d011a210402c818f1d61018604480cb083a12fc23d83190cbe188c32082db010e0294420894303160cc40a48060819700b406f8042811300b42b187ef0112200a062c0990139016e31e834516a202bc14180c5057e063c02d408986160222064c259068e044439740c78cf23b72049c63b04ee1894107853501263ac415e85330a6e14b41578269066d030e31e8277016339dc29a8775057d00b60588003005a02c6058893c817f09dc312863b0a6a083c75880930a5a071c197861e816f0c8c06940798eaa01e2058c0b1064e1cba058c0070c820b4a056c65b09b62dc2055c9c50dd62592053c0e105f1029604380a4813b1e642fe8f468053168c014409782b61ff2045c60b0c01021600b8d6e80eb13f4041405389de05ca00dc01b0087190401682d2807322c418189ae803700e400d87111279006e01c801b011501060038076807300e44e885630082))) (q (q (ReplayFast.packedGroup 6 0x2b6c460844b001a0d8c4f5828d051e39aa014c09900523a3c308803a8053010c050804100720264747860d0c1e05fc1368045008e1b84427801595d2005427e8ae7010600a456f4047808a010c050840a808b0264747860f17ce0b043088297153d010e3ea80991d1e00e43088297058e200a020c0410072194c0218573058e1f52021c42f02fe230c044404180723a3c3088099052e230c4f580430ff60104481841502fa165c76e4041918601044f540439d1e184404c8297085e0b0454f404181420204501403b852e200a01cce93103500de2aa808c806702044274025948e3aa41134023804631f403f8ca0804701f403d8d988043000443d400b8016206a000c00b1036008c3dd80010036125c12083c30c660084421883f107a1554158402180360f0c30584c70db6006c1e1860b0ca611ec12084970042200c13680250d961fac42a886302be118a012c01b04820f0c319849700b2219a010c00700710006000801b8042002c0018bd4800300041ec801b078618cc1ae860b0ca6008c00584f30ce6018412d802503d1006e1e186330482125c0444001803600043f6849704820f0c31987e10fbe1f9c139872d0ca2146a000c3d90036008c02a8039000e01a40008021006e00ec443804104be01541ec83690086012c78b80331a11010e00381e300a601cc3858d1f189a0e841c68d1c8083001c00d83de807700e4003801b00020f7c2e78055013e1912000c02307b200e4034800700aa09040598a9f000100e63ea82cb058e200c001883a806f125448f4023804600c6005883b10360b2c162802f9006001c3ea402380461e7409b87070416045c37f840e80471e7409b832d099203a4271819b11ce26943798117020e019433b8f3b07ea022c1e1802f0cda027c6148bc9168a008c097402f813e07aa010c02105a50076763801c805b0174114402b806230ea013c4a707ad00860038020804b38cc2d48832800b3b1400240218016009200ec10b020e023c05a401b8016024200cc85508fe218a00bc87f0706219a00ac5590059003632c8af28017032c31b8621001a005474783c30932005c0058277005615b400d400b80c618dc00a83c30016005c32f8e8f09322d6c3108859003a003432f84bd1776153c23d871706aa279428c875b0a4a19e43fb883f130a1ec2005c00d00c2005431b8e8f0786006400b84bd0cbe153c24c847b16b6188406b80270cda072c36d800b026e3d0411181a70216104c04c885913ca10dc39686510a322e1c04b400b805e25b400587f7010e1ff2005c15b185a0084005402f807225b43fa89e51841009e00a86371d1e0f0c06b854f09322d6c435885900be02cc006816d08f6009c44680ad0017002c3db402790b2003402f80b302da0d5405680670043026c04e4019801a18dc00a8b5b1d1e12641e180190ada153c23d87c70f9a0dac5d5875b0ce238ac3e4401d885a179c7a04019802e18dc00a83c31d1e1264310800d0aee006413b801b80363a5401080a90e2208540b28592803300340308019002a18dc74783c3001a005c25e865f0a9e126423d862101ae19b40e586db0422007402081371e82088c0858099004d007647e890d12360bfc7eb4019802a003431b8e8f0786153c24c8b5b06aa012200bc637002a0f0c747849916b6188400680170ada00ac00c801d005e00dc2a7847b1dca016c2d4825d0efa3d0402784f50cda05c40598fab048900be5ad800d0c6e3a3c24c83c30ada00ac2a7847b006e0dac219872d0ca22d841aa851509fa1f9a015c2770086015c0b287108033005400680170056018431b83c31d1e006427c877c80332d6c00c856d0a9e126423d862102da3b9401784c91e822e8c2f381710db2011c14a402f86d601bc3968651175624045d788f6805718dc74784990055005e31b80150786153c747849908f6005c74a80990e22055442c802f0089005e0318015007600744358016806f105c5fd4017802e02ac31b83c30a9e3a3c23d84af01ae18dc1e1854f1d1e126423d836b00de1cb4328851902b601da00ec0150c6e031200bc6371d1e003424c8017003709dc00e40178c6e0f0c2a78e8f093211ec5ad8621001a00dc43580710036056432c804d1f62005c15b806a802f005c29289ca80d70f74257404d8fea0b444164037801a05b431b83c30a9e3a3c24c8b5b016600dc038846904c605641248d47009a1fd4033c5250fed013616882de806f18dc74783c30a9e126423d80d712ca017c092402f8e5a1944657402b801a2472010c6371d1e000c24c809307850076017899c80371f2c3fc82d11061005e168882a802b00ac73a802b0c42019c010871102ca05ac13b801b00d63a5400a80170c6e0f0c4278099001a153c00e8e5c803700ac0338021006e3a5438880150c6e127414283bf065e02fc1de801a8057003403380210e22059413b804c803b11ec29e8874802f0034010801500ce3a54388816502d609dc31b86210dbe073c00b8ba70ada3a3c2a780c308f6028c0158859013214f444240178042019c00a803b0dbe18dc00e83c30c421c440b2816b04ee01ac74a800d0132153c72e847b10b2005c29e8880802f153c00b40278a7a1f3a00dc0270815005e1b58b7f0e32070c1d84015803628840018139004200dc3108277002a3a5400b800d009a1ddc51d8252809b) (ReplayFast.packedGroup 5 0x160fc80230b4a174c2ec85af048600b43714001803600140038803001e00042a780370032007c01a885906d6025200fc01f001900660038803001a006400fc4f9017900660af87ee800b00e4003800f016613243ce8005003e045c00c4037801600ec01b8007153d00ee04c8039899204dc08281170f3900de007801a806712dc438402f89be21c2015c0e310e100a62618870804b108c438401980320192011c287014d007e2d383b70f390066473800a8027004c406401780260b92002c013085a1e7409b88fb0182047c08b88710de619dc0024003800600ba00ac0070015004e310801a80232fdc005c7d500070044001800b059620ea008c803058e002a007c499001b000c401801300223a3c30780cd001e004c4618019001e004c0088289001a005c16080b30029005e0098410802b03cc6a8401380263a4c163881a8027004c3294011801e0044749881700220a24747860b0ca63a4c2b98ea5002a09742d48025002e007c01f80850055005e2b9890a802b05fc3298e930ae63a94008828902da065c00a801f121500562f586528023194c1638011002715cc3ea401184da00a427e8363001e0034329854f1d1e189c308860f1186004c28a875d0d360a4412a830d0022243a009c00f058e1f440aa815f13323a3c30580130db616ac1fb8d3680270964747860f02fe3a4c1ba84ef0daa19dc39e84490b0e19aa008c8f1151e02ec20c400f8b9e104400882c1118605fc007821b00720a240068e93004600f451780af0026005c6c082a30332373a008c8c305ee131409a88c6801f00a4747860f11863a4c0078a3f0022292c48280811471004601b8a2d010209d451c400f9d1e183c007826d005218340bf88c310ce173c1c1848309c60e4c2058e0f04ea0dac00a400f85120b1c0078029001a3a3c307817f118600ec00882c101660e4c17b8023802e355a008c03315ed003e2e78029001a3a3c307817f0ca6230c7498043008216dc2d883930082003c0118045053e046c0084023865a38cc2bb81c9039a011c00b8c851942327409f810f0045011e0e681c9008e1cfc1cf839b00fa377409f8db6808f07240e6873f00fa011c1d28ddb027e36d2023cde1027e36e2007c32d008e01147198017001e012c6f08197039207340248db8801f31740cc800f00262e72025ce33074a0e7c6ed8197039207346da804982ea1cfa023c2a30a46360463783a51af5011627381fb074a0e7c6e4404382fe172a020c3930082388470c839b199101060208e13073e32da020c397074a32fa01dc67708950036006802982fe21fa006c8c300520104747861101320a5c329854f0c1e)) (q (ReplayFast.packedGroup 3 0x48c001847b09d21d243a686910d4e1ca4340859d00322b144c1800515ce0da47e040198032212200ec0251111001e014802b000d004e009854f001e002409b802510b2222400f887a8027006c00481230006003423d80211052196c17f87948013002c01280090002102a004c01b0d82133c1a38343002a003c011801d194a002c0e680130012045c5dc81051a0a009a009c01b00162fdc007800d0046127431a8343022e006c36084cf002a003c08280131f51009638a800a80470004005401f8036003423d836b117e1d2402840118022006a007c01b0016003c393825f082100661b384891795001e012802f0065) (q (ReplayFast.packedGroup 2 0x1c42a801b002a003c002800b001a00040a88007095a32942a7800308f60dac21d872d0ca22ebc06487ea800f006c008800f001a001423d8015153e001c0044011801e2162004c00b00020044589855f003d001e1b58308800b002409b887b003600240098137001e003424e80070cb232942a7801d002e) (ReplayFast.packedGroup 0 0x18801b001e002c006800102a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31358 : (runProg 6 (evenMask 217) (s31358,get4 s31358 0) p31358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h79 h87 h94 h100 h104 h114 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u50 := (R (R (R (R (R Z4893 u12 12) u63 63) u76 76) u114 114) u127 127)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have good : Claims4 f s31358 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4797 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5415,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u7 Z1993 7),Z6484,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),Z7780,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z387,(R (R Z4898 u12 12) u76 76),Z387,Z387⟩,⟨(R u121 Z1276 121),(R (R Z5565 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,Z6793,Z2245,Z2245⟩,Z3335⟩,⟨⟨Z696,Z5083,Z696,Z696⟩,⟨(R u62 Z1509 62),(R (R Z5815 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2518 57),Z6939,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3609⟩,⟨⟨(R Z938 u3 3),Z5275,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1765,Z6160,Z1765,Z1765⟩,⟨Z2731,Z7274,Z2731,Z2731⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4817 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1115,Z5439,Z1115,Z1115⟩,⟨(R u121 Z2119 121),Z6600,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7829,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z466 u12 12),Z4929,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u28 Z1347 28),Z5612,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6832,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3386⟩,⟨⟨(R u79 Z754 79),(R (R Z5164 u63 63) u127 127),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1579 u15 15) u63 63),(R (R Z5870 u63 63) u127 127),(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨Z2623,Z7019,Z2623,Z2623⟩,Z3672⟩,⟨⟨Z973,Z5317,Z973,Z973⟩,⟨(R u36 Z1828 36),Z6240,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u126 Z2800 126),Z7466,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3881⟩⟩,⟨⟨⟨Z141,(R (R Z4851 u12 12) u76 76),Z141,Z141⟩,⟨(R u7 Z1149 7),Z5483,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2175,Z6708,Z2175,Z2175⟩,Z3071⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z4961,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R Z1392 u92 92),(R (R Z5652 u63 63) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2382 126),Z6870,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3469⟩,⟨⟨(R u1 Z823 1),Z5204,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6016,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2659,Z7073,Z2659,Z2659⟩,Z3750⟩,⟨⟨Z989,Z5348,Z989,Z989⟩,⟨(R Z1893 u5 5),Z6320,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2852,Z7586,Z2852,Z2852⟩,(R (R Z4753 u12 12) u76 76)⟩⟩,⟨⟨⟨Z293,(R (R Z4872 u12 12) u76 76),Z293,Z293⟩,⟨(R (R Z1229 u72 72) u87 87),Z5513,(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨Z2212,Z6744,Z2212,Z2212⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z631,Z4987,Z631,Z631⟩,⟨Z1450,Z5772,Z1450,Z1450⟩,⟨(R (R Z2448 u103 103) u127 127),Z6894,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3546⟩,⟨⟨Z885,Z5232,Z885,Z885⟩,⟨Z1706,Z6076,Z1706,Z1706⟩,⟨(R u50 Z2679 50),Z7168,(R u50 Z2679 50),(R u50 Z2679 50)⟩,Z3801⟩,⟨⟨(R Z1021 u92 92),Z5380,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6400,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2911,Z7669,Z2911,Z2911⟩,(R (R Z4775 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4802 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,Z5420,Z1077,Z1077⟩,⟨(R u104 Z2070 104),Z6504,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z2953 121),Z7793,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1288,(R (R Z5580 u63 63) u127 127),Z1288,Z1288⟩,⟨(R u36 Z2253 36),Z6806,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3352⟩,⟨⟨(R Z703 u94 94),Z5098,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u62 Z1516 62),(R (R Z5831 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u121 Z2550 121),Z6951,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3615⟩,⟨⟨(R Z943 u3 3),Z5288,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z1791 u3 3),Z6180,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R Z2741 u54 54),Z7298,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z4825 u12 12) u63 63) u76 76) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1126 u94 94),Z5460,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2126 121),Z6622,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),Z7852,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z483,Z4935,Z483,Z483⟩,⟨Z1358,(R (R Z5616 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2308,Z6849,Z2308,Z2308⟩,Z3417⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z5185,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨(R u79 Z1591 79),Z5960,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2640,Z7037,Z2640,Z2640⟩,Z3708⟩,⟨⟨Z977,Z5325,Z977,Z977⟩,⟨(R u36 Z1838 36),Z6260,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u126 Z2813 126),Z7490,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127),(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨Z1195,(R (R Z5487 u63 63) u127 127),Z1195,Z1195⟩,⟨Z2185,Z6715,Z2185,Z2185⟩,Z3105⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4968,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u28 Z1398 28),(R (R Z5724 u63 63) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2390 126),Z6880,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3488⟩,⟨⟨(R u65 Z847 65),Z5208,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1659,Z6028,Z1659,Z1659⟩,⟨Z2663,Z7099,Z2663,Z2663⟩,Z3759⟩,⟨⟨Z1000,Z5363,Z1000,Z1000⟩,⟨Z1903,Z6342,Z1903,Z1903⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z7605,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,(R (R Z4759 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4876 u12 12) u76 76),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1233 u72 72) u87 87),Z5518,(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨Z2222,Z6748,Z2222,Z2222⟩,(R u126 Z3198 126)⟩,⟨⟨Z652,Z5032,Z652,Z652⟩,⟨Z1470,(R (R Z5787 u63 63) u127 127),Z1470,Z1470⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6899,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3566⟩,⟨⟨Z904,Z5237,Z904,Z904⟩,⟨(R u50 (R u36 Z1724 36) 50),Z6100,(R u50 (R u36 Z1724 36) 50),(R u50 (R u36 Z1724 36) 50)⟩,⟨(R u36 Z2683 36),Z7215,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z3818⟩,⟨⟨Z1025,Z5388,Z1025,Z1025⟩,⟨(R u104 Z1954 104),Z6420,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u104 Z2920 104),Z7687,(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R (R Z4780 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4806 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,Z5426,Z1082,Z1082⟩,⟨(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),Z6528,(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104)⟩,⟨(R u121 Z2957 121),Z7801,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4913,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1313 u58 58),(R (R Z5586 u63 63) u127 127),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R Z2265 u12 12),Z6812,(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3372⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5126 u63 63) u127 127),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1553,(R (R Z5837 u63 63) u127 127),Z1553,Z1553⟩,⟨(R (R (R u50 Z2581 50) u54 54) u58 58),Z6967,(R (R (R u50 Z2581 50) u54 54) u58 58),(R (R (R u50 Z2581 50) u54 54) u58 58)⟩,Z3645⟩,⟨⟨Z958,Z5307,Z958,Z958⟩,⟨(R (R Z1815 u67 67) u100 100),Z6200,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2758,Z7387,Z2758,Z2758⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4830 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1135 7),Z5465,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2145,Z6648,Z2145,Z2145⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z488 u76 76),Z4942,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1381,Z5630,Z1381,Z1381⟩,⟨(R Z2318 u46 46),Z6857,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3427⟩,⟨⟨(R u79 Z787 79),Z5190,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u28 Z1611 28),Z5976,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2645,Z7050,Z2645,Z2645⟩,Z3715⟩,⟨⟨(R u28 Z981 28),Z5331,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R u36 Z1844 36) u40 40),Z6284,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨Z2826,Z7518,Z2826,Z2826⟩,(R (R Z4742 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R (R Z4863 u12 12) u76 76),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1205,Z5503,Z1205,Z1205⟩,⟨Z2194,Z6732,Z2194,Z2194⟩,(R Z3121 u92 92)⟩,⟨⟨Z609,Z4976,Z609,Z609⟩,⟨(R u28 Z1405 28),(R (R Z5749 u63 63) u127 127),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2401,Z6885,Z2401,Z2401⟩,Z3505⟩,⟨⟨(R u65 Z854 65),(R (R Z5221 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z6040,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u50 Z2667 50),Z7148,(R u50 Z2667 50),(R u50 Z2667 50)⟩,Z3763⟩,⟨⟨Z1008,Z5369,Z1008,Z1008⟩,⟨(R (R Z1920 u69 69) u103 103),Z6356,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2885,Z7628,Z2885,Z2885⟩,(R (R Z4765 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R (R (R Z4882 u12 12) u63 63) u76 76) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),(R (R Z5541 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2237,Z6760,Z2237,Z2237⟩,Z3319⟩,⟨⟨Z657,(R (R Z5055 u63 63) u127 127),Z657,Z657⟩,⟨Z1487,Z5794,Z1487,Z1487⟩,⟨(R u104 Z2489 104),Z6913,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3581⟩,⟨⟨(R Z914 u114 114),Z5243,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1743,Z6115,Z1743,Z1743⟩,⟨Z2701,Z7229,Z2701,Z2701⟩,Z3827⟩,⟨⟨(R Z1044 u5 5),Z5394,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u104 Z1962 104),Z6444,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z2939 57),Z7714,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4785 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4811 u12 12) u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1103,Z5433,Z1103,Z1103⟩,⟨(R u57 Z2095 57),Z6580,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),Z7814,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,Z4924,Z440,Z440⟩,⟨(R Z1339 u94 94),Z5606,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2280,Z6817,Z2280,Z2280⟩,Z3378⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5149,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1564,Z5866,Z1564,Z1564⟩,⟨(R (R (R u50 Z2586 50) u54 54) u58 58),Z6990,(R (R (R u50 Z2586 50) u54 54) u58 58),(R (R (R u50 Z2586 50) u54 54) u58 58)⟩,Z3653⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5311 u63 63) u127 127),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u36 Z1821 36),Z6224,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2767,Z7437,Z2767,Z2767⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4836 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),(R (R Z5472 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6668,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z3058 121)⟩,⟨⟨Z493,(R (R Z4951 u63 63) u127 127),Z493,Z493⟩,⟨(R Z1388 u92 92),Z5648,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2345,Z6863,Z2345,Z2345⟩,Z3443⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5195,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u28 Z1623 28),Z5996,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2651,Z7061,Z2651,Z2651⟩,Z3733⟩,⟨⟨(R u28 Z985 28),(R (R Z5339 u63 63) u127 127),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1877,Z6300,Z1877,Z1877⟩,⟨Z2837,Z7548,Z2837,Z2837⟩,(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1219,(R (R Z5508 u63 63) u127 127),Z1219,Z1219⟩,⟨Z2206,Z6739,Z2206,Z2206⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R (R Z623 u5 5) u15 15),Z4981,(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5759,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2428,Z6889,Z2428,Z2428⟩,Z3522⟩,⟨⟨(R u50 Z877 50),Z5226,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨(R u65 Z1698 65),Z6056,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u36 Z2672 36),Z7155,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3780⟩,⟨⟨(R Z1017 u92 92),Z5374,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1924,Z6376,Z1924,Z1924⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z7656,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,(R (R Z4770 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z4887 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1268 121),Z5551,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2241,Z6777,Z2241,Z2241⟩,Z3323⟩,⟨⟨Z683,Z5069,Z683,Z683⟩,⟨(R Z1498 u94 94),Z5807,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u104 Z2498 104),Z6928,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3587⟩,⟨⟨Z919,Z5266,Z919,Z919⟩,⟨(R (R Z1761 u100 100) u114 114),Z6128,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2716 u100 100) u114 114),Z7264,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z3833⟩,⟨⟨Z1058,(R (R Z5411 u63 63) u127 127),Z1058,Z1058⟩,⟨Z1969,Z6464,Z1969,Z1969⟩,⟨(R u57 Z2944 57),Z7769,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4791 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z4798 u12 12) u63 63) u76 76) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1074 u69 69),(R (R Z5416 u63 63) u127 127),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1995 7),Z6488,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2950 121),Z7783,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4899 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z5567,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2247 36),Z6795,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3337⟩,⟨⟨(R Z699 u94 94),(R (R Z5087 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 Z1510 62),(R (R Z5816 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2544 121),Z6940,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3610⟩,⟨⟨(R Z940 u3 3),(R (R Z5276 u63 63) u127 127),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u36 Z1773 36),Z6168,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2732,Z7287,Z2732,Z2732⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4819 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1118,(R (R Z5442 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u121 Z2121 121),Z6604,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7832,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z472,Z4932,Z472,Z472⟩,⟨(R u28 Z1349 28),Z5613,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6835,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3388⟩,⟨⟨Z758,Z5168,Z758,Z758⟩,⟨Z1580,(R (R Z5871 u63 63) u127 127),Z1580,Z1580⟩,⟨Z2632,Z7031,Z2632,Z2632⟩,Z3675⟩,⟨⟨Z974,Z5319,Z974,Z974⟩,⟨(R u36 Z1832 36),Z6244,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u126 Z2806 126),Z7483,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4733 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z4854 u12 12) u76 76),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z1182,Z5484,Z1182,Z1182⟩,⟨Z2177,Z6712,Z2177,Z2177⟩,(R u28 Z3080 28)⟩,⟨⟨(R u79 Z531 79),Z4962,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1393,Z5715,Z1393,Z1393⟩,⟨(R u126 Z2384 126),Z6872,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3470⟩,⟨⟨(R u65 Z840 65),Z5205,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6020,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2660,Z7076,Z2660,Z2660⟩,Z3753⟩,⟨⟨(R u28 Z990 28),Z5349,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1894 u5 5),Z6324,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R (R Z2872 u103 103) u127 127),Z7599,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,(R (R Z4754 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4873 u12 12) u76 76),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1230 u87 87),Z5514,(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2217,Z6745,Z2217,Z2217⟩,(R u62 Z3183 62)⟩,⟨⟨Z635,Z4988,Z635,Z635⟩,⟨Z1459,(R (R Z5782 u63 63) u127 127),Z1459,Z1459⟩,⟨Z2454,Z6895,Z2454,Z2454⟩,Z3547⟩,⟨⟨Z892,Z5233,Z892,Z892⟩,⟨Z1712,Z6080,Z1712,Z1712⟩,⟨(R u50 (R u36 Z2680 36) 50),Z7170,(R u50 (R u36 Z2680 36) 50),(R u50 (R u36 Z2680 36) 50)⟩,Z3803⟩,⟨⟨(R Z1022 u92 92),(R (R Z5381 u63 63) u127 127),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u104 Z1951 104),Z6404,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u104 Z2914 104),Z7671,(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R (R Z4776 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4803 u12 12) u76 76),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1078,Z5421,Z1078,Z1078⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z6508,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u121 Z2954 121),Z7794,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 Z1299 28),(R (R Z5583 u63 63) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2254,Z6807,Z2254,Z2254⟩,Z3353⟩,⟨⟨(R Z704 u94 94),(R (R Z5101 u63 63) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u62 Z1518 62),Z5833,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u121 Z2551 121),Z6952,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3620⟩,⟨⟨Z945,Z5289,Z945,Z945⟩,⟨Z1805,Z6184,Z1805,Z1805⟩,⟨(R Z2744 u54 54),Z7303,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4827 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1127 u94 94),Z5462,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2128 121),Z6628,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3021 57)⟩,⟨⟨Z485,(R (R Z4936 u63 63) u127 127),Z485,Z485⟩,⟨Z1359,Z5617,Z1359,Z1359⟩,⟨Z2310,Z6852,Z2310,Z2310⟩,Z3422⟩,⟨⟨(R Z782 u15 15),Z5187,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R (R Z1601 u87 87) u127 127),Z5964,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2642,Z7046,Z2642,Z2642⟩,Z3710⟩,⟨⟨(R u28 Z978 28),(R (R Z5326 u63 63) u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R u36 Z1839 36) u40 40),Z6264,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R u126 Z2818 126),Z7499,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4737 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R Z4859 u12 12) u76 76),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨Z1197,(R (R Z5493 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2186,Z6718,Z2186,Z2186⟩,(R Z3118 u128 128)⟩,⟨⟨Z599,Z4969,Z599,Z599⟩,⟨(R u28 Z1399 28),Z5730,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u126 Z2391 126),Z6881,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3498⟩,⟨⟨(R u65 Z849 65),Z5209,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z6030,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2664,Z7111,Z2664,Z2664⟩,Z3760⟩,⟨⟨Z1002,Z5364,Z1002,Z1002⟩,⟨Z1905,Z6344,Z1905,Z1905⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z7608,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,(R (R Z4760 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4879 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1235,(R (R Z5520 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2224,Z6749,Z2224,Z2224⟩,(R u126 Z3207 126)⟩,⟨⟨Z653,(R (R Z5035 u63 63) u127 127),Z653,Z653⟩,⟨Z1472,(R (R Z5788 u63 63) u127 127),Z1472,Z1472⟩,⟨(R u104 Z2482 104),Z6900,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3568⟩,⟨⟨Z907,Z5238,Z907,Z907⟩,⟨(R u50 (R u36 Z1726 36) 50),Z6104,(R u50 (R u36 Z1726 36) 50),(R u50 (R u36 Z1726 36) 50)⟩,⟨(R u36 Z2686 36),Z7221,(R u36 Z2686 36),(R u36 Z2686 36)⟩,Z3823⟩,⟨⟨Z1027,(R (R Z5389 u63 63) u127 127),Z1027,Z1027⟩,⟨Z1957,Z6424,Z1957,Z1957⟩,⟨(R u104 Z2923 104),Z7701,(R u104 Z2923 104),(R u104 Z2923 104)⟩,(R (R Z4781 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4808 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1087,Z5427,Z1087,Z1087⟩,⟨Z2083,Z6532,Z2083,Z2083⟩,⟨(R u121 Z2958 121),Z7802,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4921,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,Z5599,Z1322,Z1322⟩,⟨Z2269,Z6814,Z2269,Z2269⟩,Z3373⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5138,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1554,(R (R Z5846 u63 63) u127 127),Z1554,Z1554⟩,⟨(R (R (R u50 Z2582 50) u54 54) u58 58),Z6978,(R (R (R u50 Z2582 50) u54 54) u58 58),(R (R (R u50 Z2582 50) u54 54) u58 58)⟩,Z3647⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z5308,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z6204,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2761,Z7392,Z2761,Z2761⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4833 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1137 7),Z5468,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6652,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z489 u76 76),Z4943,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1384,(R (R Z5631 u63 63) u127 127),Z1384,Z1384⟩,⟨(R Z2320 u46 46),Z6859,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3428⟩,⟨⟨(R u79 Z788 79),(R (R Z5191 u63 63) u127 127),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u28 Z1612 28),Z5980,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2646,Z7051,Z2646,Z2646⟩,Z3718⟩,⟨⟨Z982,Z5332,Z982,Z982⟩,⟨Z1871,Z6288,Z1871,Z1871⟩,⟨Z2828,Z7520,Z2828,Z2828⟩,(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z4864 u12 12) u76 76),Z247,Z247⟩,⟨Z1206,Z5504,Z1206,Z1206⟩,⟨Z2196,Z6735,Z2196,Z2196⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z618,Z4977,Z618,Z618⟩,⟨(R u28 Z1407 28),(R (R Z5752 u63 63) u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2402,Z6886,Z2402,Z2402⟩,Z3517⟩,⟨⟨(R u65 Z856 65),Z5222,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),Z6044,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u50 Z2668 50),Z7150,(R u50 Z2668 50),(R u50 Z2668 50)⟩,Z3775⟩,⟨⟨Z1009,Z5371,Z1009,Z1009⟩,⟨(R (R Z1921 u69 69) u103 103),Z6360,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z7639,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,(R (R Z4766 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15),(R (R Z4884 u12 12) u76 76),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15)⟩,⟨(R u57 Z1250 57),Z5547,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2238,Z6761,Z2238,Z2238⟩,Z3320⟩,⟨⟨Z663,Z5060,Z663,Z663⟩,⟨(R Z1495 u94 94),(R (R Z5795 u63 63) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u104 Z2491 104),Z6915,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3583⟩,⟨⟨(R Z915 u114 114),Z5244,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1756,Z6116,Z1756,Z1756⟩,⟨Z2710,Z7244,Z2710,Z2710⟩,Z3828⟩,⟨⟨(R Z1046 u5 5),Z5395,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u104 Z1963 104),Z6448,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2940 57),Z7727,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4786 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127),Z35,Z35⟩,⟨Z1105,Z5434,Z1105,Z1105⟩,⟨(R u121 Z2112 121),Z6588,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2962 121),Z7817,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z459,Z4926,Z459,Z459⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5607 u63 63) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2289 u100 100),Z6821,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3382⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5153,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R Z1574 u15 15),(R (R Z5867 u63 63) u127 127),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2613,Z7005,Z2613,Z2613⟩,Z3658⟩,⟨⟨Z970,(R (R Z5312 u63 63) u127 127),Z970,Z970⟩,⟨(R u36 Z1822 36),Z6228,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2769,Z7440,Z2769,Z2769⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z4837 u12 12) u63 63) u76 76) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),Z5473,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6672,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z4952,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R Z1389 u92 92),(R (R Z5649 u63 63) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2346,Z6865,Z2346,Z2346⟩,Z3445⟩,⟨⟨Z811,Z5197,Z811,Z811⟩,⟨(R Z1630 u64 64),Z6000,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2655,Z7064,Z2655,Z2655⟩,Z3737⟩,⟨⟨Z986,Z5341,Z986,Z986⟩,⟨Z1879,Z6304,Z1879,Z1879⟩,⟨(R Z2846 u63 63),Z7562,(R Z2846 u63 63),(R Z2846 u63 63)⟩,(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4868 u12 12) u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1221,Z5510,Z1221,Z1221⟩,⟨Z2207,Z6740,Z2207,Z2207⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z4982,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R (R Z5760 u63 63) u127 127),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R u79 Z2431 79),Z6890,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3524⟩,⟨⟨(R u50 Z879 50),Z5227,(R u50 Z879 50),(R u50 Z879 50)⟩,⟨(R u65 Z1700 65),Z6060,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u36 Z2674 36),Z7156,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3782⟩,⟨⟨(R Z1018 u92 92),Z5375,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1931,Z6380,Z1931,Z1931⟩,⟨Z2905,Z7660,Z2905,Z2905⟩,(R (R Z4771 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),(R (R Z5558 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,Z6780,Z2242,Z2242⟩,Z3325⟩,⟨⟨Z689,(R (R Z5072 u63 63) u127 127),Z689,Z689⟩,⟨Z1499,(R (R Z5810 u63 63) u127 127),Z1499,Z1499⟩,⟨(R Z2503 u128 128),Z6932,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3589⟩,⟨⟨Z922,(R (R Z5267 u63 63) u127 127),Z922,Z922⟩,⟨(R (R Z1762 u100 100) u114 114),Z6136,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2717 u100 100),Z7265,(R Z2717 u100 100),(R Z2717 u100 100)⟩,Z3835⟩,⟨⟨Z1067,Z5412,Z1067,Z1067⟩,⟨Z1975,Z6468,Z1975,Z1975⟩,⟨(R u57 Z2945 57),Z7772,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4792 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4799 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R Z5417 u63 63) u127 127),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u7 Z1996 7),Z6492,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2951 121),Z7791,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4900 u12 12) u63 63) u76 76) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5569,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,Z6799,Z2248,Z2248⟩,Z3341⟩,⟨⟨(R Z701 u94 94),Z5088,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u62 Z1513 62),Z5828,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u121 Z2547 121),Z6942,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3611⟩,⟨⟨(R Z941 u3 3),Z5277,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1779,Z6172,Z1779,Z1779⟩,⟨Z2735,Z7288,Z2735,Z2735⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4822 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1123 u94 94),Z5454,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2123 121),Z6608,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7840,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z473,Z4933,Z473,Z473⟩,⟨Z1352,Z5614,Z1352,Z1352⟩,⟨(R (R Z2294 u76 76) u100 100),Z6837,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3413⟩,⟨⟨Z774,Z5170,Z774,Z774⟩,⟨(R u79 Z1582 79),(R (R Z5872 u63 63) u127 127),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2634,Z7032,Z2634,Z2634⟩,Z3677⟩,⟨⟨(R u28 Z975 28),Z5323,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1833 36),Z6248,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u126 Z2807 126),Z7484,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4856 u12 12) u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1187,Z5485,Z1187,Z1187⟩,⟨Z2180,Z6713,Z2180,Z2180⟩,(R u28 Z3091 28)⟩,⟨⟨Z535,(R (R Z4965 u63 63) u127 127),Z535,Z535⟩,⟨(R u28 Z1395 28),(R (R Z5716 u63 63) u127 127),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u126 Z2386 126),Z6878,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3471⟩,⟨⟨(R u65 Z843 65),Z5206,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6022,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2661,Z7078,Z2661,Z2661⟩,Z3754⟩,⟨⟨Z997,Z5350,Z997,Z997⟩,⟨(R Z1897 u5 5),Z6328,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R (R Z2873 u87 87) u127 127),Z7601,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,(R (R Z4755 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4874 u12 12) u76 76),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1231 u72 72) u87 87),Z5516,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2219,Z6746,Z2219,Z2219⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64)⟩,⟨⟨(R u79 Z641 79),(R (R Z4990 u63 63) u127 127),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1461,Z5784,Z1461,Z1461⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6897,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3548⟩,⟨⟨Z895,(R (R Z5234 u63 63) u127 127),Z895,Z895⟩,⟨(R u50 Z1720 50),Z6092,(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨(R u50 Z2681 50),Z7181,(R u50 Z2681 50),(R u50 Z2681 50)⟩,Z3805⟩,⟨⟨Z1023,Z5382,Z1023,Z1023⟩,⟨(R u104 Z1952 104),Z6408,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u104 Z2916 104),Z7683,(R u104 Z2916 104),(R u104 Z2916 104)⟩,(R (R Z4777 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4804 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,Z5422,Z1079,Z1079⟩,⟨(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),Z6512,(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104)⟩,⟨(R u121 Z2955 121),Z7796,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4904,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1300 28),Z5584,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u36 Z2256 36),Z6810,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3355⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5105,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u62 Z1519 62),(R (R Z5834 u63 63) u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2556 u114 114),Z6955,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3642⟩,⟨⟨Z947,Z5290,Z947,Z947⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6188,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2748,Z7366,Z2748,Z2748⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4828 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1128 u94 94),(R (R Z5463 u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2131,Z6632,Z2131,Z2131⟩,(R u57 Z3022 57)⟩,⟨⟨Z486,Z4938,Z486,Z486⟩,⟨Z1360,(R (R Z5624 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2313,Z6854,Z2313,Z2313⟩,Z3424⟩,⟨⟨(R (R Z783 u12 12) u15 15),Z5188,(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨Z1606,Z5968,Z1606,Z1606⟩,⟨Z2643,Z7047,Z2643,Z2643⟩,Z3712⟩,⟨⟨(R u28 Z979 28),Z5327,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R u36 Z1841 36) u40 40),Z6268,(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨(R Z2821 u114 114),Z7508,(R Z2821 u114 114),(R Z2821 u114 114)⟩,(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R (R Z4860 u12 12) u76 76),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1200,Z5499,Z1200,Z1200⟩,⟨Z2187,Z6723,Z2187,Z2187⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨Z605,Z4971,Z605,Z605⟩,⟨(R u28 Z1401 28),(R (R Z5731 u63 63) u127 127),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u126 Z2393 126),Z6883,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3501⟩,⟨⟨(R u65 Z851 65),Z5212,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1666 1),Z6032,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,Z7120,Z2665,Z2665⟩,Z3761⟩,⟨⟨Z1003,Z5366,Z1003,Z1003⟩,⟨Z1914,Z6348,Z1914,Z1914⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z7610,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,(R (R Z4763 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4880 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1239 57),Z5532,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2225,Z6751,Z2225,Z2225⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨Z654,(R (R Z5050 u63 63) u127 127),Z654,Z654⟩,⟨Z1484,Z5792,Z1484,Z1484⟩,⟨(R u104 Z2485 104),Z6902,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3569⟩,⟨⟨(R Z912 u114 114),Z5239,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u50 Z1729 50),Z6108,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2697,Z7223,Z2697,Z2697⟩,Z3824⟩,⟨⟨Z1032,Z5390,Z1032,Z1032⟩,⟨Z1960,Z6428,Z1960,Z1960⟩,⟨(R Z2926 u128 128),Z7705,(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R (R Z4782 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4809 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R (R Z5430 u63 63) u127 127),Z1088,Z1088⟩,⟨(R u57 Z2086 57),Z6572,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2959 121),Z7806,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4922,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5600,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2271,Z6815,Z2271,Z2271⟩,Z3375⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5147 u63 63) u127 127),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1555,(R (R Z5852 u63 63) u127 127),Z1555,Z1555⟩,⟨(R (R u50 Z2584 50) u58 58),Z6980,(R (R u50 Z2584 50) u58 58),(R (R u50 Z2584 50) u58 58)⟩,Z3649⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R (R Z5309 u63 63) u127 127),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6208,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2764,Z7393,Z2764,Z2764⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4834 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),Z5469,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6660,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z490 u76 76),Z4948,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1385,Z5643,Z1385,Z1385⟩,⟨Z2342,Z6861,Z2342,Z2342⟩,Z3430⟩,⟨⟨(R u79 Z794 79),Z5193,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1614,Z5984,Z1614,Z1614⟩,⟨Z2648,Z7055,Z2648,Z2648⟩,Z3722⟩,⟨⟨Z983,Z5336,Z983,Z983⟩,⟨Z1873,Z6292,Z1873,Z1873⟩,⟨Z2829,Z7539,Z2829,Z2829⟩,(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,(R (R Z4865 u12 12) u76 76),Z267,Z267⟩,⟨Z1207,(R (R Z5505 u63 63) u127 127),Z1207,Z1207⟩,⟨Z2198,Z6736,Z2198,Z2198⟩,Z3124⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z4978 u63 63) u127 127),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u28 Z1409 28),Z5753,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2425 u15 15) u63 63),Z6887,(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,Z3519⟩,⟨⟨Z864,Z5224,Z864,Z864⟩,⟨(R u65 Z1694 65),Z6048,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u50 (R u36 Z2669 36) 50),Z7152,(R u50 (R u36 Z2669 36) 50),(R u50 (R u36 Z2669 36) 50)⟩,Z3776⟩,⟨⟨Z1012,(R (R Z5372 u63 63) u127 127),Z1012,Z1012⟩,⟨(R Z1922 u69 69),Z6368,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7641,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R (R (R Z4767 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z4885 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1251 57),Z5549,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2239,Z6762,Z2239,Z2239⟩,Z3321⟩,⟨⟨(R Z675 u46 46),Z5065,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1496 u94 94),Z5800,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2493,Z6919,Z2493,Z2493⟩,Z3585⟩,⟨⟨(R Z916 u114 114),Z5245,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6120,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7259,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3829⟩,⟨⟨(R Z1047 u5 5),(R (R Z5396 u63 63) u127 127),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R u104 Z1966 104),Z6452,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2942 57),Z7728,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4789 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4813 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,Z5435,Z1108,Z1108⟩,⟨(R u121 Z2115 121),Z6592,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2963 121),Z7821,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4927,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1341,Z5608,Z1341,Z1341⟩,⟨(R (R Z2290 u76 76) u100 100),Z6822,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3384⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5156 u63 63) u127 127),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R (R Z1577 u15 15) u63 63),(R (R Z5868 u63 63) u127 127),(R (R Z1577 u15 15) u63 63),(R (R Z1577 u15 15) u63 63)⟩,⟨Z2619,Z7009,Z2619,Z2619⟩,Z3663⟩,⟨⟨Z971,Z5314,Z971,Z971⟩,⟨(R u36 Z1826 36),Z6232,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2770,Z7457,Z2770,Z2770⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4849 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),Z5477,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2166,Z6695,Z2166,Z2166⟩,(R u121 Z3060 121)⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z4953,(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R Z1390 u92 92),Z5650,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2377 126),Z6867,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3446⟩,⟨⟨(R u1 Z814 1),Z5198,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1640,Z6004,Z1640,Z1640⟩,⟨Z2657,Z7065,Z2657,Z2657⟩,Z3738⟩,⟨⟨(R u28 Z987 28),Z5342,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1885,Z6308,Z1885,Z1885⟩,⟨(R Z2850 u63 63),Z7569,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R (R Z4751 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,(R (R Z4869 u12 12) u76 76),Z290,Z290⟩,⟨Z1223,Z5511,Z1223,Z1223⟩,⟨Z2208,Z6741,Z2208,Z2208⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u79 Z628 79),Z4983,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5766,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u79 Z2434 79),Z6892,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3534⟩,⟨⟨Z881,Z5230,Z881,Z881⟩,⟨(R u65 Z1701 65),Z6068,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u50 Z2677 50),Z7159,(R u50 Z2677 50),(R u50 Z2677 50)⟩,Z3783⟩,⟨⟨Z1019,Z5377,Z1019,Z1019⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6392,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u104 Z2907 104),Z7663,(R u104 Z2907 104),(R u104 Z2907 104)⟩,(R (R Z4773 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z4894 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),Z5562,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2243,Z6786,Z2243,Z2243⟩,Z3326⟩,⟨⟨Z691,Z5078,Z691,Z691⟩,⟨(R u62 Z1504 62),Z5812,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u57 (R u50 Z2509 50) 57),Z6933,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z3594⟩,⟨⟨Z926,Z5268,Z926,Z926⟩,⟨(R Z1763 u114 114),Z6144,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7268,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z3837⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5413,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1990 7),Z6472,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),Z7774,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4795 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4800 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,Z5418,Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z6500,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2952 121),Z7792,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4901 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z5577,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u36 Z2250 36),Z6804,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3351⟩,⟨⟨(R Z702 u94 94),Z5089,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u62 Z1515 62),Z5829,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 Z2548 121),Z6944,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3613⟩,⟨⟨(R Z942 u3 3),(R (R Z5284 u63 63) u127 127),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1782,Z6176,Z1782,Z1782⟩,⟨Z2738,Z7294,Z2738,Z2738⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4824 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1124 u94 94),Z5456,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2125 121),Z6620,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3018,Z7849,Z3018,Z3018⟩⟩,⟨⟨Z476,Z4934,Z476,Z476⟩,⟨Z1353,Z5615,Z1353,Z1353⟩,⟨Z2295,Z6848,Z2295,Z2295⟩,Z3415⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R (R Z5171 u63 63) u127 127),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨(R u79 Z1585 79),Z5956,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2637,Z7034,Z2637,Z2637⟩,Z3707⟩,⟨⟨Z976,Z5324,Z976,Z976⟩,⟨(R u36 Z1834 36),Z6252,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u126 Z2812 126),Z7486,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4735 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R (R Z4857 u12 12) u76 76),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨Z1193,Z5486,Z1193,Z1193⟩,⟨Z2183,Z6714,Z2183,Z2183⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u79 Z538 79),Z4966,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u28 Z1396 28),Z5717,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u126 Z2388 126),Z6879,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3472⟩,⟨⟨(R u65 Z845 65),(R (R Z5207 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6024,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2662,Z7084,Z2662,Z2662⟩,Z3756⟩,⟨⟨Z999,(R (R Z5351 u63 63) u127 127),Z999,Z999⟩,⟨Z1902,Z6340,Z1902,Z1902⟩,⟨(R (R Z2874 u87 87) u103 103),Z7604,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,(R (R Z4758 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R (R Z4875 u12 12) u63 63) u76 76) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5517,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2220,Z6747,Z2220,Z2220⟩,(R u126 Z3197 126)⟩,⟨⟨(R Z650 u69 69),Z5031,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1469,(R (R Z5785 u63 63) u127 127),Z1469,Z1469⟩,⟨(R (R Z2477 u46 46) u64 64),Z6898,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3550⟩,⟨⟨Z901,Z5236,Z901,Z901⟩,⟨(R u36 Z1723 36),Z6096,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u50 (R u36 Z2682 36) 50),Z7184,(R u50 (R u36 Z2682 36) 50),(R u50 (R u36 Z2682 36) 50)⟩,Z3806⟩,⟨⟨Z1024,Z5386,Z1024,Z1024⟩,⟨(R u104 Z1953 104),Z6416,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2917,Z7685,Z2917,Z2917⟩,(R (R Z4779 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4805 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1081,Z5423,Z1081,Z1081⟩,⟨(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),Z6524,(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104)⟩,⟨(R u121 Z2956 121),Z7799,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4905,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1302 28),(R (R Z5585 u63 63) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u36 Z2259 36),Z6811,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3357⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5118,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u62 Z1520 62),(R (R Z5836 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u50 Z2576 50),Z6957,(R u50 Z2576 50),(R u50 Z2576 50)⟩,Z3644⟩,⟨⟨Z952,(R (R Z5291 u63 63) u127 127),Z952,Z952⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6192,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2752,Z7375,Z2752,Z2752⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4829 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1132 7),Z5464,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z6644,Z2136,Z2136⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z487 u76 76),Z4941,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1378,Z5628,Z1378,Z1378⟩,⟨(R Z2316 u46 46),Z6856,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3425⟩,⟨⟨(R Z784 u12 12),(R (R Z5189 u63 63) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1609,Z5972,Z1609,Z1609⟩,⟨Z2644,Z7049,Z2644,Z2644⟩,Z3713⟩,⟨⟨Z980,Z5330,Z980,Z980⟩,⟨(R u36 Z1842 36),Z6272,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2825,Z7510,Z2825,Z2825⟩,(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R Z4861 u12 12) u76 76),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨Z1203,(R (R Z5502 u63 63) u127 127),Z1203,Z1203⟩,⟨Z2189,Z6731,Z2189,Z2189⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨Z606,Z4975,Z606,Z606⟩,⟨(R u28 Z1403 28),Z5748,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u126 Z2394 126),Z6884,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3503⟩,⟨⟨(R u65 Z853 65),Z5218,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1672 1),Z6036,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2666,Z7141,Z2666,Z2666⟩,Z3762⟩,⟨⟨Z1006,Z5368,Z1006,Z1006⟩,⟨(R (R Z1919 u69 69) u103 103),Z6352,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2878,Z7614,Z2878,Z2878⟩,(R (R Z4764 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4881 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),Z5538,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2236,Z6757,Z2236,Z2236⟩,Z3318⟩,⟨⟨Z655,(R (R Z5053 u63 63) u127 127),Z655,Z655⟩,⟨Z1485,Z5793,Z1485,Z1485⟩,⟨Z2487,Z6910,Z2487,Z2487⟩,Z3570⟩,⟨⟨(R Z913 u114 114),Z5242,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u50 Z1732 50),Z6112,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨Z2699,Z7226,Z2699,Z2699⟩,Z3826⟩,⟨⟨Z1038,Z5393,Z1038,Z1038⟩,⟨(R u104 Z1961 104),Z6440,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z2938 57),Z7708,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4810 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1098 u54 54),Z5432,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u57 Z2089 57),Z6576,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2960 121),Z7813,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4923,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5604,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2274,Z6816,Z2274,Z2274⟩,Z3376⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5148,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1558,Z5864,Z1558,Z1558⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),Z6988,(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,Z3651⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z5310,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R u36 Z1820 36),Z6212,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2766,Z7395,Z2766,Z2766⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4835 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),Z5471,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2160 u58 58),Z6664,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z492 u76 76),Z4950,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1387,(R (R Z5646 u63 63) u127 127),Z1387,Z1387⟩,⟨Z2344,Z6862,Z2344,Z2344⟩,Z3441⟩,⟨⟨Z800,Z5194,Z800,Z800⟩,⟨(R u28 Z1617 28),Z5988,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2649,Z7059,Z2649,Z2649⟩,Z3732⟩,⟨⟨(R u28 Z984 28),Z5338,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1876,Z6296,Z1876,Z1876⟩,⟨Z2832,Z7542,Z2832,Z2832⟩,(R (R Z4748 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4866 u12 12) u76 76),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1208,(R (R Z5507 u63 63) u127 127),Z1208,Z1208⟩,⟨Z2200,Z6737,Z2200,Z2200⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z4980,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u28 Z1412 28),Z5754,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R Z2427 u15 15) u63 63),Z6888,(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,Z3521⟩,⟨⟨Z869,Z5225,Z869,Z869⟩,⟨(R u65 Z1695 65),Z6052,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2671,Z7154,Z2671,Z2671⟩,Z3778⟩,⟨⟨Z1015,Z5373,Z1015,Z1015⟩,⟨(R (R Z1923 u69 69) u103 103),Z6372,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z7652,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,(R (R Z4768 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z4886 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1265 121),(R (R Z5550 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2240,Z6764,Z2240,Z2240⟩,Z3322⟩,⟨⟨Z679,Z5068,Z679,Z679⟩,⟨(R Z1497 u94 94),(R (R Z5801 u63 63) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u104 Z2495 104),Z6923,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3586⟩,⟨⟨Z917,(R (R Z5246 u63 63) u127 127),Z917,Z917⟩,⟨(R Z1760 u100 100),Z6124,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2715 u100 100) u114 114),Z7261,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3830⟩,⟨⟨(R Z1049 u5 5),(R (R Z5402 u63 63) u127 127),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z1968,Z6460,Z1968,Z1968⟩,⟨(R u57 Z2943 57),Z7730,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4790 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4816 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,Z5438,Z1114,Z1114⟩,⟨(R u121 Z2117 121),Z6596,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2964 121),Z7828,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4928,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u28 Z1346 28),Z5609,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2291 u76 76),Z6827,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3385⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5157,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R (R Z1578 u15 15) u63 63),Z5869,(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,⟨Z2620,Z7014,Z2620,Z2620⟩,Z3666⟩,⟨⟨(R u28 Z972 28),Z5316,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1827 36),Z6236,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2771,Z7458,Z2771,Z2771⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4850 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),(R (R Z5480 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2173,Z6704,Z2173,Z2173⟩,(R Z3069 u127 127)⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),Z4958,(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R Z1391 u92 92),(R (R Z5651 u63 63) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2380 126),Z6868,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3458⟩,⟨⟨(R u1 Z817 1),Z5200,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1653 u92 92) u94 94),Z6008,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2658,Z7069,Z2658,Z2658⟩,Z3739⟩,⟨⟨(R u28 Z988 28),Z5344,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1888,Z6316,Z1888,Z1888⟩,⟨(R Z2851 u63 63),Z7584,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R (R Z4752 u12 12) u76 76)⟩⟩,⟨⟨⟨Z292,(R (R Z4871 u12 12) u76 76),Z292,Z292⟩,⟨Z1226,Z5512,Z1226,Z1226⟩,⟨Z2210,Z6742,Z2210,Z2210⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u79 Z629 79),Z4986,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1447,(R (R Z5767 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u79 Z2440 79),Z6893,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3545⟩,⟨⟨(R u50 Z882 50),Z5231,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R u65 Z1703 65),Z6072,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u50 (R u36 Z2678 36) 50),Z7161,(R u50 (R u36 Z2678 36) 50),(R u50 (R u36 Z2678 36) 50)⟩,Z3784⟩,⟨⟨(R Z1020 u92 92),Z5378,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6396,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u104 Z2910 104),Z7665,(R u104 Z2910 104),(R u104 Z2910 104)⟩,(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1274 121),Z5564,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u36 Z2244 36),Z6791,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3331⟩,⟨⟨Z693,Z5080,Z693,Z693⟩,⟨(R u62 Z1507 62),(R (R Z5813 u63 63) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u57 (R u50 Z2512 50) 57),Z6937,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z3606⟩,⟨⟨Z935,Z5272,Z935,Z935⟩,⟨(R (R Z1764 u100 100) u114 114),Z6148,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2719,Z7270,Z2719,Z2719⟩,Z3840⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R (R Z5414 u63 63) u127 127),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u7 Z1992 7),Z6480,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7778,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R (R Z4796 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31358 ok31358)
