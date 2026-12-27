import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s36486 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277083) (lf 6494019617145101828134) (lf 57349)) (node (lf 11476967587) (lf 1035930175722176523) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 8412616117599299239990) (lf 1630279) (lf 1630279)) (node (lf 6241820701) (lf 5682263784414951669772) (lf 6241820701) (lf 6241820701))) (node (node (lf 2751602697) (lf 3342663) (lf 936856486981271620) (lf 2751602697)) (node (lf 26941055131661) (lf 1117015862219309152) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 8634031099575349706824) (lf 44535388872717) (lf 44535388872717)) (node (lf 13134604257418382426148) (lf 6493929535256949604372) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 5435957257) (lf 3252619) (lf 5435957257) (lf 5435957257)) (node (lf 12550856883) (lf 8412670146501176623132) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556937) (lf 891787500862357512) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941613) (lf 936831191234117654) (lf 1941613) (lf 1941613))) (node (node (lf 85231410240267290920763402) (lf 116557292929064) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 1053965465221333032) (lf 1564735) (lf 1564735)) (node (lf 118211661586583) (lf 999873890375434248) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798679) (lf 7674755346455666966554) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1335429) (lf 3162407) (lf 972878685722574886) (lf 1335429)) (node (lf 11611185315) (lf 1053952273028038728) (lf 11611185315) (lf 11611185315)) (node (lf 8486466157489772093574) (lf 9150548930943806783542) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6510338127) (lf 6124994649384040972300) (lf 6510338127) (lf 6510338127))) (node (node (lf 1400971) (lf 3342673) (lf 7674755366246876266558) (lf 1400971)) (node (lf 130304007577741) (lf 900805692213231644) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301381) (lf 8486457149184428113996) (lf 121510062301381) (lf 121510062301381)) (node (lf 65427854647335) (lf 101165002129428) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 5570224147) (lf 3539325) (lf 5570224147) (lf 5570224147)) (node (lf 34638307581975) (lf 9150638988642703196188) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916739) (lf 7453115184498247565320) (lf 14295916739) (lf 14295916739)) (node (lf 15906480301) (lf 7453250300183650320406) (lf 15906480301) (lf 15906480301))) (node (node (lf 18143888187405) (lf 900814492534374444) (lf 18143888187405) (lf 18143888187405)) (node (lf 12752191664) (lf 7896044227642150830124) (lf 12752191664) (lf 12752191664)) (node (lf 53332287348809) (lf 7305658325498614562824) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905708208312) (lf 909820588183601184) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 2483101701) (lf 3506477) (lf 7453277332776530870314) (lf 2483101701)) (node (lf 127005338427555) (lf 1117004865827602443) (lf 127005338427555) (lf 127005338427555)) (node (lf 110514274869385) (lf 7822338323837052616762) (lf 110514274869385) (lf 110514274869385)) (node (lf 12986944728738600517712) (lf 855760899175350284) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7527046280383705464964) (lf 3408225) (lf 8781587036667273412678) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 8633850931400998748188) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 9150639015030982262860) (lf 5302214727) (lf 5302214727)) (node (lf 1892581) (lf 7453250299084138692628) (lf 1892581) (lf 1892581))) (node (node (lf 14295474325) (lf 85770966990876) (lf 14295474325) (lf 14295474325)) (node (lf 105015642742935) (lf 1026920777309929512) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307530389) (lf 8781316786604770230280) (lf 119311307530389) (lf 119311307530389)) (node (lf 1941713) (lf 7453367393773962166294) (lf 1941713) (lf 1941713))) (node (node (lf 120956816359564) (lf 1053936877918584843) (lf 120956816359564) (lf 120956816359564)) (node (lf 13624729795) (lf 8412634126500250615852) (lf 13624729795) (lf 13624729795)) (node (lf 123709622509781) (lf 8781442887394336833544) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326211) (lf 999906875724562464) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 7969849220534656024624) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 1035945571099918422) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7969930299079227113608) (lf 8486529196882861523002) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7181475939) (lf 8781415867995595816972) (lf 7181475939) (lf 7181475939))) (node (node (lf 1433739) (lf 3391851) (lf 1433739) (lf 1433739)) (node (lf 11215841098488869093392) (lf 9150422815860589019164) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781650092566125297862) (lf 8412724221582542372950) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13355938164705535475754) (lf 7674755343157132083220) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 7896026205551422750854) (lf 1026906486276390940) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11584834534455804051498) (lf 954875276826345512) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 52232641470487) (lf 7010456377123196321800) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023603) (lf 855768595756744730) (lf 2023603) (lf 2023603))) (node (node (lf 14966579351) (lf 1035927978913873974) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853827) (lf 8486511174787770613804) (lf 117111478853827) (lf 117111478853827)) (node (lf 14967087307) (lf 8781532959386884407304) (lf 14967087307) (lf 14967087307)) (node (lf 3162383) (lf 7969759141945038684196) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548869) (lf 3391773) (lf 7674611237864660615206) (lf 548869)) (node (lf 12013854883) (lf 1116994971229945914) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 8265060179407863906358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1810637) (lf 6272559594774731063308) (lf 1810637) (lf 1810637))) (node (node (lf 900799099506311300) (lf 3342667) (lf 936857586492899398) (lf 900799099506311300)) (node (lf 26941055082509) (lf 1117018060974129252) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 9150548940839411433544) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676963) (lf 7453160227091591118868) (lf 15906676963) (lf 15906676963))) (node (node (lf 9731940489) (lf 3449251) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 8265105201110486532124) (lf 12550824083) (lf 12550824083)) (node (lf 14027432081) (lf 972859990736568342) (lf 14027432081) (lf 14027432081)) (node (lf 7315693645) (lf 6272631657866327261206) (lf 7315693645) (lf 7315693645))) (node (node (lf 102815008792731) (lf 125353386082344) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309039) (lf 1117018059967332392) (lf 4228309039) (lf 4228309039)) (node (lf 135804116066455) (lf 6493992579054663139336) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130743) (lf 747687700647411744) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1335431) (lf 3309863) (lf 7305793449980110340134) (lf 1335431)) (node (lf 15369281669) (lf 963882479503720524) (lf 15369281669) (lf 15369281669)) (node (lf 48933166964805) (lf 8486529194683838267446) (lf 48933166964805) (lf 48933166964805)) (node (lf 15101321423) (lf 7231799293808627335180) (lf 15101321423) (lf 15101321423))) (node (node (lf 42334217805837) (lf 3473749) (lf 7969885260326791331908) (lf 42334217805837)) (node (lf 1062946280693907596) (lf 1026906483658653724) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121509793800333) (lf 8412679180088710447180) (lf 121509793800333) (lf 121509793800333)) (node (lf 15504007367) (lf 909808493555613716) (lf 15504007367) (lf 15504007367))) (node (node (lf 14161191059) (lf 3441023) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 918828887084204072) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430134419) (lf 5682263782215928414216) (lf 14430134419) (lf 14430134419)) (node (lf 7449927727) (lf 7674638250666331865110) (lf 7449927727) (lf 7449927727))) (node (node (lf 85837127663781805736280084) (lf 954857688062918700) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1507504) (lf 9150422824656682041388) (lf 1507504) (lf 1507504)) (node (lf 5973401673) (lf 6494019600652427411464) (lf 5973401673) (lf 5973401673)) (node (lf 761917) (lf 107764488110112) (lf 761917) (lf 761917)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 936849888971980842) (lf 4630618117)) (node (lf 1035927981531652230) (lf 1008922874092453972) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125705) (lf 8633995063081749282874) (lf 119310502125705) (lf 119310502125705)) (node (lf 12986944727638820388896) (lf 6272631652368769122316) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 647179) (lf 3539297) (lf 8191327257303536304202) (lf 647179)) (node (lf 12819243183) (lf 7527091322972686172188) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 8634040113371674230868) (lf 7449731143) (lf 7449731143)) (node (lf 16711999689) (lf 882806691967041556) (lf 16711999689) (lf 16711999689))) (node (node (lf 3691175955) (lf 819740903148535836) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651925158) (lf 918836583665713192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307415701) (lf 6272568599774962565128) (lf 119311307415701) (lf 119311307415701)) (node (lf 130857723101360) (lf 7453376400973216923670) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 4228128799) (lf 837769595309211702) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 7896161321232462676012) (lf 15235375299) (lf 15235375299)) (node (lf 136904298930391) (lf 936849886690279432) (lf 136904298930391) (lf 136904298930391)) (node (lf 3547567) (lf 936859778536783904) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3277119) (lf 7969876242132420296752) (lf 73735)) (node (lf 129205167038635) (lf 1117010364392734806) (lf 129205167038635) (lf 129205167038635)) (node (lf 12175328513094859710474) (lf 9150620990736868098106) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 15772459235) (lf 882806691430170636) (lf 15772459235) (lf 15772459235))) (node (node (lf 1695879) (lf 3539307) (lf 1695879) (lf 1695879)) (node (lf 1450159) (lf 8265042150715703230492) (lf 1450159) (lf 1450159)) (node (lf 53331750395921) (lf 9150611998930776129622) (lf 53331750395921) (lf 53331750395921)) (node (lf 131407546245323) (lf 7969930269934786052116) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 2214780937) (lf 1053928084040663068) (lf 2214780937) (lf 2214780937)) (node (lf 11584834533905444192282) (lf 1035940071326973992) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 103367511432038939215151174) (lf 7969687068957837836296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135255098540210) (lf 6272631660065350516762) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 6509830175) (lf 1116992771199516679) (lf 6509830175) (lf 6509830175)) (node (lf 125907840344261) (lf 8634103141776224976940) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967005339) (lf 8191246156226359771144) (lf 14967005339) (lf 14967005339)) (node (lf 3293455) (lf 7453277329477995986980) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548875) (lf 3522845) (lf 7305703377987562766374) (lf 548875)) (node (lf 8338730055520019054755) (lf 954873081225707592) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 9150503894947532996662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15101304989) (lf 7231790286609372577804) (lf 15101304989) (lf 15101304989))) (node (node (lf 109960827576452) (lf 3457357) (lf 936859785516154954) (lf 109960827576452)) (node (lf 90673421238057828838834188) (lf 1117019160485757030) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082885) (lf 8634103157169387765832) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676933) (lf 693635708623208468) (lf 15906676933) (lf 15906676933))) (node (node (lf 14026940553) (lf 3187075) (lf 14026940553) (lf 14026940553)) (node (lf 12416491669) (lf 8412724189696705167388) (lf 12416491669) (lf 12416491669)) (node (lf 15101206673) (lf 5534653800828964536328) (lf 15101206673) (lf 15101206673)) (node (lf 15906726117) (lf 7674584207470803320854) (lf 15906726117) (lf 15906726117))) (node (node (lf 12550660251) (lf 126453166161960) (lf 12550660251) (lf 12550660251)) (node (lf 12819325103) (lf 7379517379178834346028) (lf 12819325103) (lf 12819325103)) (node (lf 9076770979996205891734) (lf 7453223270889304653832) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1117028512710705334) (lf 909817289648668704) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 1597579) (lf 3195179) (lf 7453376409769309945894) (lf 1597579)) (node (lf 56627600613411) (lf 1026932871938015243) (lf 56627600613411) (lf 56627600613411)) (node (lf 48933166964745) (lf 9150639002936354357302) (lf 48933166964745) (lf 48933166964745)) (node (lf 14967038159) (lf 6051225687487578062860) (lf 14967038159) (lf 14967038159))) (node (node (lf 81000834017453136398098442) (lf 3408215) (lf 8191327254005001420868) (lf 81000834017453136398098442)) (node (lf 3288719403) (lf 6715389547731715719196) (lf 3288719403) (lf 3288719403)) (node (lf 8707800064226900869260) (lf 8486511192379956658252) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911015) (lf 7453223277486374420500) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013756563) (lf 85770966892555) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 1035922479140667432) (lf 101717107957911) (lf 101717107957911)) (node (lf 46734814781461) (lf 6493920521460625080328) (lf 46734814781461) (lf 46734814781461)) (node (lf 16040943791) (lf 909828289865531414) (lf 16040943791) (lf 16040943791))) (node (node (lf 86322065875085) (lf 963864887586111532) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570601027) (lf 8265042159511796252716) (lf 5570601027) (lf 5570601027)) (node (lf 6510288981) (lf 7674611221371986198536) (lf 6510288981) (lf 6510288981)) (node (lf 7449862207) (lf 118759604551712) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 9463472261) (lf 3408183) (lf 7453376411968333201450) (lf 9463472261)) (node (lf 26940786663433) (lf 1035944469373550603) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455598217) (lf 8412670162993851039802) (lf 114912455598217) (lf 114912455598217)) (node (lf 123709890961617) (lf 7969732107153134878732) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 647215) (lf 3457381) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 9150404801462079504412) (lf 16040452267) (lf 16040452267)) (node (lf 14966989007) (lf 8634085149367948017748) (lf 14966989007) (lf 14966989007)) (node (lf 2040009) (lf 7453340371076686266388) (lf 2040009) (lf 2040009))) (node (node (lf 5838921751) (lf 900805696441352220) (lf 5838921751) (lf 5838921751)) (node (lf 1515703) (lf 1116994970222805032) (lf 1515703) (lf 1515703)) (node (lf 972894631594852500) (lf 7231799291609604079624) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 974931) (lf 7969903249436533407766) (lf 974931) (lf 974931))) (node (node (lf 6375596059) (lf 918834388870463542) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021443) (lf 8634031084182186917932) (lf 55531042021443) (lf 55531042021443)) (node (lf 136903762026697) (lf 7305766411889671651336) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293449) (lf 6272640672762163413028) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122439) (lf 3195205) (lf 7674755358550294872112) (lf 1122439)) (node (lf 6862972516324592599178) (lf 1026943867054456843) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15772262603) (lf 8265060189303468556360) (lf 15772262603) (lf 15772262603)) (node (lf 15504007363) (lf 7453367388276404027404) (lf 15504007363) (lf 15504007363))) (node (node (lf 7600842271574581133446) (lf 3309935) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450129) (lf 9150485866255372320796) (lf 1450129) (lf 1450129)) (node (lf 12396644407632502292496) (lf 9150612004428334268512) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 131407411962027) (lf 7453178242589612261398) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5972959253) (lf 94567060045864) (lf 5972959253) (lf 5972959253)) (node (lf 104466155454634) (lf 1008922871206674472) (lf 104466155454634) (lf 104466155454634)) (node (lf 119311441748119) (lf 792708304429383688) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 828753601236353050) (lf 2023543) (lf 2023543))) (node (node (lf 1335331) (lf 954865384644313146) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 9150638997438796218412) (lf 117111747289221) (lf 117111747289221)) (node (lf 122060556288154) (lf 8191264170624869285896) (lf 122060556288154) (lf 122060556288154)) (node (lf 3227927) (lf 972878685588357156) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359011) (lf 882806693175001126) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 1008916276754251848) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023044291) (lf 8486457137089800208438) (lf 127008023044291) (lf 127008023044291)) (node (lf 1826911) (lf 7969660049559096819724) (lf 1826911) (lf 1826911))) (node (node (lf 352267) (lf 3211601) (lf 999917876880851032) (lf 352267)) (node (lf 130303739125925) (lf 1117021359777448042) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 9150639012831959007304) (lf 130305886871749) (lf 130305886871749)) (node (lf 1892455) (lf 7969687075554907602964) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 11946721428) (lf 8486529180390187106332) (lf 11946721428) (lf 11946721428)) (node (lf 5704933395) (lf 6493884492663606050824) (lf 5704933395) (lf 5704933395)) (node (lf 1941709) (lf 7010510428015306260502) (lf 1941709) (lf 1941709))) (node (node (lf 18143888236565) (lf 136348770959400) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911309487) (lf 9150404810258172526636) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332287348821) (lf 6272640657369000624136) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693419988264583256) (lf 101166210138144) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 7158066364012550996100) (lf 3326251) (lf 7969903258232626429990) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 1053954470104891399) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852041) (lf 8265042167208377647162) (lf 48933703852041) (lf 48933703852041)) (node (lf 53332690018385) (lf 7969687071156861091852) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112711552868493) (lf 3277151) (lf 8191264204709729747014) (lf 112711552868493)) (node (lf 3154468903) (lf 7822194192156302082076) (lf 3154468903) (lf 3154468903)) (node (lf 5436465227) (lf 8634103159368411021388) (lf 5436465227) (lf 5436465227)) (node (lf 131407143526599) (lf 7453232284685629177876) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10182981046450943836164) (lf 117656804573195) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 900819985864507432) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974708232082422267924) (lf 7453151213295266594824) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16040960177) (lf 7305766419586253045782) (lf 16040960177) (lf 16040960177))) (node (node (lf 86321998758028) (lf 1026915279751708683) (lf 86321998758028) (lf 86321998758028)) (node (lf 13356277955) (lf 9150485875051465343020) (lf 13356277955) (lf 13356277955)) (node (lf 66526963769417) (lf 7305703361494888349704) (lf 66526963769417) (lf 66526963769417)) (node (lf 3187075) (lf 891820483057057824) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 8191264189316566958122) (lf 10000375941)) (node (lf 1400875) (lf 1117009263874179083) (lf 1400875) (lf 1400875)) (node (lf 14564335817) (lf 9150548933142830039098) (lf 14564335817) (lf 14564335817)) (node (lf 123709958062288) (lf 7969741114352389636108) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1302673) (lf 3408231) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 8264979100320919928860) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 9150611997831264501844) (lf 16040714443) (lf 16040714443)) (node (lf 59930564976683) (lf 7969876226739257507860) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 819742003734659206) (lf 1008892087498440732) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1531963) (lf 1008916274136809512) (lf 1531963) (lf 1531963)) (node (lf 52232775721031) (lf 7969669054559328321544) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 747682203089240090) (lf 679987) (lf 679987))) (node (node (lf 10671579287) (lf 1008906381149601846) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 8486466138791496826924) (lf 55531042086981) (lf 55531042086981)) (node (lf 1117015867454570708) (lf 7453367386077380771848) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244301) (lf 7969741127546529169444) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3211591) (lf 8781623053369664536624) (lf 1122313)) (node (lf 8633913991695749628042) (lf 1053965467436007520) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921925) (lf 9150503904843137646664) (lf 44535388921925) (lf 44535388921925)) (node (lf 8634112179769926238370) (lf 7674755338759085572108) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 3288473613) (lf 3391859) (lf 3288473613) (lf 3288473613)) (node (lf 1499315) (lf 8486421093999130017820) (lf 1499315) (lf 1499315)) (node (lf 14027448525) (lf 9150621013826612281444) (lf 14027448525) (lf 14027448525)) (node (lf 1071986469458690218) (lf 101165136347158) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1261056275651919880) (lf 109960223064104) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 855786745484361882) (lf 1008923970718318632) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 135804250415303) (lf 891787497707929608) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147447) (lf 7453277323980437848090) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422871587) (lf 1026922978682372154) (lf 3422871587) (lf 3422871587)) (node (lf 8412634141899923931268) (lf 7527172402059630149686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510321749) (lf 8781587002582412951560) (lf 6510321749) (lf 6510321749)) (node (lf 3522841) (lf 7674737337554715590692) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 90117) (lf 3293467) (lf 828755801064947750) (lf 90117)) (node (lf 12013838499) (lf 1053944576446644282) (lf 12013838499) (lf 12013838499)) (node (lf 56629748359235) (lf 8633977046484216512566) (lf 56629748359235) (lf 56629748359235)) (node (lf 6241755165) (lf 666609712812425228) (lf 6241755165) (lf 6241755165))) (node (node (lf 4899282953) (lf 3162443) (lf 972885284000301124) (lf 4899282953)) (node (lf 33538124898341) (lf 1035953267681312868) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132727140365) (lf 9150539933640156676168) (lf 51132727140365) (lf 51132727140365)) (node (lf 13134604253569890156580) (lf 828744804740546580) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 3288604689) (lf 3375481) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 8486457122796149047324) (lf 12282388643) (lf 12282388643)) (node (lf 14027432137) (lf 936823497136144392) (lf 14027432137) (lf 14027432137)) (node (lf 7315742821) (lf 972859988789952534) (lf 7315742821) (lf 7315742821))) (node (node (lf 10404098780955983101962) (lf 117656804573224) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 34638576148527) (lf 1117015860944044072) (lf 34638576148527) (lf 34638576148527)) (node (lf 135804653068487) (lf 1071931485487104008) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798647) (lf 7969903251635556663322) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597573) (lf 3211559) (lf 999900283486847014) (lf 1597573)) (node (lf 15369281699) (lf 1117002667811340360) (lf 15369281699) (lf 15369281699)) (node (lf 8486466157489704943750) (lf 8412724203990356328502) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6510338079) (lf 6272568601973985820684) (lf 6510338079) (lf 6510338079))) (node (node (lf 1663115) (lf 3375445) (lf 7969903271426765963326) (lf 1663115)) (node (lf 130303739076749) (lf 918820090991149084) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 8634031101774372962380) (lf 114912724033677) (lf 114912724033677)) (node (lf 13208400242012121219110) (lf 855765297221861396) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 819749693805658152) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916691) (lf 7674476113383164837896) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 7969759134248457289750) (lf 1957999) (lf 1957999))) (node (node (lf 33537319477261) (lf 918828887084204039) (lf 33537319477261) (lf 33537319477261)) (node (lf 12752191664) (lf 8412553061706957799468) (lf 12752191664) (lf 12752191664)) (node (lf 66526963769431) (lf 7453232278088559411208) (lf 66526963769431) (lf 66526963769431)) (node (lf 958557) (lf 891809487940616224) (lf 958557) (lf 958557)))) (node (node (node (lf 4630585349) (lf 3522861) (lf 7969786166841337839658) (lf 4630585349)) (node (lf 819750800901554310) (lf 1117004867103031372) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311039013063) (lf 8265060181606887161914) (lf 119311039013063) (lf 119311039013063)) (node (lf 12986944728738600517664) (lf 909804095509102604) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 7527046286980976582794) (lf 3440993) (lf 8191327255104513048646) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 9150359765465805717532) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 8265105231896812109908) (lf 6375989323) (lf 6375989323)) (node (lf 15504023753) (lf 7305703368091958116372) (lf 15504023753) (lf 15504023753))) (node (node (lf 14295408773) (lf 85771235426332) (lf 14295408773) (lf 14295408773)) (node (lf 135802505322647) (lf 1053942375476805672) (lf 135802505322647) (lf 135802505322647)) (node (lf 117112149942421) (lf 675614713043927048) (lf 117112149942421) (lf 117112149942421)) (node (lf 1941681) (lf 7674728322658879438870) (lf 1941681) (lf 1941681))) (node (node (lf 1302559) (lf 1116987274648551468) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 8486421102795223040044) (lf 14161600707) (lf 14161600707)) (node (lf 119311441764553) (lf 882806691161735176) (lf 119311441764553) (lf 119311441764553)) (node (lf 3350935) (lf 909835981346619424) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 7305793455477668479024) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 1035945568885194763) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 8634103149472806371386) (lf 1663051) (lf 1663051)) (node (lf 6778806339) (lf 7453277316283856453644) (lf 6778806339) (lf 6778806339))) (node (node (lf 1695883) (lf 3441003) (lf 1695883) (lf 1695883)) (node (lf 1369121227842879504) (lf 7527172387765978988572) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1712209) (lf 8634085150467459645526) (lf 1712209) (lf 1712209)) (node (lf 13355938164705535279146) (lf 7969903248337021779988) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 2214780949) (lf 1035913685262712860) (lf 2214780949) (lf 2214780949)) (node (lf 11584834534455804051482) (lf 963882476215304232) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 47834326425623) (lf 7305604282303086018568) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859795) (lf 909811792090497050) (lf 1859795) (lf 1859795))) (node (node (lf 14966841503) (lf 1035927976698888203) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 8634085127377715462188) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967087259) (lf 7453376393276635529224) (lf 14967087259) (lf 14967087259)) (node (lf 3211535) (lf 8781415881189735350308) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548871) (lf 3440925) (lf 7969759143044550311974) (lf 548871)) (node (lf 15235080355) (lf 1116994970222805003) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 8412634131997808754742) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1810589) (lf 6493920523659648335884) (lf 1810589) (lf 1810589))) (node (node (lf 900799099506311300) (lf 3375437) (lf 972886383511928902) (lf 900799099506311300)) (node (lf 33538393350157) (lf 1117018059967332363) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947084) (lf 8412724213885960978504) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15369789637) (lf 7674521155976508391444) (lf 15369789637) (lf 15369789637))) (node (node (lf 11879456909) (lf 3473785) (lf 11879456909) (lf 11879456909)) (node (lf 12416606373) (lf 8412679153700431380508) (lf 12416606373) (lf 12416606373)) (node (lf 15101206729) (lf 104461456883744) (lf 15101206729) (lf 15101206729)) (node (lf 7315693613) (lf 6493992586751244533782) (lf 7315693613) (lf 7315693613))) (node (node (lf 10671595675) (lf 125353654517800) (lf 10671595675) (lf 10671595675)) (node (lf 4228309023) (lf 1117019159478976552) (lf 4228309023) (lf 4228309023)) (node (lf 9076798002144061571270) (lf 828752500516749320) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 765702099425329184) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597575) (lf 3326247) (lf 7453367402570055188518) (lf 1597575)) (node (lf 1026915284114751620) (lf 1008918475777507404) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 9150611981338590085174) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101321375) (lf 7453160222693544607756) (lf 15101321375) (lf 15101321375))) (node (node (lf 80999653353768227677749252) (lf 3490133) (lf 8191246189211708604484) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 1035913683047612444) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 8634040108973627719756) (lf 130305886822541) (lf 130305886822541)) (node (lf 15504007335) (lf 936830091722489876) (lf 15504007335) (lf 15504007335))) (node (node (lf 10403111059) (lf 3473791) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 954857684640038952) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728707) (lf 666607513789169672) (lf 1728707) (lf 1728707)) (node (lf 13503516619794991923246) (lf 7969786155846221561878) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 85837127663781805736280076) (lf 954857684640038923) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1597507) (lf 7527172396562072010796) (lf 1597507) (lf 1597507)) (node (lf 8120901719) (lf 7010528434717234380808) (lf 8120901719) (lf 8120901719)) (node (lf 1711431637323710524) (lf 108863999754272) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 2483200005) (lf 3260721) (lf 7453340383171314171946) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1026937272333533268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512009) (lf 9150503897146556252218) (lf 13490512009) (lf 13490512009)) (node (lf 123710025212121) (lf 828752500785184780) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 385031) (lf 3375461) (lf 385031) (lf 385031)) (node (lf 16040468655) (lf 7822239228152575868956) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 9150548947436481200212) (lf 7449862223) (lf 7449862223)) (node (lf 2040037) (lf 891813891221798932) (lf 2040037) (lf 2040037))) (node (node (lf 5838659603) (lf 819740903416971292) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651925142) (lf 954865381221548072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 6493929528659879837704) (lf 121510330671253) (lf 121510330671253)) (node (lf 958563) (lf 7674737329858134196246) (lf 958563) (lf 958563))) (node (node (lf 6375612447) (lf 837769595577647158) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 8265096202707324796972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136903762043081) (lf 972878683709308936) (lf 136903762043081) (lf 136903762043081)) (node (lf 3383707) (lf 972888576092618784) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 3350935) (lf 7453376415266868084784) (lf 188423)) (node (lf 102816082649251) (lf 1117010363385823243) (lf 102816082649251) (lf 102816082649251)) (node (lf 12175328513094792527882) (lf 9150639005135377612858) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15369789635) (lf 909828289194442764) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433759) (lf 3162479) (lf 1433759) (lf 1433759)) (node (lf 11879686289) (lf 8412616103305648078876) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502292552) (lf 9150621006130030886998) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 130307900334251) (lf 6051225692985136201750) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 5972959255) (lf 1116978478555529244) (lf 5972959255) (lf 5972959255)) (node (lf 105015911276715) (lf 1053954470104891432) (lf 105015911276715) (lf 105015911276715)) (node (lf 103367511432038939215151126) (lf 738665108095631368) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 991349) (lf 7010501423015074758682) (lf 991349) (lf 991349))) (node (node (lf 6509830173) (lf 1116992772206690358) (lf 6509830173) (lf 6509830173)) (node (lf 125908377215173) (lf 9150611975841031946284) (lf 125908377215173) (lf 125908377215173)) (node (lf 14966939803) (lf 8781541966586139164680) (lf 14966939803) (lf 14966939803)) (node (lf 3326223) (lf 7969786163542802956324) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286739) (lf 3178785) (lf 7453277330577507614758) (lf 286739)) (node (lf 1351717) (lf 963880277192015879) (lf 1351717) (lf 1351717)) (node (lf 118210990497987) (lf 7896161326730020814902) (lf 118210990497987) (lf 118210990497987)) (node (lf 14832804045) (lf 7305577262904345001996) (lf 14832804045) (lf 14832804045))) (node (node (lf 1138699) (lf 3490125) (lf 972888582535184458) (lf 1138699)) (node (lf 90673421238059478307602444) (lf 1117019159478976523) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510062301387) (lf 9150611991234194735176) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676901) (lf 6272586620770541846548) (lf 15906676901) (lf 15906676901))) (node (node (lf 14027202705) (lf 3219847) (lf 14027202705) (lf 14027202705)) (node (lf 12349489316) (lf 8486511165991677591580) (lf 12349489316) (lf 12349489316)) (node (lf 8265082710607389065360) (lf 630578716770140168) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 15906726093) (lf 7969732112650693017622) (lf 15906726093) (lf 15906726093))) (node (node (lf 12550627475) (lf 128652189450280) (lf 12550627475) (lf 12550627475)) (node (lf 12819325087) (lf 7527091331768779194412) (lf 12819325087) (lf 12819325087)) (node (lf 9076798002144061472918) (lf 7674584199774221926408) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 972867685371379744) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335443) (lf 3244331) (lf 7674737338654227218470) (lf 1335443)) (node (lf 30239724216359) (lf 1026932874555457612) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852101) (lf 7527172404258653405242) (lf 48933703852101) (lf 48933703852101)) (node (lf 14967038111) (lf 6272586616372495335436) (lf 14967038111) (lf 14967038111))) (node (node (lf 86321394720901) (lf 3490135) (lf 8781623064364780814404) (lf 86321394720901)) (node (lf 3288719399) (lf 6862963500321660567580) (lf 3288719399) (lf 3288719399)) (node (lf 8707854109071898132620) (lf 8634085144969901506636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577781959) (lf 7674584206371291693076) (lf 16577781959) (lf 16577781959))) (node (node (lf 7748434236364146507923) (lf 9060024331) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 1053936877918584872) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972254741) (lf 828743704423596040) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040911023) (lf 936849887629803542) (lf 16040911023) (lf 16040911023))) (node (node (lf 121506572230805) (lf 1008900883591462956) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033746499) (lf 8412616112101741101100) (lf 5033746499) (lf 5033746499)) (node (lf 66526426865737) (lf 7969759126551875895304) (lf 66526426865737) (lf 66526426865737)) (node (lf 210014640652382) (lf 122058139484192) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 7674737340853250474026) (lf 10000343173)) (node (lf 26940786647049) (lf 1053958868151468043) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564270277) (lf 8486457139288823463994) (lf 14564270277) (lf 14564270277)) (node (lf 1013431976714764496) (lf 6272640659568023879692) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 81605370723245044590002182) (lf 3506533) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 7379535384781250838556) (lf 12819226791) (lf 12819226791)) (node (lf 16040730831) (lf 9150593983432754987092) (lf 16040730831) (lf 16040730831)) (node (lf 136354878750920) (lf 7305793440084505690132) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 84023517546408279781031942) (lf 918820094950866972) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622839) (lf 918844280247222312) (lf 16711622839) (lf 16711622839)) (node (lf 990909030104334484) (lf 7305586267904576503816) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 974899) (lf 8191264178321450680342) (lf 974899) (lf 974899))) (node (node (lf 4228112407) (lf 954863185621057590) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 9150539918246993887276) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904298930377) (lf 7453340364479616499720) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326217) (lf 828753601907441700) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1237127) (lf 3227973) (lf 7969903263730184568880) (lf 1237127)) (node (lf 8633859947400709554314) (lf 1035951068658057312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772246211) (lf 8412634141893413404744) (lf 15772246211) (lf 15772246211)) (node (lf 15504007331) (lf 7969876222341210996748) (lf 15504007331) (lf 15504007331))) (node (node (lf 1187857) (lf 3342703) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 7822338307344378200092) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502259728) (lf 8634112177562782056544) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 131407411765419) (lf 7969687076654419230742) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5972860937) (lf 100064618266664) (lf 5972860937) (lf 5972860937)) (node (lf 104466155454618) (lf 1026937269984591912) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610110881991) (lf 101164196823048) (lf 122610110881991) (lf 122610110881991)) (node (lf 991351) (lf 7453232287984164061210) (lf 991351) (lf 991351))) (node (node (lf 2617548835) (lf 954865384912748602) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 7379535399074901999670) (lf 125908377182341) (lf 125908377182341)) (node (lf 120960373571738) (lf 8781559980984648679432) (lf 120960373571738) (lf 120960373571738)) (node (lf 3277079) (lf 999900283352629284) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 891813892429758502) (lf 1106053)) (node (lf 55528088969221) (lf 1026930675263766600) (lf 55528088969221) (lf 55528088969221)) (node (lf 7896134315035445444742) (lf 9150539923744552026166) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 53332690001999) (lf 8191020978444014092300) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 614411) (lf 3244369) (lf 7453367415764194721854) (lf 614411)) (node (lf 130303739125901) (lf 774704900767809564) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 7896161338824648720460) (lf 112713566560397) (lf 112713566560397)) (node (lf 61029808365607) (lf 747678904554356756) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1812111379) (lf 3441021) (lf 1812111379) (lf 1812111379)) (node (lf 12349374612) (lf 8634103132980131954716) (lf 12349374612) (lf 12349374612)) (node (lf 5839151171) (lf 828739306377019400) (lf 5839151171) (lf 5839151171)) (node (lf 1941677) (lf 7453232285785140805654) (lf 1941677) (lf 1941677))) (node (node (lf 18143888236557) (lf 819749699241558060) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309471) (lf 7379535393577343860780) (lf 105015911309471) (lf 105015911309471)) (node (lf 48934106603593) (lf 828753600028393480) (lf 48934106603593) (lf 48934106603593)) (node (lf 206716307144792) (lf 855775192826560544) (lf 206716307144792) (lf 206716307144792)))) (node (node (node (lf 1089541) (lf 3375405) (lf 8191264187117543702566) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 1053954470104891403) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614661) (lf 8412616119798322495546) (lf 114912455614661) (lf 114912455614661)) (node (lf 53332690018337) (lf 747674506507845644) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 112711552966797) (lf 3318163) (lf 8781560015069509140550) (lf 112711552966797)) (node (lf 4228243499) (lf 7895981168451274506268) (lf 4228243499) (lf 4228243499)) (node (lf 5436465223) (lf 9150611993433217990732) (lf 5436465223) (lf 5436465223)) (node (lf 127008828350631) (lf 7674593213570546450452) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10537312403) (lf 123154362793995) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669463) (lf 918834384642424872) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726246480931749908) (lf 7674512142180183867400) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1958097) (lf 7453340372176197894166) (lf 1958097) (lf 1958097))) (node (node (lf 120956816408724) (lf 1035922481355735084) (lf 120956816408724) (lf 120956816408724)) (node (lf 13624713411) (lf 7822338316140471222316) (lf 13624713411) (lf 13624713411)) (node (lf 6510288969) (lf 7453277314084833198088) (lf 6510288969) (lf 6510288969)) (node (lf 3195139) (lf 909834881834975264) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 909828291610361904) (lf 11074117765)) (node (lf 58827831877675) (lf 1117009265149542484) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311039013001) (lf 8412724206189379584058) (lf 119311039013001) (lf 119311039013001)) (node (lf 123709823844560) (lf 828755799320117260) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1433745) (lf 3457383) (lf 1433745) (lf 1433745)) (node (lf 26941189365801) (lf 8412553052910864777244) (lf 26941189365801) (lf 26941189365801)) (node (lf 14966972615) (lf 8634112170965712289876) (lf 14966972615) (lf 14966972615)) (node (lf 61030076801099) (lf 7453376399873705295892) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 963857191810515078) (lf 1026906483658555399) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33539064422427) (lf 1026930672914726952) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232775720983) (lf 8191029983444245594120) (lf 52232775720983) (lf 52232775720983)) (node (lf 13651122103079349665842) (lf 765696601867157530) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12819095707) (lf 1008906381418037302) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021381) (lf 8634040091381441675308) (lf 55531042021381) (lf 55531042021381)) (node (lf 1117012018962530504) (lf 7674728314962298044424) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3260685) (lf 6494019616045590200356) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1140924421) (lf 3227975) (lf 909831590682116158) (lf 1140924421)) (node (lf 1417261) (lf 1117015860944044039) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 7896161336625625464904) (lf 44535388921869) (lf 44535388921869)) (node (lf 1876069) (lf 7969903243938975268876) (lf 1876069) (lf 1876069))) (node (node (lf 5435957261) (lf 3424627) (lf 5435957261) (lf 5435957261)) (node (lf 1532083) (lf 8633995046589074866204) (lf 1532083) (lf 1532083)) (node (lf 123709085573321) (lf 9150639028225121796196) (lf 123709085573321) (lf 123709085573321)) (node (lf 1071986469458493610) (lf 882787994900365334) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1261056276323024904) (lf 109955994943499) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 4094124077) (lf 1026938369496236072) (lf 4094124077) (lf 4094124077)) (node (lf 119311441649815) (lf 909801896485847048) (lf 119311441649815) (lf 119311441649815)) (node (lf 974951) (lf 909828290133966874) (lf 974951) (lf 974951))) (node (node (lf 6644097059) (lf 1026922976333217803) (lf 6644097059) (lf 6644097059)) (node (lf 8412670170696942895236) (lf 7822320307239519846454) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510321741) (lf 8191327221019652587528) (lf 6510321741) (lf 6510321741)) (node (lf 3162395) (lf 7969885242734605287460) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 155653) (lf 3326235) (lf 7010528451209908797478) (lf 155653)) (node (lf 15235063971) (lf 1053944576715079738) (lf 15235063971) (lf 15235063971)) (node (lf 56630151028807) (lf 9150485880549023481910) (lf 56630151028807) (lf 56630151028807)) (node (lf 1843421) (lf 6051198665889813790732) (lf 1843421) (lf 1843421))) (node (node (lf 79791760605864921497911300) (lf 3195211) (lf 1071964475802632260) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 1035953265466703883) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162573) (lf 8265105225299742343240) (lf 59928820162573) (lf 59928820162573)) (node (lf 107598678076771388835266596) (lf 7231799298206673846292) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5436088337) (lf 3408249) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 8634031075386093895708) (lf 12282388627) (lf 12282388627)) (node (lf 114912724066449) (lf 666609718516678668) (lf 114912724066449) (lf 114912724066449)) (node (lf 7315742797) (lf 999881586956828694) (lf 7315742797) (lf 7315742797))) (node (node (lf 10404224882845128286218) (lf 123154362794024) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 34638576148511) (lf 1035953265466703912) (lf 34638576148511) (lf 34638576148511)) (node (lf 122609976533143) (lf 6125057697579801018376) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 8191264180520473935898) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1138823) (lf 3227943) (lf 1071957877524906022) (lf 1138823)) (node (lf 11611185285) (lf 954875280248963148) (lf 11611185285) (lf 11611185285)) (node (lf 1646665) (lf 8486511180285328752694) (lf 1646665) (lf 1646665)) (node (lf 12913153249393488019486) (lf 6493929530858903093260) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1155085) (lf 3391829) (lf 8191264200311683235902) (lf 1155085)) (node (lf 792728653582860428) (lf 954848888546983964) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510062301325) (lf 9150539935839179931724) (lf 121510062301325) (lf 121510062301325)) (node (lf 13208400238163494748198) (lf 882786895388737556) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 11437260579116744491030) (lf 837764092583575592) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1761491) (lf 7969624018563054534664) (lf 1761491) (lf 1761491)) (node (lf 7449960551) (lf 7305703369191469744150) (lf 7449960551) (lf 7449960551))) (node (node (lf 33537050976269) (lf 918828891043889196) (lf 33537050976269) (lf 33537050976269)) (node (lf 1556664) (lf 8486340038001930223660) (lf 1556664) (lf 1556664)) (node (lf 6510288983) (lf 7674593206973476683784) (lf 6510288983) (lf 6510288983)) (node (lf 893021) (lf 909823886718533664) (lf 893021) (lf 893021)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 882806693443436586) (lf 1409392645)) (node (lf 1035923583015338118) (lf 963886877550231636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399367) (lf 8412634134196832010298) (lf 14027399367) (lf 14027399367)) (node (lf 12986944728738600452128) (lf 972854491231813644) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 7527046286980775231620) (lf 3490145) (lf 7969930299621600002122) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 6863008536317934354460) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 8412679184486756958292) (lf 7449731147) (lf 7449731147)) (node (lf 2040039) (lf 7453277320681902964756) (lf 2040039) (lf 2040039))) (node (node (lf 954848892909928580) (lf 774704906874748956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968320663) (lf 1116992771199516712) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510599237829) (lf 6051207670890045292552) (lf 121510599237829) (lf 121510599237829)) (node (lf 15906513073) (lf 7969876227838769135638) (lf 15906513073) (lf 15906513073))) (node (node (lf 2214846491) (lf 1116987273641295883) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 8633995055385167888428) (lf 15235342531) (lf 15235342531)) (node (lf 136903762043093) (lf 891813890416492552) (lf 136903762043093) (lf 136903762043093)) (node (lf 3449251) (lf 936857579513495584) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7231862348606289805445) (lf 3211583) (lf 7453367408067613327408) (lf 7231862348606289805445)) (node (lf 129204361732267) (lf 1053959969609433174) (lf 129204361732267) (lf 129204361732267)) (node (lf 12175202411205714526218) (lf 9150611983537613340730) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7181492323) (lf 7674638245168773726220) (lf 7181492323) (lf 7181492323))) (node (node (lf 1302663) (lf 3457387) (lf 1302663) (lf 1302663)) (node (lf 1369121227842846736) (lf 7822320292945868685340) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 53331750412361) (lf 9150593984532266614870) (lf 53331750412361) (lf 53331750412361)) (node (lf 13355929156955920744490) (lf 8191264177221939052564) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1543675913) (lf 1035913683047514123) (lf 1543675913) (lf 1543675913)) (node (lf 11584834534455803985946) (lf 1008918473160097832) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 52232641372183) (lf 7453178234893030866952) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 972862187813208090) (lf 1859763) (lf 1859763))) (node (node (lf 2214846493) (lf 1053942377423388726) (lf 2214846493) (lf 2214846493)) (node (lf 125908377182403) (lf 9150593961442522431532) (lf 125908377182403) (lf 125908377182403)) (node (lf 14832722075) (lf 7674737322161552801800) (lf 14832722075) (lf 14832722075)) (node (lf 3244303) (lf 828759099465662500) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155659) (lf 3473693) (lf 8781415882289246978086) (lf 155659)) (node (lf 12013887651) (lf 1116994971498381370) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821732469624815622) (lf 8486421108292781178934) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101305045) (lf 828743704692031500) (lf 15101305045) (lf 15101305045))) (node (node (lf 109960357789828) (lf 3391821) (lf 999907981276201030) (lf 109960357789828)) (node (lf 59926672416781) (lf 1117018061242564708) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939107644646129676) (lf 8634085142770878251080) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15369789605) (lf 7969669061156398088212) (lf 15369789605) (lf 15369789605))) (node (node (lf 14026940557) (lf 3506553) (lf 14026940557) (lf 14026940557)) (node (lf 12416606357) (lf 8486466129995403804700) (lf 12416606357) (lf 12416606357)) (node (lf 123709085524113) (lf 101166210785318) (lf 123709085524113) (lf 123709085524113)) (node (lf 7315497005) (lf 7231862349700968775702) (lf 7315497005) (lf 7315497005))) (node (node (lf 10537361555) (lf 126452897726504) (lf 10537361555) (lf 10537361555)) (node (lf 11732412989545260630046) (lf 1117021358502264872) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8191327264458147414166) (lf 7231862342004387381256) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 792723697592205344) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1204363) (lf 3408169) (lf 7674728331454972461094) (lf 1204363)) (node (lf 1368103) (lf 1008918476045942860) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 8634112154473037873206) (lf 48933703852103) (lf 48933703852103)) (node (lf 123710025162959) (lf 7674521151578461880332) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 81000833945388945089052676) (lf 3539285) (lf 7969903274725300846660) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 1053928081825529884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898132676) (lf 9150548943038434689100) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577847527) (lf 972858889278324756) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013723795) (lf 3506559) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 963864884028997672) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728659) (lf 6051198663690790535176) (lf 1728659) (lf 1728659)) (node (lf 16040943847) (lf 882806692101259286) (lf 16040943847) (lf 16040943847))) (node (node (lf 85837127663780156267462668) (lf 954857688331354156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4765294659) (lf 7822320301741961707564) (lf 4765294659) (lf 4765294659)) (node (lf 53332287332425) (lf 7231889363602151653384) (lf 53332287332425) (lf 53332287332425)) (node (lf 1941725) (lf 111063023042592) (lf 1941725) (lf 1941725)))) (node (node (node (lf 4630683653) (lf 3309873) (lf 7453367404769078444074) (lf 4630683653)) (node (lf 26940786663461) (lf 1026937269984591883) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311039013061) (lf 7896161328929044070458) (lf 119311039013061) (lf 119311039013061)) (node (lf 123710025212113) (lf 7231862344203410636812) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 385055) (lf 3391845) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 8264961085922410414108) (lf 11745452199) (lf 11745452199)) (node (lf 14027448523) (lf 8412724220483030745172) (lf 14027448523) (lf 14027448523)) (node (lf 1876169) (lf 909828289731313684) (lf 1876169) (lf 1876169))) (node (node (lf 3691241495) (lf 837755301658050588) (lf 3691241495) (lf 3691241495)) (node (lf 9076626847213796245654) (lf 1008908577555300392) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990910679573217476) (lf 828744803935240200) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 958515) (lf 7969885235038023893014) (lf 958515) (lf 958515))) (node (node (lf 2080595991) (lf 900819990092513334) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 8412670155297269645356) (lf 1613893) (lf 1613893)) (node (lf 123709622493385) (lf 999900281473581064) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178761) (lf 999910174259494944) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3547567) (lf 7674737344151785357360) (lf 319495)) (node (lf 129205167055019) (lf 1117010364661170262) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893214411) (lf 7822338331533634011208) (lf 13893214411) (lf 13893214411)) (node (lf 15369789603) (lf 999900281742016524) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695903) (lf 3244399) (lf 1695903) (lf 1695903)) (node (lf 1450157) (lf 8486403079600620503068) (lf 1450157) (lf 1450157)) (node (lf 101553310987325458780586000) (lf 9150639020528540401750) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 130307900137643) (lf 6125012669280108625942) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 5972877321) (lf 1116978477548142603) (lf 5972877321) (lf 5972877321)) (node (lf 105015911276699) (lf 1117004865827602472) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610110882003) (lf 747672307484590088) (lf 122610110882003) (lf 122610110882003)) (node (lf 958565) (lf 7453223280784909303834) (lf 958565) (lf 958565))) (node (node (lf 6509830161) (lf 1116992772475125814) (lf 6509830161) (lf 6509830161)) (node (lf 117111478853765) (lf 8634112148975479734316) (lf 117111478853765) (lf 117111478853765)) (node (lf 122060556353738) (lf 7674755336560062316552) (lf 122060556353738) (lf 122060556353738)) (node (lf 3277077) (lf 909828290805055524) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548883) (lf 3277089) (lf 7969786164642314584102) (lf 548883)) (node (lf 55528088969251) (lf 963880280480464968) (lf 55528088969251) (lf 55528088969251)) (node (lf 118211393167559) (lf 8265096208204882935862) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832803997) (lf 7453151215494289850380) (lf 14832803997) (lf 14832803997))) (node (node (lf 106507) (lf 3539277) (lf 999910180299456586) (lf 106507)) (node (lf 97318390292645) (lf 1117019160754192486) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 8634112164368642523208) (lf 114912724082829) (lf 114912724082829)) (node (lf 15369543845) (lf 7010456383720266088468) (lf 15369543845) (lf 15369543845))) (node (node (lf 936845489248239752) (lf 3375485) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12349489300) (lf 8634085118581622439964) (lf 12349489300) (lf 12349489300)) (node (lf 1728595) (lf 6051162634893771505672) (lf 1728595) (lf 1728595)) (node (lf 15906726061) (lf 6272640665065582018582) (lf 15906726061) (lf 15906726061))) (node (node (lf 6862900449933387776138) (lf 136348502523944) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819292335) (lf 7822239236948668891180) (lf 12819292335) (lf 12819292335)) (node (lf 9076798001593970114710) (lf 7969732104954111623176) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693419988264583256) (lf 765703198936973344) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 1597587) (lf 3260715) (lf 7969885243834116915238) (lf 1597587)) (node (lf 56628003282983) (lf 1035940073541779532) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120437257) (lf 7822320309438543102010) (lf 44535120437257) (lf 44535120437257)) (node (lf 1008928926440472734) (lf 7010456379322219577356) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 112709673787525) (lf 3539287) (lf 7674755370644922777670) (lf 112709673787525)) (node (lf 4228259887) (lf 7379472334386467536924) (lf 4228259887) (lf 4228259887)) (node (lf 8707854109071898083468) (lf 9150593979034708475980) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577781927) (lf 828753600833699860) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 100064618266635) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 1116987273641295912) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632900) (lf 7231790284410349322248) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1076488969238724782) (lf 972878684648833046) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 121506572230797) (lf 1008900883859898412) (lf 121506572230797) (lf 121506572230797)) (node (lf 5570617411) (lf 8486403088396713525292) (lf 5570617411) (lf 5570617411)) (node (lf 5973385289) (lf 828759097586614280) (lf 5973385289) (lf 5973385289)) (node (lf 210014640652350) (lf 891817184522125344) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 11074084997) (lf 3506487) (lf 7674755355251759988778) (lf 11074084997)) (node (lf 1333091880732508196) (lf 1053958870366240852) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 119310502109321) (lf 9150539925943575281722) (lf 119310502109321) (lf 119310502109321)) (node (lf 123709958095064) (lf 828753600296828940) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1187979) (lf 3539301) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 7527109337371195686940) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 8486529211176512684116) (lf 13893198023) (lf 13893198023)) (node (lf 1925227) (lf 7453367392674450538516) (lf 1925227) (lf 1925227))) (node (node (lf 118209782145171) (lf 918820095219302428) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622839) (lf 954873077803057192) (lf 16711622839) (lf 16711622839)) (node (lf 990910679573102740) (lf 7453160220494521352200) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 811091) (lf 8781559988681230073878) (lf 811091) (lf 811091))) (node (node (lf 6375596055) (lf 954863185889493046) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 8265105209906579554348) (lf 55530505183301) (lf 55530505183301)) (node (lf 9150593986187843240136) (lf 7969849198544423469064) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3178765) (lf 7305658340891777351716) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1368199) (lf 3342661) (lf 7969930285327948841008) (lf 1368199)) (node (lf 8633913991695816810634) (lf 1035951066443415563) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634004080183119200394) (lf 8486421118188385828936) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772442819) (lf 7453376395475658784780) (lf 15772442819) (lf 15772442819))) (node (node (lf 1140957193) (lf 3482023) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 8265060165114212745244) (lf 3959873587) (lf 3959873587)) (node (lf 12396644407632368042000) (lf 9150621011627589025888) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 129207851638955) (lf 747680004065984534) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5972959241) (lf 100064886702120) (lf 5972959241) (lf 5972959241)) (node (lf 104466155389082) (lf 1035944469373550632) (lf 104466155389082) (lf 104466155389082)) (node (lf 135804653084887) (lf 855758700152094728) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147495) (lf 828755800259641370) (lf 8121147495) (lf 8121147495))) (node (node (lf 2885984291) (lf 963872584167505978) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167502018) (lf 8412553067204515938358) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 122059885199514) (lf 7969930263337716285448) (lf 122059885199514) (lf 122059885199514)) (node (lf 3424537) (lf 7453340379872779288612) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 909828290939273254) (lf 1138821)) (node (lf 10773096719422698307588) (lf 1035937874518523976) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8486430125394151096454) (lf 8412679167994082541622) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6510338135) (lf 8781316788803793485836) (lf 6510338135) (lf 6510338135))) (node (node (lf 1155211) (lf 3260753) (lf 7969876249829001691198) (lf 1155211)) (node (lf 97318390243469) (lf 819740897712603164) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 8265096220299510841420) (lf 121509793849485) (lf 121509793849485)) (node (lf 56631493189671) (lf 765693303332274196) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1812127763) (lf 3473789) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 9150611967044938924060) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 7231754255613330292744) (lf 14430150867) (lf 14430150867)) (node (lf 15906676941) (lf 7969741119849947774998) (lf 15906676941) (lf 15906676941))) (node (node (lf 15944730714125) (lf 819749699509993516) (lf 15944730714125) (lf 15944730714125)) (node (lf 860289795624386718) (lf 7527109346167288709164) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 66526426882133) (lf 7010510420318724866056) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130777) (lf 909818389160312864) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 872488965) (lf 3391789) (lf 7969930279830390702118) (lf 872488965)) (node (lf 88859811120685952419553286) (lf 1053954472319729740) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119310502125765) (lf 8633977048683239768122) (lf 119310502125765) (lf 119310502125765)) (node (lf 53332689952801) (lf 765688905285763084) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 6346382602072256233604) (lf 3342687) (lf 7969930297422576746566) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 8412490002516081475612) (lf 7449468971) (lf 7449468971)) (node (lf 6376005711) (lf 8634112166567665778764) (lf 6376005711) (lf 6376005711)) (node (lf 135805726941383) (lf 7969741118750436147220) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14295408787) (lf 126452897726475) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841239) (lf 954863182198259752) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400518164) (lf 7969660047360073564168) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1958065) (lf 8781505945485701529622) (lf 1958065) (lf 1958065))) (node (node (lf 120956816408716) (lf 1035922479140667403) (lf 120956816408716) (lf 120956816408716)) (node (lf 14161584323) (lf 7896125292435443646508) (lf 14161584323) (lf 14161584323)) (node (lf 8120967257) (lf 7674638242969750470664) (lf 8120967257) (lf 8120967257)) (node (lf 3227907) (lf 936856480001851424) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221601413) (lf 3440955) (lf 972878686393663536) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 1008923973335646294) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027399305) (lf 8634085135074296856634) (lf 14027399305) (lf 14027399305)) (node (lf 1859683) (lf 7453250294686092181516) (lf 1859683) (lf 1859683))) (node (node (lf 1695889) (lf 3539303) (lf 1695889) (lf 1695889)) (node (lf 26941055115281) (lf 8486340029205837201436) (lf 26941055115281) (lf 26941055115281)) (node (lf 16040714439) (lf 9150621005030519259220) (lf 16040714439) (lf 16040714439)) (node (lf 61030076604459) (lf 7674737328758622568468) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 963870385950048390) (lf 1026906486007955484) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638576050203) (lf 1053952271081603112) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106488855) (lf 6051225685288554807304) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 792718200034033690) (lf 2023651) (lf 2023651))) (node (node (lf 14966579355) (lf 1026920779659116598) (lf 14966579355) (lf 14966579355)) (node (lf 97926090784102505085681668) (lf 9150548925446248644652) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1117015867454570696) (lf 7969876220142187741192) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3293453) (lf 7010528450110397169700) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2751537157) (lf 3260743) (lf 891820490707484740) (lf 2751537157)) (node (lf 26941055131685) (lf 1117015861950873696) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 8265096218100487585864) (lf 42336231399437) (lf 42336231399437)) (node (lf 59930162274341) (lf 8191264172823892541452) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 2214731785) (lf 3506547) (lf 2214731785) (lf 2214731785)) (node (lf 1466531) (lf 9150503880653881835548) (lf 1466531) (lf 1466531)) (node (lf 14027448521) (lf 9150639029324633423974) (lf 14027448521) (lf 14027448521)) (node (lf 1062978719843958954) (lf 891795194289324054) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1261056276323008520) (lf 112159246352424) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 4094124061) (lf 1117010363385823272) (lf 4094124061) (lf 4094124061)) (node (lf 135804250415255) (lf 936823494652723208) (lf 135804250415255) (lf 135804250415255)) (node (lf 974935) (lf 7453340374375221149722) (lf 974935) (lf 974935))) (node (node (lf 87650737709102135901454371) (lf 1026922978950807610) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8412670172895966150788) (lf 7896107283534492270646) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510321693) (lf 8781623031379431981064) (lf 6510321693) (lf 6510321693)) (node (lf 3195163) (lf 7969903257133114802212) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 286725) (lf 3375389) (lf 7453250308979743342630) (lf 286725)) (node (lf 11476983971) (lf 1116994970222804999) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 7822338321638029361206) (lf 56630687899719) (lf 56630687899719)) (node (lf 1810645) (lf 6124985642184786214924) (lf 1810645) (lf 1810645))) (node (node (lf 79174032212100) (lf 3244363) (lf 909835988728627270) (lf 79174032212100)) (node (lf 33538124898317) (lf 1053967664244621323) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928551661581) (lf 8412679177889687191624) (lf 59928551661581) (lf 59928551661581)) (node (lf 13134604257418382180388) (lf 7305586274501646270484) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 5436219409) (lf 3424633) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 9150539909450900865052) (lf 12550824099) (lf 12550824099)) (node (lf 15101206733) (lf 101164465954828) (lf 15101206733) (lf 15101206733)) (node (lf 7315742765) (lf 6125057705276382412822) (lf 7315742765) (lf 7315742765))) (node (node (lf 10404224882845061103626) (lf 123154631229480) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4228341815) (lf 1053967664244621352) (lf 4228341815) (lf 4228341815)) (node (lf 135804653068439) (lf 6272631650169745866760) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130775) (lf 8781559990880253329434) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1204359) (lf 3260711) (lf 7453340380972290916390) (lf 1204359)) (node (lf 15369347237) (lf 954875280517398604) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453701) (lf 9150593966940080570422) (lf 44535120453701) (lf 44535120453701)) (node (lf 15101321431) (lf 828744804203675660) (lf 15101321431) (lf 15101321431))) (node (node (lf 42333143965709) (lf 3424597) (lf 7674737355146901635140) (lf 42333143965709)) (node (lf 1062946280693907620) (lf 1008892084880736284) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306155323533) (lf 8265105227498765598796) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911075) (lf 891794094777696276) (lf 16040911075) (lf 16040911075))) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 900814488306286632) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430134467) (lf 5534689829625983565832) (lf 14430134467) (lf 14430134467)) (node (lf 7449927759) (lf 7453277321781414592534) (lf 7449927759) (lf 7449927759))) (node (node (lf 85837127537679366701088780) (lf 918828887084204043) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1556656) (lf 8633913990591875072044) (lf 1556656) (lf 1556656)) (node (lf 66526426882121) (lf 7969741112153366380552) (lf 66526426882121) (lf 66526426882121)) (node (lf 892989) (lf 999895880608120864) (lf 892989) (lf 892989)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 909828291207708714) (lf 2483134469)) (node (lf 1035927981061849222) (lf 1008922873824018516) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564270279) (lf 8486421110491804434490) (lf 14564270279) (lf 14564270279)) (node (lf 12986944728738332016672) (lf 6125057699778824273932) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 385035) (lf 3514795) (lf 8191291228506517274698) (lf 385035)) (node (lf 11879702695) (lf 7379517370382741323804) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 8486466160781729382484) (lf 6375989319) (lf 6375989319)) (node (lf 1892553) (lf 7674638249566820237332) (lf 1892553) (lf 1892553))) (node (node (lf 1237015) (lf 774704907143184412) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 900822184887795752) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510599237781) (lf 6124994647185017716744) (lf 121510599237781) (lf 121510599237781)) (node (lf 1712305) (lf 8191237156723686408214) (lf 1712305) (lf 1712305))) (node (node (lf 2214846487) (lf 1116987274916986924) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 9150503889449974857772) (lf 14161633475) (lf 14161633475)) (node (lf 123709622509769) (lf 909828288926007304) (lf 123709622509769) (lf 123709622509769)) (node (lf 3514795) (lf 972886377069330464) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3244351) (lf 7674728336952530599984) (lf 1105927)) (node (lf 102815948431523) (lf 1117010363385823239) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291179273090748661770) (lf 8634112156672061128762) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15504023779) (lf 7969786150348663422988) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433735) (lf 3506539) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 7896107269240841109532) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395977) (lf 8634103164865969160278) (lf 53331750395977) (lf 53331750395977)) (node (lf 13355938164155175485482) (lf 8781559987581718446100) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5972877333) (lf 1053928083772227612) (lf 5972877333) (lf 5972877333)) (node (lf 11584825526706189451290) (lf 1026932871938015272) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 65426780905495) (lf 7674539163777948139528) (lf 65426780905495) (lf 65426780905495)) (node (lf 1728691) (lf 6125057707475405668378) (lf 1728691) (lf 1728691))) (node (node (lf 53328528793629) (lf 1053942377691824182) (lf 53328528793629) (lf 53328528793629)) (node (lf 117111747322053) (lf 8486529189186280128556) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967005387) (lf 7969885227341442498568) (lf 14967005387) (lf 14967005387)) (node (lf 3260687) (lf 7305703376888051138596) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286731) (lf 3490077) (lf 828759099599880230) (lf 286731)) (node (lf 15235113123) (lf 918844284206678088) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768226848774) (lf 8633995060882726027318) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15101305037) (lf 7010429357724455305228) (lf 15101305037) (lf 15101305037))) (node (node (lf 109960827576454) (lf 3440973) (lf 1071965575314260038) (lf 109960827576454)) (node (lf 90673421238059478307651620) (lf 1053968763756265483) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114897932) (lf 9150593976835685220424) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 125909316706469) (lf 8191029990041315360788) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11879456905) (lf 3539321) (lf 11879456905) (lf 11879456905)) (node (lf 12013838485) (lf 9150548916650155622428) (lf 12013838485) (lf 12013838485)) (node (lf 14027399313) (lf 5460866824533992112136) (lf 14027399313) (lf 14027399313)) (node (lf 1941739) (lf 7453223278585886048278) (lf 1941739) (lf 1941739))) (node (node (lf 12550643867) (lf 126450682626059) (lf 12550643867) (lf 12550643867)) (node (lf 12819325111) (lf 6863008545114027376684) (lf 12819325111) (lf 12819325111)) (node (lf 9076798002144061571222) (lf 7305649318299359805448) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 101166075904032) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335435) (lf 3457321) (lf 7969876236634862157862) (lf 1335435)) (node (lf 30239321546787) (lf 1026932874287022156) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535120453641) (lf 9150620988537844842550) (lf 44535120453641) (lf 44535120453641)) (node (lf 123710025162911) (lf 7969669056758351577100) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 7969930296323065118788) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 1116978477548240924) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 8412724216084984234060) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911047) (lf 999880487445200916) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 1026915279751708712) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 6124985639985762959368) (lf 1744981) (lf 1744981)) (node (lf 16040943823) (lf 891813891356016662) (lf 16040943823) (lf 16040943823))) (node (node (lf 85837127663781805736230924) (lf 963864887317676076) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5033730115) (lf 7896107278036934131756) (lf 5033730115) (lf 5033730115)) (node (lf 66526963769429) (lf 7453250292487068925960) (lf 66526963769429) (lf 66526963769429)) (node (lf 1933532) (lf 114361557975072) (lf 1933532) (lf 1933532)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 7969876238833885413418) (lf 4630814725)) (node (lf 22542605918217) (lf 1035944471588290644) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399365) (lf 8265096210403906191418) (lf 14027399365) (lf 14027399365)) (node (lf 123710025179345) (lf 7453223273088327909388) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 647199) (lf 3424613) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 8412535038512355262492) (lf 12819226795) (lf 12819226795)) (node (lf 14027448519) (lf 8486511196778003169364) (lf 14027448519) (lf 14027448519)) (node (lf 16711983305) (lf 936849887495585812) (lf 16711983305) (lf 16711983305))) (node (node (lf 5838725143) (lf 837755301926486044) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361651826838) (lf 1026922976333217832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990910679573217428) (lf 7010438362724686807048) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 974947) (lf 7674755344256643710998) (lf 974947) (lf 974947))) (node (node (lf 4228112411) (lf 918834388602028086) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150531) (lf 8486457131592242069548) (lf 55530505150531) (lf 55530505150531)) (node (lf 136904298930389) (lf 1071957875511640072) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227913) (lf 1071967769371164704) (lf 3227913) (lf 3227913)))) (node (node (node (lf 581639) (lf 3178821) (lf 7969885249331675054128) (lf 581639)) (node (lf 129205167022243) (lf 1026943869403299936) (lf 129205167022243) (lf 129205167022243)) (node (lf 13758980291) (lf 7896125307828606435400) (lf 13758980291) (lf 13758980291)) (node (lf 15772475619) (lf 7453340366678639755276) (lf 15772475619) (lf 15772475619))) (node (node (lf 1695919) (lf 3285391) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 8633977032190565351452) (lf 11879686289) (lf 11879686289)) (node (lf 12396576851988690042896) (lf 8486529217773582450784) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 131407411962059) (lf 7010456384819777716246) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 2214764553) (lf 1116978478823964700) (lf 2214764553) (lf 2214764553)) (node (lf 105015911211163) (lf 963886874261880872) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441748167) (lf 765686706262507528) (lf 119311441748167) (lf 119311441748167)) (node (lf 958549) (lf 6272640667264605274138) (lf 958549) (lf 958549))) (node (node (lf 10625756950164884652048) (lf 918836587625283642) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377247941) (lf 9150620983040286703660) (lf 125908377247941) (lf 125908377247941)) (node (lf 122060556353690) (lf 7969903241739952013320) (lf 122060556353690) (lf 122060556353690)) (node (lf 3162391) (lf 936849888569327652) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548899) (lf 3326241) (lf 855785095410728998) (lf 548899)) (node (lf 24741763391493) (lf 1008916274136809479) (lf 24741763391493) (lf 24741763391493)) (node (lf 127008023060679) (lf 8412670160794827784246) (lf 127008023060679) (lf 127008023060679)) (node (lf 14832738461) (lf 7674512144379207122956) (lf 14832738461) (lf 14832738461))) (node (node (lf 221195) (lf 3178833) (lf 972891881070067792) (lf 221195)) (node (lf 95119232770189) (lf 1117021358502264843) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849541) (lf 9150620998433449492552) (lf 121509793849541) (lf 121509793849541)) (node (lf 1062975421309026468) (lf 7453178241490100633620) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 101167016476820) (lf 9150593952646429409308) (lf 101167016476820) (lf 101167016476820)) (node (lf 5839167571) (lf 6272523563778688778248) (lf 5839167571) (lf 5839167571)) (node (lf 1941733) (lf 828753600967917590) (lf 1941733) (lf 1941733))) (node (node (lf 1286173) (lf 136347495235595) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 8412535047308448284716) (lf 12819292319) (lf 12819292319)) (node (lf 1777753) (lf 8781388844198808289288) (lf 1777753) (lf 1777753)) (node (lf 206716307161204) (lf 792724797103849504) (lf 206716307161204) (lf 206716307161204)))) (node (node (node (lf 1597603) (lf 3309867) (lf 7674755353052736733222) (lf 1597603)) (node (lf 56628540153895) (lf 1035940071326973963) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166948361) (lf 7896107285733515526202) (lf 48933166948361) (lf 48933166948361)) (node (lf 1843297) (lf 7453178237092054122508) (lf 1843297) (lf 1843297))) (node (node (lf 112710479126669) (lf 3244383) (lf 7969903275824812474438) (lf 112710479126669)) (node (lf 7449485359) (lf 7527046286976412385308) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 8486529206778466173004) (lf 1695823) (lf 1695823)) (node (lf 15503777959) (lf 7305658332095684329492) (lf 15503777959) (lf 15503777959))) (node (node (lf 5704491029) (lf 102263641554955) (lf 5704491029) (lf 5704491029)) (node (lf 101717107859607) (lf 837769590141796392) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 7305577260705321746440) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1958125) (lf 999900282413105174) (lf 1958125) (lf 1958125))) (node (node (lf 121506572181645) (lf 1026915282100977708) (lf 121506572181645) (lf 121506572181645)) (node (lf 6644359235) (lf 8633977040986658373676) (lf 6644359235) (lf 6644359235)) (node (lf 8120901717) (lf 7231916385199915925512) (lf 8120901717) (lf 8120901717)) (node (lf 210014640521278) (lf 909831583300042784) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 13221568645) (lf 3522871) (lf 7969903260431649685546) (lf 13221568645)) (node (lf 1333088032240467976) (lf 1117009264881107028) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 13490495625) (lf 8265105217603160948794) (lf 13490495625) (lf 13490495625)) (node (lf 123709958095056) (lf 7453232280287582666764) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1187975) (lf 3359079) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 7822257242551085383708) (lf 16040583343) (lf 16040583343)) (node (lf 14966972619) (lf 8634103163766457532500) (lf 14966972619) (lf 14966972619)) (node (lf 61030211084331) (lf 7674728321559367811092) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 118209782210711) (lf 954848892238331932) (lf 118209782210711) (lf 118209782210711)) (node (lf 2039993) (lf 963880277192015912) (lf 2039993) (lf 2039993)) (node (lf 1761367) (lf 7674521149379438624776) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 7969930271034297679894) (lf 811059) (lf 811059))) (node (node (lf 6375858207) (lf 963870384875814966) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 8412679162496524402732) (lf 55531042054213) (lf 55531042054213)) (node (lf 1008925627905638600) (lf 7305793433487435923464) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3195149) (lf 7453232293481722200100) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1630343) (lf 3162439) (lf 8191291214212866113584) (lf 1630343)) (node (lf 8633913990596238000266) (lf 1053965467167572064) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1679437) (lf 8633995070778330677320) (lf 1679437) (lf 1679437)) (node (lf 15772442787) (lf 7674737324360576057356) (lf 15772442787) (lf 15772442787))) (node (node (lf 2214731789) (lf 3359091) (lf 2214731789) (lf 2214731789)) (node (lf 3959840787) (lf 8412634117704157593628) (lf 3959840787) (lf 3959840787)) (node (lf 114912858317001) (lf 9150639026026098540640) (lf 114912858317001) (lf 114912858317001)) (node (lf 1071986469458690250) (lf 792716001010778134) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1261056276323024916) (lf 102263641554984) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 102816283967642) (lf 1117009263874179112) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610110881943) (lf 882780298318970888) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147479) (lf 7453250302382673575962) (lf 8121147479) (lf 8121147479))) (node (node (lf 2886000675) (lf 1008908580441292858) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 9150422830154240180278) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810525) (lf 8191291192222633558024) (lf 1810525) (lf 1810525)) (node (lf 3490073) (lf 7969876235535350530084) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 936849888703545382) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 1035937872303685643) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 8486466144289054965814) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 53332690001951) (lf 6051207673089068548108) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1269899) (lf 3293521) (lf 7453376422963449479230) (lf 1269899)) (node (lf 130304007577765) (lf 837755296490520604) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871693) (lf 8412670172889455689804) (lf 130305886871693) (lf 130305886871693)) (node (lf 61029808136231) (lf 792714901499150356) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3422740499) (lf 3506557) (lf 3422740499) (lf 3422740499)) (node (lf 30239992635415) (lf 9150620974244193681436) (lf 30239992635415) (lf 30239992635415)) (node (lf 1745107) (lf 7305541231908302716936) (lf 1745107) (lf 1745107)) (node (lf 15906676909) (lf 6494019608349008805910) (lf 15906676909) (lf 15906676909))) (node (node (lf 33537051025421) (lf 837764098019508268) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819308721) (lf 7822257251347178405932) (lf 12819308721) (lf 12819308721)) (node (lf 5973401685) (lf 7231871349203642138632) (lf 5973401685) (lf 5973401685)) (node (lf 16711884985) (lf 972868784883023904) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1409359877) (lf 3457325) (lf 8781623047872106397734) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 1117004866834595916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512069) (lf 9150485882748046737466) (lf 13490512069) (lf 13490512069)) (node (lf 53332287299617) (lf 101164465258508) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 7526974222789667537028) (lf 3375457) (lf 8191291226307494019142) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 8486276978811053899804) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 9150621000632472748108) (lf 7449747535) (lf 7449747535)) (node (lf 9076870067985174806694) (lf 8191102047635353419796) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10537312389) (lf 136348502523915) (lf 10537312389) (lf 10537312389)) (node (lf 100617327796375) (lf 1008906378532012072) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307530437) (lf 8191020976244990836744) (lf 119311307530437) (lf 119311307530437)) (node (lf 16040730801) (lf 7305793441184017317910) (lf 16040730801) (lf 16040730801))) (node (node (lf 990878240020267148) (lf 1053936879865249836) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235326147) (lf 8265060173910305767468) (lf 15235326147) (lf 15235326147)) (node (lf 8120901705) (lf 7969786148149640167432) (lf 8120901705) (lf 8120901705)) (node (lf 3318163) (lf 972885277557686304) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3473723) (lf 7453340386469849055280) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 1026938369496236043) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564270217) (lf 9150593969139103825978) (lf 14564270217) (lf 14564270217)) (node (lf 6913040483) (lf 7969759128750899150860) (lf 6913040483) (lf 6913040483))) (node (node (lf 1302667) (lf 3359083) (lf 1302667) (lf 1302667)) (node (lf 11215841098488869093392) (lf 8633913981795782049820) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16040845519) (lf 9150639019429028773972) (lf 16040845519) (lf 16040845519)) (node (lf 13355938164705535475786) (lf 7969885233938512265236) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 963870386419851398) (lf 1026906483658555403) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 32439015923739) (lf 1117002666804314152) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232641470535) (lf 6272586614173472079880) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023635) (lf 101165404782618) (lf 2023635) (lf 2023635))) (node (node (lf 12819095703) (lf 1026920777309929483) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 8412724198492798189612) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117015867454554312) (lf 8191237149027105013768) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326221) (lf 7453250307880231714852) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4899020805) (lf 3293511) (lf 909834889216999492) (lf 4899020805)) (node (lf 33538393350187) (lf 1117015860944044043) (lf 33538393350187) (lf 33538393350187)) (node (lf 59928820162629) (lf 8412670170690432434248) (lf 59928820162629) (lf 59928820162629)) (node (lf 13134604257418382426180) (lf 675621310113693716) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 3288473609) (lf 3539315) (lf 3288473609) (lf 3288473609)) (node (lf 1466515) (lf 8265096193911231774748) (lf 1466515) (lf 1466515)) (node (lf 15101206735) (lf 666607519493423112) (lf 15101206735) (lf 15101206735)) (node (lf 1071985919098699946) (lf 909809593067241494) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1269787) (lf 112159514787880) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 1026943867054456872) (lf 4094009373) (lf 4094009373)) (node (lf 122609976631495) (lf 972852292208558088) (lf 122609976631495) (lf 122609976631495)) (node (lf 974903) (lf 7453376403172240179226) (lf 974903) (lf 974903))) (node (node (lf 11208532131) (lf 1035930177937129530) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167501956) (lf 8265042165009354391606) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6241820749) (lf 5534689831825006821388) (lf 6241820749) (lf 6241820749)) (node (lf 3244315) (lf 7969930278730879074340) (lf 3244315) (lf 3244315)))))))
set_option maxRecDepth 524288 in
private def p36486 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22a932c42509e5498e08384bd01a51f9e3f380d2a4c3014403891d6a4bf065c0c0512180aa448292ec0512241496e23d80fb10414966225808aa4af044c26880f0a4ab1f0c057409180ae02423f6c8ef0fd9494e3588244a4a321dc3e6523181a648c43f0524f80d2026c3df9234a46701a4919524d80ea111435b8420a4970ecc91652498ed643528d7d1af01a5462615c9188a1cb180c87252478226490a922c879110b244c442524381420b140785241821603c291fc06901a61f8448887cd010a001c8c7523d85de03c291dc075058e03c291cc43509d948ce1289232a46b12e403483b3246948de0349235885e102a919d11723111f963f280d2a463244444b84ee8fcb1f948ec80848fd71fac069522f8a92177a916c6dd08d5488606c80df244148ae3f080d2a45310bc279522784f60b828c7d18f0475445e88b82e4a44b05042a948f9923223e43ad522386ba0e32910c4a3017d487e31e84f2a35f46bc11e486991de21a28cec01901a646743dd521d82460c5290dc8bb106d468e05091a2a4330724876c63d21d9485e03981e10aee056a439c90110e548560919190910321ac44047c38f86034a909c7e301a5467e1ae80d3233e0602876c4bd01a613cc87687e0a42307fc8d6520fa3b21f6212ec35d04b945ee03a917aa41b47dc12a882f121547de3b591f690b7246442d520b91de20d28f8c07123e14826450886b0fbd481e0559205906e22ec3ee5203813a042c14e91cca4030b1c12151ff8f2e47f63d589051232245a417c8f5105d460e8c181eea3f7036407291b6a3f31abc2ca47c78f8e22aa8bdc2c722f547de3b98796920f242448347e98fd2034a8fac135062947ce45988c71259229648c88a4a3e3043c8db51ef8efa18743db51ed83b60e728f5c2f5070e0d8a8f4c4d301e1460606c80df2301464603981df2321479e1a8839ca3cb097c8f1c0d3233a20c28f0c055223d477e038811108ba023a8eec1f70d3e08fa8edc9011049476648087cea23b01c4029911ca3af042404347f180d6034c3f8815290b3249442c51d581da0e728e9c83123720b823ebc9130fad43963ad87ab21ca23da8e8c9230f6d473e3b5916312471eac8728922a32f1d6c8cb88caa39b016c05e51cb813201b40fb91c104be208c8d9c913106146be8d98824905301b48e04821838a066c06980ad0f871f8448887d48f7f220406987c30fd51ee641088290f721efc3e6887f235d47263f280d2a35f46bc04251c7875a4716069840b0fca21ee480887aa38720a445d887ea38307dc11d51bf8766159420851bd80aa43ca8ddc0ab05be1f5c8dcc913108d46de0298086a36b028c26680f08fe31fc48d9c9010fc946c606987e905c621363df884ca35f002420547ef92221fba8d6c2d300ea0ccc12151ab91de20028ccd199104146a6169834ca34f244441051a592261ff28d1c20104f121de4888876a343034c8cfc7fd233b244c3f1518381a6460c409519b824605623f9c7f311de209a8ccc9110f99465e49288f6a31b02848c651958f7e20a28c9c051010d238648c88e0a3230cd40ac518f9052034c3df87e8a31b0b3c13a518b88aa45e28c4c1f70471461e16f918581a621148c1c9110fc1460602c80bca2ff036406d839ca2fb01d4169917b83fe090a8bcc071011945de03a82d303fe09128bac7730f6a434c3ca517380ae022286ac77321a945c61f388578c2615323e4c7c910ad45be2e287a0a2db08241058768816f185c05b516b82a208dc78e47c78f8e24328b4c5fd03d6190a8b3c7750f29459648187cb8f96248c8b1c7730f6d458617c831486ab1e241aa87a0a2bf440c01c515d8402016c115515b8efe1eda8acc51d0c2a05042a7484f924a213a8abc0ef0c69455645289191181454e30487aea2a30544194514f8c2e453638c87ae91f723ec3ad514b9016229e48488a68fef1f1c3fb514980be08aa8a3c39f0e921eb43cf865a8f8b1f144298328a28b228c457c925115d450e17882e901e1450639b87aea27f00cc01a8678816f02dc0de513d8f0a169489dc1510ad544e61678270a26f0b3413951358c261c741f784aca2671c4c3048471095944c63ca912f8c8244b64838909118544ae00f803507ed44a6739828920d1449e03083fe8407080c1008376a24b0dcc1bb80a104020b3c13951238b0a15fc099512180e2043c043511f80e2447622f808ca2371aa43b4511985c2445e41089111089445603b841d0f16106a889c8ef0fe5444603b84d5221f1074886c6a90d661da2885c2fb0625442607180e90071441e3b68687220b1eac46789091235440e10182050ed116363c5858d00ee135420e510180ee135420d50ff8f3e177a87ec4df01e143ee30784b2a1f31d743b1858ea1ef01c404350f58246051225ac60f096943ce038845d011543c639087aea1df01c422b808aa1db244444b45938b261d7c2c64451899e01dc21d83b908390226038811108a20222875c5270a521d9c18990e98452088c01c47998ef216f43cc50e78c2e1eba872c9251229438e3b587970d02438648288cd9232233286fc7ab107e23d448e50dd8e42436e30787aea1b313ec28680f0a1af1dac3b986bf0e4643563cb87b521a7240c868c9251245433e3b587770b561e62866c76b0ef21e62865c5210a4600e2125c207059a092a3cac76b0f29) (ReplayFast.packedGroup 6 0x417c7be904b00da0acc04b81f71f6e071408184511cde0a040cd825f106220dc48988bb0fc61f7406980ab007600f402480891ba5114682f8fb71efa0714825809723ae374c0b78ed10246040c039815902ba078485284510f9f09f47fa831120f5114612881f7056601b412f91cb106620c434c890112261f3c3f180d324c6131c850909f08a215ec84d92072145023679d808d0ffa44647bc8dbb202641047318097039e0afc1ae81f701ea098c41b88bb1006416c7d2819b107e4a1c762828506223fa288cc2b522323dcc6b28e371eee3d8c1288095050207dc12f91b924f1446615a80972232497c6d78e5d1f4203fc128803d033605bc8dd8ec105123f7c1889046a4bf01b40e78097056a01cc1ae81f7251e098c0ac815d1062078448987e3108e466c07f80d304a203fc92f828105c1497e7218e7d02ea131c73d857b1ce9466e15a8d7b2522348288cc097056a401c6d18f9d1cae0d7407f819b007a0a0488c47e1898e034c8c787e10fc6244448987cd0f760214201801890af01cc8cd47fd9e761ff47bc90132082025c0e7835d057e07dc13188371176200c82d8fa5107e3b14091809700e6056442b8197030920fe04b811b033206023fec08d1e761ff47bb90071b5e025c0e7806d04a23e840b7883f1d81488633a8038907f048c02c82b500e605640ae80d902ea411c82b883f008247ee1888fde907f03fc04e857b0aee414482c84c701a6461c3f0827b122203043e68085085e10ac82a84a32099209647a883e8ffb023479d80730ffa01b40fb88251aca3d8c0b78e97024605640ae8f7b03c23e140e480ff01320ad48fd89131062097c13e83111ed947ee3f180d3098e05d47bf857b1f05215e06c8059013a460405f8311252920960fb806d01320ad4039835d04c620c441b891311761f8c4238803104a47ec091815902ba215c07f82512381481e02184370109470615a82e490af078406c812300b2073c15a809d1af637c4081926301a637b42638de3030a15ec2c08197028a02fc9108856904b0ad404c81f706ba098c41889130fc620cc48088250f9e1ef40e7806d0236488c0cc8d7b01fe094401f80d32382006404284b70d320eac2018425083a3f0a8fdc2b5013207dc1ae82631062244c4238d3901fe473612882e48ffb026415a80731b463dcc7ce80ff039e0d740b78eb9024605640ae80d903c240ec8fd89130ffa20c413191cd0026497a8fdc0690fc6034c26390310af605d481c408d9e7601cc8fd8f792026410404b81cf06ba0afc0fb8263106e22ec40191d71cc6481c7d2819b2446046c0468ec4a40f025c08b81230302067476251fb9e760ad490392831eee025c7d0810323ae39740cd91fb252f00ec02a8fdf049a0a248dd51fb80e6021c091808da3f60562043ce5d1f42040c7bb809700da3b040228087011a0444225845720aa414482684bb0902208294ac721054d4a0e03682b500e602640fb91d7250638dc7b180f90502072412f883112261f8c42380d324f209347b68055010e0234949c11108963e0425d8f7ea50707dc15a92831cd63eb4948c0f90502066c9435283856a07dc9478073250609340ac80d923f6021c94480552446046c758528f822e048c9119289a512066c0cc8e14a513390c0ce8ea8a5070ad404c81f706ba098c4188913108e4a0c1408e4302060b92941c2b501320d7413188311226211c4198901103a49e472180f925064a1e04c835d04c620dc45d87dd244600140555279856a49e2941ce43033a3aa418892871f2149e608182dea44702640e7835d24f20602903c2b5200e3dcc04c81cf06ba3e7408191d71cae0a040cd8261106e22ec3ee88032511475e028807323ad46e68dc8830a233481c1304f3ba4464464813905f1efa412c79d806d0566025c0e681f71f6e040c9308e6f0502066c12f8831106e244c45d87e30fba034c055803b0092022684d8071011a022422090a10976427a93fc24d05c1446688c8f79202641047939271839e0d7408e82bf03ee49c288cc2b524c249fc03692831eee3c8472e832101f244647ef80551f4205ac946d0572517025c0388087011a044422a844920aa41348288481009212ec410511981f201b40f9824d0512446411c5283856a02640fb92831de238ac0e7835d01f20a04131883711761f744018eff03364a26055800503014a1e023821ca50707dc04c82b5250638dc07c828104be4a164188913108e0b8a941c1d303ee0ad41ae9281823a49c293fc2b5200e3dcc78d8e570132073c1ae811d0502098441b88bb100606040cd8f9ca447488c6e9927d9e7605a47db527b912e13c2938c09724f5488e9118da324e23c6a8e6c099013a098c13081f504f647347eb527182d23e72911c2bf244649c41908ef11e4e35547908097039e09441ae81f704c620cc41b8901117620744018097030e001408d8e8906223c3c13e821ca447488c6b28ef102d23d8a911c2bf012e073c93e835d03ee098c418891310ca488a93ecf2124ee36ba211c077084549ee0c392799002098a93bc1691f4149d631a92738a4a17ca905c71505512006905880090cf20944808866a4e340741908f30911321ac44447fb92221fea937c09501f20a2402380aaa4a701d4929526d83fe08aa935c4170b21464e0879192a3c7478c131526985a21cd2933c07100aa)) (q (ReplayFast.packedGroup 6 0x34e46f6819902c605c46aa8def066a057c2bd85771bc637c4263863d2305463e0fb82b1237a097c13d827d231d46f604e8103038a07dc03682b1013220cc8d9921b23b6484c11c831d24c234e40b181711aaa37bc03981df02be15dc9028df1099637ca8c7d2611b22016c8de80bc8fbb40ac0fb82b1007e09348c78e431f223eb414080f904be486c3ee8311239546fe1dc8422a31f09448df518985f60dda7e1c0ff23ad00fe01f8fac8fc346548c4403f810e0264158902b03ee48ac07f803f1d5203fc8db827d231d00fe036811b007e05940b98eff1f5a3f2c19a81df02be15ec2bb8fc31f9a07443f04801875a3f0a0c0c1811002098a916d1d9010946be13e91aea45740ac0fb91bf1c860a0407c91aea4470c446c8521f80aa43da903c4bb1f85481616b80f1096e137c3f481d11be14806463927aa3d30eb420544a7894e03028eec715054d475e14091aea3a7077c42b51cb9c864a247548045015546fe9308d7aa37b030430b81baa377225c27651b98e261eba8dbc1f7235f0ac48e9825ea33744143425189898e1fa289cc2d701e140ae0438f9d205644e28b7c69507f540ae80e8103038a0ac49308e570502066c82f8fd700aa45e487b8111206e45bc75c92151e3601ac0b5903908aa112481590310092120425d910ea2df066c0e2811b008a02ac8b787d4a273368c80e816f1d7248540b48f1aa223043425180c0a0bf011c0fa87cf8156481412f43bd877e0ef43b4426183a2231a043c2610f9e021c82f8f792082398c15d835d039e07dc131883523563e940cd8184a137014c87b4089833a0d3a043c7cf04c202248238e5d1f423ddc0cd88651fbe021c6d7816f2271021e72e8fa11eee066c4328fdf01f2025c1598071252e0c4404348658566093407c804705124442044c26105661f3c0fb88652366211c0448f631c6e03dc14082e281130984044831d03ee0acc3e788651066476c11c8251049a486c3ee883510d2426c8cd8dd2a137462407c828120f63edc7fa819b00aa02ac8bc804908ae426a8c7c3111f21462683d8e6e90cb097c43282811c6d44de89b815aa2df1fec0c1513986223b02432c26304be0d741408e6e8f9f098404487cf063a417c7bc9041104f0d7415d81f710c91f3e04487cf06a2411a3e7c26105664984044831d03ee209c6e98fb704a205bc79d8ed1104646cc3e7825e904f07dc159831d104e09446b2835d10cb41ec13191b310c9209e0fb8099056601b418e8f3b1046209c8ca91b3102a098c12f835d04f609f46b28f631eda03fc0b7816903923a5c77887e9024644e40cb81ef02ea18847c192171f0944e60919181061e056c18891378f1e0d221a7c11b12310d1e1a38761069d44668e1840a84c3022418e8f73204e401c809835d0576446472b828104c220d4434907aa2333dcc81381cf200e0aec1ae8089063a49846d18f9d071a05bc4328eb92366098c0fa8fd706224072888c0952375443e04a9254a20301b48c7492580da46ba410c0f71041248603b910e923f1304927491d856648ca3dcc06f0f7116362c6858e92370f0488849198576488a12ec09904b924560809238922712f490f4911813648b2484c09b2495240603791dc91f7130c8df48f580ee4962479c4bb246d021603480848d071db434146858eda1a120c0c097030108e60368238815f0254057425f8132097a0c1c0970305061e04b8186881b01bc206440b80de102a055c0950155119e04d8466881301bc204441180de1042207c06f081d061604b8184847f01b411f423b80da08ea11ec06d0479054e035815288cb026c2324469813611a2056c095015902c604a80b08a731dbc29c453d8ede14f229dc76f0a7514de3b7853684c70264131446b813611aa3cbc76b0f2d1e6e3b5879a8a6b1dbc29a426181320982343c76d0d0d19fe3b6867e8d031db434048f180e646da477c90911f5214e48488528feb24243fa48cf9212233a475c9191229223648c888c907b246441e4809923220223dec9010f792076480881c918f24449154883922223aa436c9111105218e4368862908721b4421481190da20423fcc86d0ff1231646388c49167231c45948ab918e22aa449c8c71125203e463880e91cb23d447248db91ea236a448c8f51121234647a88d08f8324943e041fd924a07f246fc92511bd235e49288d690d721ac47948bd90d622f2450c86b114121d64358874917722ec47848b991de22e240ac8ef10291eee48987ba90e3244c438481b9226206a3d5c9210f55245e48f87aa922b245c3d548ff922a1eaa47ec91d0f5523de48d87aa8eb723fc3ad481991fa1d6a3e0c8f70eb507f640c81fc80331f0400c47bd8f7a00623ddc7bb003141ee1ae81cf05760e3279dc06d231120fe267924c906f01d490048318f0e45ba3fec0a1226d1f8e0509138818b027406240c1813a0302121c075048511d60518474848f01d4123424580ea0912124c075049109e6050827884e302841384273814209ca13ac0a104e909de0508276883b01dc20e415980e605620afc07302bd05860398160811f01c404740bf813a02fa05ec09d0179030e04e80c282bb01cc0ae415b80e6056a045c0710115065604f8194883f01dc20f442180ee108220dc077083511461e09100849704448de40d380ea092a046c2d723d1022679d808d204e) (q (ReplayFast.packedGroup 6 0x393c8908f631d2e3db492e8e3703423ff2727d121057207dc727926125123ac2727d12100e2464c9448e4f073e39ba758ce6b1ffa3fb2737ce6f1ffa3fd2727c9191d62046c7fe8e149b4700fc7b9924f1b4601a47ce80fd02de05d40b4901d1d7240e478d8123242a485c813903b1c9e12dc25e84c7206e40c42bd844302ba106c92fc33106763f5e1e283c30ed1393e7ce81c523c6004c0fa919f1fae065c9018e4ea4b32204204519f81320aec8cf524f807e47c492751e381320aec1ae91e2a4ab183c256524f807e44847eb81f5021e3dcc75c811b1f3a058c0cc901d1e36246488e9026a333466411d524d899e1072925c45d011d129e15084a69cf3492c07b81051cf1492e72180fb1f910d3e6e9834f1a7148e669c81991af548de17c8312a4671d1c82a522386b20e72903c4db0845481621f841ca37b12f4463506b80e6077c0784e4fa512393c188906b1cd5393e727819b1f213ac672780891d6146de0f08158a3671c4c37e51af8e26439a8c1c39f1b8d45ce6f987ae8fbb1c3c3ee511da32243f600f90f6a15b007487b5071a40e3f22835c19b1f59419608e8182a0bf073c0e28fb68e8b1d143d7505b8c261eba820c39301e140ae16481e324ad1f860f187e0a027051409383129fd3170c28e91709f4b18fc2764f79875a1022397c72f01e1021e2ab815a807f00fc043905a9e4f1cac435882a9d8b048c0b0408d83be01cc0464e7182b600d420d4087807e021c8234e638bfe1eaa3f0c2d721f91f7633486fc8f9f1c3c37e4087807e3dec81581f70566021c140825f243603e404c806d007e1f740e2819b236e1fa43e7803b0092371c83f9173212212ec843844122f1021e01f8f7b007e39ac3ee81c50206026481582b300da00fc04392611b8e09440b7817502d2424c7668f3103be048c0ac815b242e0c742bd90951e761f848434dbb9be6060222ac4db083500fe043803f1ce241047d284551e4e36ea22ace6320260ae47bc8fa5033603dc7fe8fe90622398c80982b91ef23e940cd80f71ffa3fa402a809700da3b14022817121ee45e4839811108aa1124838906520d6120425d88209ffb0a1482f4e7d8d1a1da23e7c03d01ea1f3a738c03f010e40ac03682b32306040c7388f771c6e02640fb828104be46cc73e8e97242a3bc40e392131ffa05a46b24ffd85663ddc71b81f71cfa3a5c02990f7252645e273ec103034201148d74e719ce239f40b781691d8248547904e7d856607dc73e803d236d39f60b78e15242a05a47154e7182060acc0368e711cba36bc73e8f21242a4644760801f02e24a3273ec16302d63b0482b8053251539d624080ac9ce339c401d8e7d237a39d4022804922f23ff490a84571e813ff622b8ed49ceb39d47158171242a385273ece7102060acc0b18e7d1a4234e4140819b20be488a73ec16b0076040c1598e750502066c82f804922f239f48f08457215939f622f8ffc9ceb447c73d4e7183ee071404b8103056601b48db8d21223a38ac19a81df242a46440af8e15003e045c0b88e7b0aee15ec73e8e75098e47243de83ad231639c288ec2b303ee46dc0b1816b1c2a447473d51e7822243ca8f2c45722f146f66908d55008a485469c51b78206066c8d7c2810f9d460e7b187dd1f4140ae7b9902b200d00fe0439261007e36ec7938fa4a273133c20d4f2782de05a476292151e4d3646267851283031d043d7403fa4c2021c01f8daf03023b0490a92771e4106060b78fa0807f4984043918300da07dc01f824d04a236446b287dd0622060276dc2a30f5d37ce08681b7094a02fa0c0c1031aca07146c8805b0562026469c817102c637bc6aa833503be46440af8033025e04b42bb857d0af61da46f88de30d1a131c8de822a807f4984043803f03024812409c85911fd06060c0803f0206460c0439139102648540b491b704fa4792409c1c5020604340fb82b1013202740b7817502d23b8c7448073066a077c0af85770af63b9476d84c722021a7c0468ee68303460c0fb9261010e204c06d80d91be609341288d911aca35ec0c083111a7106060e282b10332046c0c0835923cd37ce9308087007e4814409803f2306021c89c80f303ee46bc6f951cb806e0fe26f9c1c501e6036403682b1013237cc0b7817502d23b8c744833502be15ec2ab8edb097610bc8c7c8c70fd61f3444091caa26b1a341154df382de3b82409d18303ee01b4158809924c20274043918f049a09446c88d651bda016c3ee81c5020e37cc46387e91026486c12f827b017a03040cb847703de48c431b863f0c7a10946f78df10f3e177c2ee91350a3a15d4915d1030455463e9308087007e463c902cd6502de3a5c90a81691de1463e01f9183010e44e408181f7231e46be90a8169235e47961888f0ea3af1e7c2ed518f838a040c03682b1013202740b7817502d23b847718e8900e60cd40ef815f231e155c2bd88c70fd63b6c3e68881085e472e0428009081146f613d91e4807f00fc7b15183a0563dca89cc7dd2056021c8c191bd01b6036408481f70562472c18e8f3b104646cc89c51cba3120e728dec08720561f748c191bd0206488c0fb91aea273097c13e92229be712dc25e84bb097e37c46f18df303c601dc89c51bd80b243da8c7c4b71dc212f425f8ee51dce078c89c51838206071403682b10132463c06c8109021a) (ReplayFast.packedGroup 6 0xdec37289bd151e3ede38a87ae9f5b1b945474f7f8c1618f42d78773031e06f402c8795026a1dcc49e8093013602644828903114a238486885370a7a1edc28a8755070217cc1b98127060e00e4239846f151e28dc23f86e48deb16bc09a8097012a026432186190c3a298c29286f51f422414404885b114a06b429b89650eb2182c1b38f7f0bdd3e862d7879a9f3b21c444c46f58c3a298c2d787730dea3e4648287948deb1e9c2928619026a025c04a880910b623840d389650c1617bc0c786f514013e1e46088c3114a3e1648385370ea21e527c1c66d0cd600e27c0c5af0a6e04d40e04f7f831e28027bec51f0bd93dde1ec8a509ee70b9c91e4f6d920e43327b1c5970f293d560a083189ea71ebc730c7011cc13d4638087ae9e9309a437c4f1b81360254303860914a228dc245848d09ce0f6478d4f31a3fa1e52790c26906e13c6e50f86cd15093bfe1348ef185f60dc2773c20104e53b96389871d1dc72a3c5428ed1813602643ab4ecd8e02026c04a80990f5217ec51b87210e261c744de8a8f150a198437288e91086263e1488219131d3b0648387949cc3026c04c87170e1e2a1454787578cc21b9237ac37d12ca06343058525013205fc30c85ed0dea1e3c4f1836985ea0e1c1b446f58136025404c817f013e1d5c1b487b1070e1b8c4f18a8f05f20d443b483150dde1bd40d88e608eaf24f404d80990eae0bcc17a86e50ed2278c54783c90cee0d4401c831500be0c4a75cc2cf06de47b2758c06d10fe21ec8ca91c9001e08ea754c09b098a231a05bc617016e03c404e81bc9d2f18242f94e89877210f420d4e7980ba02fa732c7d710f1397608080f501fe3992721c40b24a202123f7c7ef0fa937c60d080aa9ba70ad41c64daf8cde1bda6d1c611038135ee6b2906f086e418a6b2c42b086241a26aac051017d240631885250bd9209e0ec812b0329208609882fb03292076087880180ae43ba39fc1d902b11ce634a83f907fa114c303854e8d7b149430286270bd911561dc858508a90d3e07d8049090202ba03dc05508be022a01fc03f00f6401c1a78daf1f4205bc0ba8169208e3b0482b8f210d7a485482582bf01fa3ddc0e2809700da1cfc72e803d2466048c90b9059097a1ce43f2473fa42a412c15f8f77038a025c036923300b2042c091921720b203f425e863d0fd6231c45087cd0e720214276804108ee3f7c14e80c08e731094217843520a241342bd854923ad1af612791fa894f1ce43d7434f9eee3e8482391211fbe043c038809700da47c48c98ec121ee023c72e817102c6012c00f805720ae3c848c89217209a116c224904b1be2415415f848110410226087924a80f700fc6d1808901e60d3c04080fd020201ec07a8fc91c863eb415c81f700da129c7b18e891d5205cc7e586bd073e3eda35ec11b01320d7448c8263032e20cc901881d0f7a3e4410e827b017a007c02e882710023eea1a7c089007e0d3c6b28f6300e203dc8c98e36869f02246d1803f0d7a0d3c07991f11af603dc69084a780b2129c8b9434f83ee0d3c079924a8d7b022401f8e790d7a49740828dec8d7b35ec92e8e788113368c15c81f700da026401f8d5501123d8c0b7817502d23dec74b8f831de2048c90a92171efa3e140e486bd1f02209c7bf84c70fd2465490d8263070e0ae4480873f1f0d209e2bd844302ba497c89c46bd9ef605bc74b81691de248547be81c902ea3e0c09192171f0a0ae40fb806d013212f431e87e9118e465490d889704c6374c1c38f3a811300fc6d18d550e8e02220c2c677244102260c2808903be1af2044c18501120ae40368099104e1af4091921502b642547d690911d62072c25e857b118e421c44b842f1225209e0c28089104e048c90a92171d633eb40ba9092904f061435ec6bd02d20e7c79846bd873e3eb20c2c089057201b404c905f030a1af409181e1104e42847db90a5097a18f43f488c70fce465444b88b91ba63cec18e815d1c9f155c3124dd3810613ca413c1f700da478c4138ecd063a05d40ae8dd30af637c66f884bd098e42d26f8d0c7097642e26e9d0c5097a432235ed05f03ee01b493e91e31be205a439e8e4e8d731ae435e8768830b417c15c81f700da02640c2812302b2056c18e8dd3104e42847db90a502ea12f431e90a3118e15ec44b9229213d374e82f92170b0a374c8f18fb702ea428a6e9d07102ea431425d90b6830b417c15c81f700da49f41ae91e31ba649f482f81849be307dc15c835d25023bfa0c2c2b903ee01b41ae91e304c612dc41a91ab10d241ec1908eff1e9e05d425d8f511e9215cc31a864b030e06142f98117032e066c28f814500b238aa044c74700da07dc15c8eb9073e3a2482f8eb123c602240f08df102de3b367e484bd1f99022625b8e8900e63b340b780891f92390c25f809d02163f3c16580f09d9b12dc74480731d523b846f88175097e3b8c7739217059600b4920928e9d733b340b78fac9be337c47704eb19da205bc7db4e899d623bfc0b78e889d6305940b48ea89cdf19e43b44dd3a502374a727cf4f097e3d526f8c4bd1dc9374e7a784bd1ea535566d181f7007e393c6b28d7b069e35943a38d549b8f18543d74d559b8e37b46aa839f1ba535560e281f700da478c25e84bb1be2378c9388d55024607842c2815a869f48e48c1834e9c9f00fc6d191f10572)))) (q (q (ReplayFast.packedGroup 6 0x89c54243ff9cc2259405d8a930c02180c2fe8a51146e29d42e7851f22e212221b3cf7f012e025404c876d0ede1d345428a5106ce19a450082fb07fe084c113829113790ffe05d8a9306321a5c367854907fd3dfe730896501762a4c49e809306fe0df44de8a0106ae0bec134831506260ddc02f8221024a00e433a84730df93b9673089650e021c5c7728a85146e1db47688603151e245c38a837f13793dde24480bb0da22a4a779c48901761b3c5494ecd8a3e45c2730ce610c16278c3d78719146e17fc8184e618c1639847798a751d9a1eba779ce610c1602ec5498ef30f5e29442ff8719146d398630587af0e021c6c38b8e61137a2a1447290930eda23f2779c5cf20e1278e04d80950f5e1c0438d87171cc21c644de8a8511d2239c51b8811112643bc7bb848c931f1c3c3d7483b87821072244ca1f107612243038a50907720ec7db89bc90770ffc41d8e7b14a120ee4f1883b14ea428c09a8a1f1efe263c1eb87af0e2e2a124f1c83b14ea428c50f80bb1526025c1bf837b224e25945008a5102760d541ab85ad13c61e843c3818f14c605740a88ef29077287c05d8a93127a024c41d83570cb619541d4902b07493ede38d87ae9cf7147c2a6483b8c1a122452843ff87fe39ec52890a30a9620ec87889bc9cf70ffc41d89bd0e42431450f483b943e428c1ff883b14a2122404d80950f5e16d473d4f7f89123d4224cc4990f5d263e3b785f90b5a2256852853c9077152c1f79127150a1c2c41d870b012a02644c7483b9076237c81b43ffa14628dc1ff88950c063dfa44ad0a3146e0ffc864854b079a026c04a848d1116225446f8811218e0f945428ed1151e43bc7db89bca1df04d404b809521dd431e8518061218e0fe2877d0ef224f0dfc7bf50ef835a3dfa864c54b1ea10ffe8518a1f14a2449c2448f6287eb0fd401183fe9cf712642558e7aa18f02ec3658a92a18b12243d750b9821a0302851ca1f20e2294424490a30f5d42de3b28696a14b22ac48b50a3943e41c452884890136428c3b780950e02429451b83d3091a222c46f8e60a14b1c043908ee5137a239484988fca14717fc8a68a36891312243028a74891317dc04d80950b5a182c4b28609146e139c1e98489111e229c850c1370a79427e38486cb150941c6303851f0a9d02ee05d8f53920a47da78dc7031da102ee05d8a851e361c2451b86091ea53c6e78d8a750c0a3d4e4708f529e3723847308f1b0f5d418e0c791889e3722342fb8f1a9f9f2294466867f0eaa14d27c0c6051ec71c5c3d7448b8a3e154a05dc71701763f3a0d3c227063102ee2458905111a069c7b18a5120e202ec51b83d320c502ee0d386091f02424c4de80bb12ca0df45008227212b0bec18c40bb81760702849c37f06f625945009087831e06ea7c0d071079a122c48281a7111a3d8c52885f90e2e1dac4758f81137a1c1c5478669226611c439d86f69f03122c4828097034e22347b18a510c1217e4452885b1012026484989650176421c7c08a010eb20d9a849c5f92123025c04a81eb035541c638b907122a628da843c609017641ee0c781bea0e3069c2458905111a3d8c52885f90136025424484e720c71b3450f4f63813602547b1851f0c0e154c1e683eb07de287c51b84e709113d8e2fb85fb146e147c1f7855289173d8c50f8773091629d42dc8794a0bf1e3c2ca50558f1e0d2a7b1c7731ec6122c53a81a70ee61e542d785a314a2298c1f590518a3a1542245c1a70916415482f905107d6155282fc7731ec54166285865aa0ab1834828ca510b6e1e6a245c773143e122c3ca504d91fa2394372448b834e165c2d985a714a2298c30682038a3a153a0d3c1a70f52413452885ff0c0228dc4b2905120b214543b1852d0a564154542871d040624143cd4203826a24f4049885b114a122c29c8a01079a063c34b805f040600e282ad0590a2a41440d3904d14a217fc51b85f914ea1e9409a9055120a229447085391da20f341eb8a8f143e14048995059a0a2069c8268a510c0225942ff8a370bee1e943d4877320b22a147c8885b11c2122c7688a01151e063c23885f2a0b3069c8268a510bfe28dc2fc8a7520af1c7437a50558f36414682685b714a141363b981410f2e069c4b28603146e17dc3d2890511c240de77287ae9ffb0fbc34b41a78ed6026c04a8ffd034e1c5c73087190e362a1447388e5146e26f4449903711f9412e1348376a07718642f75037891a0dfc1ec8965206305045284ffd8e02069e0d38fcf8dea29d27d0c6690ded1bd630287ae8917025c04c91eb06ca278c1c083510749069e37a8a510b5e04d47c38135034e1bd452885af1f9e026c04a80990c8218647d089051012216c44688a511c214dc3aa87591ffa1e9c24586e5146e2a3c813c60908e217b27fec097012a02640d6836712ca28047fac60b1f993e8637a8fa114a13fb640789169f9f1454292853714c6229430e88c10c811bd637a814103d625927e6c18f0bdd1bd60d387730b7a3b0432441a78b7a1bd452887730f2a241448688c5034e45a47bf41a78dea29444048135012e025431e81a71eff05044b246f58ee616bc37a8ec19d82230a37ac5af0dea18f47bf916912c93f2e4558fc9921a1e527ddc8a70a6d3dfe2d781350ee6025c04d80990c163dfc5008795120a216c45288e10a6e1d543ac83670f4e) (ReplayFast.packedGroup 6 0x1dac391897521aa09ec017801d04560e044bf821912c32584521c6071ac206724bfc0e1005e090c050809f130e3da24bac27b005e007411580e104860dec050897513160bd43858a8106c20e0452186050c1225fa540c5f70ed6204a52ac76b070e43524f3c9550f5a0d5c4b780a30142096c4f389d50e7a1bea524c7ab102206b24f3c0e101be29b24eac5f706f61dac4f387790c0e18143048a55147a1c3479849d1849e09346d44987948627544a5497f813a028410c8943130e25fc0f580a91c79255e330868092ab0d5c4b780250f5e2744380837b0146027c4c785f1138e186438c8a491296255c4aa85ff239d29260ce825b149129b61ce83a69493038406f839d24ee38d20cec0a11c6629240cd819d1d392926719809d014238240cc8e3c93ab02740508e4903363e2a4e8c9c71ac1009604e809f004a038e30881bc804b038407180df004a027c4ea80b713a1275630589d4944f23dc4edc9070f352756513870d06f61dac04e809f037e04d40a089d51492276c2db8f6d11ed29263b585af122e23dc4558f8493ab1dac4ea8a49146747f43cc4a27813a027c2fb85ff0bf606fc0a08a4893a30dec3b5809d013e27445168799120e28cc47b85f70bf206fc0a08a269467028c05087070e1628ca521cfdd1e120c847e849c78146027c30389c6941b1e148a849998a2e167c29b496fa4a2028c04e8a0d133235744b78a6d0c0a181c3048a8114b6358452181370b6207ac9448ead1c0611ec2ef84591d5529b66ae896f13da028c04f8a790be217cc53686190a2a147c52d8e318c021e140a8859f026e15ac8a285369ac300b400e81449abb182c04e809f0379271e28f85f2933335844b789ed01c200bc1218999138e3574914809d013e0c440df4d5d813a028404f82ab0f5a06f24ccc99901aa00746ae90f71ec13576718809f1dde3572718c09d013e38c26aec09d013e3574718c31103713586051801d014200bc6b0827b1c620c4411587dd1532096c7194e319eb63584070802f048635764cc80d5013a0074050809f21ee3d847188f6b1dd63da46ae8281073e05a47ae4f618146028404f8219151a1f7454c825b1abe093c7b74d6193da271c1c38d609ddf3d9c1908eea9ac3035404e801d0142027c93d839f1dde43dc7b081691ac149f63538768a4f71c6c154527991ca217a7adc38713d93a4e47e88d10cfd38ce04e80a1013e38cc7ad81a11d2549de1c389e6a4e70e1c4a552718652243c3cb492392461ed2914c7ad013a028417682a89c830dec9144a33947a1f7451949b581461af44da4e35813a027c7208e34a49f1de49384e41a49e3a8c0ce8e408f8b1f144944e359c6a3d82938c3290f2a243e3e4890ea4c722ac48690cca39f0e1c8e74a798146027c9394a5594aa16bc53c525f8f8e14da92ec7870f41494601680df02b13eee7dd88f6a14b429429a4e958ed63cc271ace95034238d2927c1990336383a722c19d1c89492e16682070489490616391faa47b0174060523996e62d841ea8b54a467136c49052298e0e096c47f885906c14886106820f0ed1481604c82b10fd147ee0ff8244a3e30ee490251d7898a0ecc34f8410a3271a7c207518388ea182424451738136130c463463b8c7618fc6fb5171849e07cc10e513383b60dbc0ca51278ef61ed2841d083086a425a877c4dd0841434e1628295040209c2864d0e10f2d0cb6039832c9f9b14947e650c78cc21a12862d03701e2027c1bb4a2fa146283c1eb8a2ea1470f641e98a1aa13f11ec23c8e10914f229c47150939c3205b46ff4019911200623a9c61103010cb603b8592864b0c943a9832c8fb746ac3ed80aca123231448b503781420b3c078503185a6090a7d6c06300713dfe3388f778f1a1da2779c2b103ea09f412f4ee581de0374122802101153b8e2b98ed189b6108241dc4d5107539867468e8f0ae63a1a549c5f91f0e1902547c6e1150b0e0412c837085430a8408580c094eb0e3c180837094c70e1c8668a51a1a61eda51bc2c9073926f64de83a8943f43443d94a018f52202c4f1c381074926f6815865a92cb197c34048e78a2e166429b48d791ae232a405c517101521863218841918a24b2405c59923de14dc45389288e9718343d746cf8c1a1532244c5250bdd0d9e0928194817702ec5498e6112ca0d9c1bf89bd06ae0ffe17683a886cf0d9c1ff88e686cf0d9c73089650f4e0dfc36789bd0e2e1c54771436786ce0ffe1ff8489101629d4302905887ff0ffc40780951cc2259404b81ab035a1d2c0f58a749017203c405474b9cc2259405d8a930b9e04dc528436787fe3b941b38a510ede1d2c36789168e970d9c528874b1eed202e1ff8e61212225923a5c7a707fe39844b280bb1526025c04a85970e9629d42e48a63026e145c0d6914b0a6d1d2e3d383ff1cc2259404b80950e961d3609b81ac8e9739844b281eb1022232440588a70fea165c1ff8e6112ca02ec54986430c92187453185cb143e04dc29e843502f90d9e1ff8e6112ca02ec5498097012a0d9c3d3874b0b2e173c2e28a7514c618740f5916903562024460474b86ce02ec549874b0c26427c51b474b89120ffc7798a850e12278c51b83e70aa90d9e77283ff0d9e245c772884110c2026c04c874b06ce3eb2367ce6112ca02ec549837f06fa3dfc4de8a01151e0d5c17d8ed10626)) (q (ReplayFast.packedGroup 6 0x41f40b285491d9528764b7922d0b9617442e2879f139a28540a89145028228728a2ca1900e62544541c1eb1df128760398e8292df48b43cf807500e2366c91685cb0ba2171450e89cd12de285250ed22d0b9617143cf807700e245144b786c513c2101c6e2496f82a248b43cf807300e235322e5d28f0b9648b4368802b0036423436583fb0f3e28744bc8071130225bc4c44a1d8d961b14015801b07f601dc038925d15064a4c11b8dc31b8a109c50e529380e227344b7c3d71b85172e91685cb12dd497692e89808b97423494786cb245a1e7c015801b0b960fec94989cd12f208dc3628a1c829305340a4919ca52701dc217843520f94a46015801b0d220fea947d22d0f3e01d40388d9b245a01d43cf80731e2e01d40b48f98a4ef093c93b528d80ee01c46fd842f21854a2e03b8073085e3d367a681691f8d4a2628b8534a45b0d5c91652878f120d4c7d7501180ee01d40388da11fab3f541299010a50701dc03a8071085a10e46d0459b8b3616642d68a148b3728642cd8a5c9507277411b8a82a50309341278dbea4f701dc0388dfd0d3e379a93bc07300e23e4e7898d9502d23e4a7cfc07500e601c46d38f1d02d23e7a939d27314ba16ec50a52738b4a16a450c526b80ee01cc28e8590a4bb293c11b89d2a11b0d5c846525193b229cc11b8984a28b260c4eb82370d8a2982846d14500e249446e6914524a201cc03b85932132423479b84310aba1b4450a525b94c2275c11b8982a4a303a4072807700e618d43c385250b2148b607480e500e648b492d816d24a23cda92dc0e901ca4264928d25d0c6948b607480e500e2497431a8dcca453372c0b58d4c9d433a0c7508d3323fb01cc03891cf82c63532750c0731d0601c46b94e839d4205a40b78e829d433a840b28ef88fe708fc3f98152a373355c0b18d3aa33303a406b85132296454a8c5c60903014546289914b20b53ece0b48fb2a29703a406b87190a2545163cf89b51e653abe0b281691d5d356e03980711ab636040b18d3ea10f182c84348bf917e44f2879c16902de3a2a751c3211d4542b674d83211cfd423e30587aea01b01dc03980711e5e37140b48faaa013260c0a889729fcb09441278fe4a00f42dc1895005828a0c6a7d7c07500e60be41a64f3380e601c47998dc902d23eba45fc8af117d400622f808e9ba707246e94fe3856644023dcc7b904753f7e3b1876704213f7613c830106e53f6e0ec8fd18af6056a7e5c60b03813e561d6842908113e2e0f98f87858208ea7c2c4ed1edf48b444d4e9d80a23a727b6c05723153dae26e841c9ed3037406d87349067011c15e81f5050a1ef4419825e9ecf0adc07c91c89ec345b41214f5d80d607543f44f5b87921da2798c2b9047d3bbe0d883669dd7074c0a9446d8c1211b44804e9d8212022a16ec06f0d3e026c36e81f705ba394e793823a85bb0b74726c25f107221ac39542dd85ba06760ce872a9c93136437783c908e938f603a8245005e03c271ac905119a19fa6a4c0a906fe3522719c51d1c5b1e3c3b44e2980a645e26e7c52107f136ae1eb8d998cc219fa6b7c6110cad14c63aa85310d09202e2fc880a9ac31eb46afc1bd037601640604d5d85fe04f418c4d49835e452c29d4a8180ba0312521d0851b9e10ac8474a339b364064215901a940b1c9435149fda33202124fac8a313e722bc2b549e78c0204dc4cc49d58c1e46e2259c609096527462fc876f12d1272e10c8686936b1d1c1d449b18b9649724d6c9ad1c5a11e471449ad88f611f47a1499f876646724cec3d9043239324c3c1eb12e925fe3b3831492eb4244321496f8da2175a2e4c5c924b9037e01280e101be0e741d2496985ea0e1c720481990322556455853492971c8c3da4947890214f2012c35712de00944a587dd133a35744a3896906fa25544ba87790146027c4da85f1136218642ce8a6292ab17f47a8895492d31de44b48975938e26b24b4c9470b6e17dc7e580a3013e04dc29b89990a2a26c44da85f503d618647c3864292c3182c051809f0be125563b58a32929f17342a6494b804a267c3eec09d01420bb493d46db8f5a0aa2012c35712de00944e586db01c627dc4a581bf120a1f744f941bf813a027c30a8141037d038e04e809f01c51f7645285f9013a027c30581bf14f204d447389f48db71f743b5894f06fe1b6c4fb85fd23fa252e3bc879692871e2c93547dd81460284383870b140a1f744fe46db929e0dfc3bc876b0146271c4f986010c0a1af43d789f50e02167479842178c1a1704101419d91761fa2012c35712de4944012895513ce1b6c4a180a301421f7410b8311033a252c4b4927305ea17dc3b58e40842f085c070802f0486035400e80a11fa225d47ed825112c2361a4bac09f01423da4070802f04860e7c4c3421781c200bc12180a3013a024c050821712ea25fc4e88f151b32401c729806b04a6400439e839f0e8e40348028f9520121314161925a93a30274050824f13a2352468b839f1b5635bc190819b129525fe06a90ac92eb035400e80a1013e3dbc1278d5f12c31b3404546db93ce25541ab896f004a25d44b0827b005e007411586db1287290c4a146db8e16028405187ad0df60384017824306f6035400e82191fbe3f447f189d50db61a0446a8843051e0b641288d8721e61d224bac9e712aa49441ab896f004a) (q (ReplayFast.packedGroup 6 0xfdc2a48ec300ee01c4757cde72116230e18888c31d5d3b0e03b8075206a4a0c8194eaf9ff610e47fc4e8f89ce33fa0fcc1f91a5b01dc0388d3700e63a1c0b48ea68acf19340c041f983f2139c2b38cfe9a5309444c24cff810626124ecc32113b1230e12789848acf07e4218842f00e6159c94680730c9e3a340b48eac8acf01cc0fdceaf1d1d07e60388d3f03f207ec31385ca83f707e40388d3f09ce07ec31383238b7e29f20fdc55700e2109469e856d0aea07ec10b864b0c9e3b0a0fdc0711a7a01d469780731a4e33fc2128067127629f44618d3b1d4212ec1918567063e35040fd86990e7a34c403880751a5e2614369824d0d2a34b20fdc93b03f629ca2b3c071020a34aa191c07300e2349c0e38d2a83f701c454480751a5e01cc6938cff00ce0c7c1918d4105e649f20fcc0711a7e10940fc85cb24e6177469e41f980e201d469780731a4e34cc0338d2b038e05ac69e864f1a763a8425d8427020a1e7c86a84070ac6159c0fc8a8903f6026c04b8d390bd634a2544c07100ea34bc16082b31a821cf469841fb838e1fa48ca92a883f301c469e8d330f3e01d46978cff03e607ec0fc8d2d1196240c34a86830f2a2a22954c151047d07e60fd81f90f81435603880751a5e01cc6938cff00ce24e4534831f21aa0afc19091c90fe221ec00a811f02421044350869d255143560388cff21a90c8e8e4887b082200541db83b50fe20c8c954431f8d3e0b048e4887b082200541db83b50fe20c8c18f92a98f2a1f04481529f9a7a10b469d4ec39a763a842d0d2910f5d139e038863709ca3b0c2e585a109ce34ec69e88c3884a03a406b85132296416c2ef44e78b4218dc2e58ec309ca109403b807109ce37949538de68b4318dc2e58ec300ee01d403885970b7216b42d0929f14ae29a4548926b0f1e41c44f584e71b4208dc4ca44e78b76139a3fac42500e21fd46fa873b1bf91fd62e580710bbe151c0c092a889cf1fd42728ec309ce109403888c325530c446c948c381d2035c289914b25511fd62e584e51d8610940388dc9254e372a323c6610e061a02273cec309ca139c2dd864711861fd40be52ad80ea01c46d3922f1b3d4aae309915092631d8c3ae859089cf109476189310b964a9c27352a9a2a2184c0c05151804e006c873814489cf3b0c498874709ca172c8a884e70b7216b452b44e780ea01c46d38dbf049a139a8a8c42501d2035c8a8493189ca172c03a80711b4a24c46fa85b90b5a4a7c2148a571522376c2a5869f228237e2498c07109ca37dc21285cb245e376c2ef83ad009e151c49880c91b7a44be3a187ae819301cc0388d57038e01d46d281f3049a040c0648ec8926301c404a80971a46359c0f581b112613b2615980670fd246540a48238819301d40388da5056601cc6ab806701921014260823b1bda208c3dd811d0bd6359a761c4e5084a172c0398ec31d9248bc2ef8547225e10ac954818102d23d0a954c5cb0bbe151c91781811f7944be2e585df0a8e44bc03b8fc50b964a9e2ef92a38a8e0602897c18100ee01cc0b48f4a9d93139489784311d921e6c48688c50c8e19042fb818125454a9632f867ea54701cc0b48f569d9344bc2188ec31d9213942e5807506222654950d2a1049e094c81e874720294a867ec8fff04a21d1c7f5512f8b7613942e5807700ea42f481a874720de09444ca8077225e42f294fc5b90b5a16845348a5721e31e2c9354ec389ca10942e580e901ae01dc8788edd0a263b0c2cb85b90b5a168452b8a692517184c1014ec380ea01dc75b8edd0e8e3b0c1288995225f1e6c48688c50c8217dc0c050f189ca1094015801b005210ac21891991dae3ba49458545225e0fe494f8eb321e208aa94fc0751d76093c03985cb132a1e6c48688c521e6191a946d0f31d5544be03a8ebb0b960fbc34a8eb3049e26544be879b0bf644ba945c431084a10ac8cc8ed700ea3aec2e58a931d66093c2734fa99c06071c6ff4f59838e3d62764c4e5084a03a406b80771f523b3c765851308563b248b7c4a103013ea621285cb00e616ec806842b22de177c2a48f2d9e5a05a47d4516f9e6a05a47d85081a11210ac8404a938056006c8b744e7932a2a4c4c044e589ca139c21c84250b9603a407285dd0c6a4a32272c4e7086a10e427284250b9601dc039929f251648bc7dccf3f02d23ee294fc4e7087213940398e61252d4a6634887ae9cc305bc0b48e60a52f01dc0398efd02ca3a9a949c7730f65254e23886f689cf16ec03b84e500e235e403884e500ee01cc6a985cb1bce10942ef84e712a6058c69b495380ee01c46f38547229a07ac0a08952a51f109494945d58a7e1752272c427085e10b427284e7084a172c038928f1bba4a6494b529d8c2a489294cc0711bbe172c28f86070bba155c94c85f30f5e4a6e074802b21194a6603880751b3e17ac6ec83b308ca221c43d91d72282378294bc071084e10bc2168ddd084a177a94ac3b308c94a4e2e585dea51f00ac00d8425251e0fdc8a29152a51f10948a2925d8c0e1eba916d07d228b00ac00d87190d220fe2846c7190e1e11d283ec5450f5d27d63c2851713ea14e2797c017000e390a4e5c70b1395172e94385ca9d4301dc750842f086a3b4a750c07700e2287669b84271a6925be03980711d41172e916879f211a172c4b78a1d085e10d403b80731e5e) (ReplayFast.packedGroup 6 0x1fc201869b0ca6052a34dc619065a10943299272880701dc0388619065a01cc6f28de71aa618e42ad865314b901fe30c832d00ee01cc03f8ec3080610e47a5906d0ab61a6a201c07700e63d3203fc1f90c320cb403a8073098e10c4217903d1eae41d418881d50aca03fc1288fff127201fc0f98fe308063b2234dc251130518ee2129272864701dc191863b1dbe10e476e463b886210bc774432380ee01c494f8d3683f301dc34d81f9086210bc84b41f9a11610e4844414b8c320cb403980711afe37d46ac863d0aca2972064c619065a01dc03980711af2379c31d8d530ab6297200cc42503f2032400c814b064610bc215843110521fd4858864d215d20a60a58323003220a250fc1f7220120a60c08431085610bc2128833215d0c8e0fc80c90032052c03b8073064620a421c816d1e9520a603b8425217a10d450f90a88acf0ae44144323829603240fc80190ace109403b90c3086e10e485590bf064606020a5c019019207e4212807700e2052c5148de71bca10cc50f8dd6945301c42128a291bea109c50f8ddc945301c4212842d0852287c6ed4a25a2ca47da50fc7f5106745143d747f58056006c2a586e98c1e0fda34dc07700e237146e5842d1b91052e06481f90032159c0a54405856607cc144910f015e10143ec91db0475146e1268fe28297109403b80711bf637a421684291bee377c0a583238056006c250854b07ed052e03880771bd237ec21681811bed006606484e70031047e2a4814a80330c8c0fc842500e200ac00d811f003237dc21385391bbd00660fc80c90646047c212864b0032109c28d807500e200ac00d85391b3d052e0a591508a371ebc25d807300e2052c6a88d77038e146c6d682b90e6e4a6c3a18de11bb20b746db451b81ce00a438d870f04e5052e2a492908033032432587af0e32047c191807103f203246e4851b0a92376c1d685c100e6355c03a8da501d2035c033802b0036050418880bf1b26348c02781f3012a00646f685eb08ea359c36a86e90dda04746fc88331b61006604a83ad00ce130423e8a2908ca052c00c46899bda11f4691451b80e21e7c32584250bb61ebc18685750ada4a443b48ddb0d121c645178a2507aa292a08fc32300ee01c46f2832300e201dc6e2879f019237a46bc810500e6354c0e380751b4234040338627143e146c534877323ee241448190d10f6e1ecc15f8321097e1fc48e48013023e04848ed88f90d3608fa28dc071064601dc0398d531b8a1e7c0a8851b13d601c403b83511b89146e038832300ee165c0fc8dc5019237a46bc879f0c4e10942ed85491bae1ddc3ca890321a222bc2b4851b00e201dc03a8da10fea0b043d947f580e201dc0398d53029607e403880771bd2287c08287b3097e1fd250fc07700e2026c04b8de30bd6358a3fac07100ee01cc6a981c700ea36846e2806723920c446c7804f03e61ef2191c0c90fea0c8a4ecc3111ff11fd6215843509ce169e03b80731e9605a47e2432383f20c8c06445398a920fec1fb871d22a1139e328818086471094015802700360c8c2a483fb07ee051438e90e6864701dc0398323085e3ee2191c323080f3d0c0b48fbc8647193c7a381691f8103262738cff09ce172c53e840714e60c8c2cb87750f2a24343fb85a7127607e4212807500e227642ef854702f205f429c8427019206046d240c9884e101420180710d3e1fd40278a1f0e7603246fb4a1f83e6071c0388df90e8e3704081824d1d910326038873b0e7a03246de45398b9629f453987750f2a240c86884250a724ab24ecc4e70b9629f42038a730646165c3ba8795120643442d3807500e2366c29cc69f0f65101e19185cb03f2109491784e703f2169c1918cff00e2101c6e184271b921b0453783d72546291a203c4e703f20c8c67f85cb084a177c2a3840700e21b0453789850622363410c8fb71365101e19185cb03f2139c21285df0a8e1b0494643238b4e139c0fc80e901ca14e4191842f086234a42038a7321e218d403a916f2131101e21280e901ae01d420389d914ba40f493585132296124439d875d0dee40fc3928a76864714e42d384e701d2039403a8071064637ec6d389d914e643c431a49d98b9629f4350869f0ac71e5450f89028a73169c27385cb14fa01d40388a470b662a4c6d385391bba109c1eb8df51aca29ba29cc07509ce172c53e8a470b6601c45498da700e635642d38077079a1e6c4828903114a434429c85150ea2158c52e85910f1e27643db4d658e761b0493d8a729527139c2e58a7d148e16cc2d38425085e34a4549807521a934a6215842f00ea42bc81787471a5235922d3c4e70b9629f403b807500e2169c7478a470b664a3c6f39035215210d485e87471a5241ba747ce8f03f23abc2a385a709ce01dc0388dd725064a3653783d5229a28aa941c5471ec53abe03b80711d5e0c8c6f34eaf8b4e109407480d700ee0c8c8548435217a144c3098e7a8b4f139c0fc807700e2169c27192830a923b0c1918eaea507138c2e58a7d00ee01c452385b325063abc7615283884a48ba8b7c31121ab4a844c245a789ce07e42e58a7d0b4e45bc86a432389ce172c19150d5884a01dc03a8071211240cc6f2922f1185169e21280e901ae00ac00d851307ee152476190d50b4e2974935878f0f16494286ac42501d2035c289802b0036))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4025807300ea351c10f8a4300fe10942d0814b1aae12a425d84e50f3e44bc53e8d4b0566125c038807300ea351c212802b00360fe434a8d45049a261224bc47712760414033920103f207245124405834224f210fc4e7009601fc212814b228a01fc0258497029701cc3fa842b085e3d0a09cc6130aa5012e00c8165009618ec00c8a4300e2058c09c821f0c9e19440a5421f809600640b18a2e829712ac6c041398f3e10942ee8135084a03a406b879f0bbe14742a986130a2628ba025c01902c618ec521801900961e7c212807102ca35f48a288290bbe15140c0404b8032058c02540f583e6146a025c07f085e109431d80190232290c038814b01ea344c3cf84a9225e177c6b8852f080a01c403a8d6d01ae00ac00d83f9018202fc33d869504f6065c6b5804b03e6093410f881f0fda04e224bc4251165052e31d8a43092e15140a54497814a1094015801b07ee4a4453b84970f5d29de21292910056006c1fb84e321f643fa525d0910c91230e04a809b1cad20ce0d081991c7118ee00c816510650c7e31d84250056006c18f88c2906700640b38832863f01dc0398593251618642e5831f0b5a16cc53e483380e200640b18d7e81eb109407a88329487006409a896e92b30e0451248b381ea1eba254c02b003612a4459493d851202aa461d07107ed01fe00c807f118604d494b48c3803205bc03f44e58c6e1392459c54507ed15a63bb856911663f22374c4e512b11a6e3eb80aa8b4303a406b84250a2612940c04539849e3f9a272c63d09c90f560d080f701590c7e52385b914ad03d6015801b0c1a1ba203fc01900e201dc0398d5302c635e200cc07f01ea230c18f8019084a0f52203c1ed23910f5607480d70a261e7c2d085df0bba184c28e855280330c7c20380f5003201dc03a807300e2019c00d8d331b8a366c6a68dc3098e07542b283ad0e761d1c5218db50d3e104444089d91b76346a18fc40701ea01dc038831f1b8a370c2138dc8863f03d42038539118601fc00c8619084a01dc03a807300e2019c3cf85df0bba1a6c0fc8541145e16543c58a4b063e37ac6eb8da11bca132c16081050c7a24ec9418a6f07aa480218fc0f5080e14e403f879f084a1a6c00c861900ee01cc46185dd0bbe15042ca878b149628bc2ab81f90b2e01d403884c70fea0c7c213863d1b3e378434f8a72863f01d403880671b4a340c6fc869f14e62a4449e81ed063d292e07480e7131e1cd2517c07700e228a66bb8d7d084e35e2255c7af0c3212aa4ecc095056603e43f548c380fe006430c80f5080e230c49cc4ab0f5d230e013801b0ca2183430881450a711fd603980711aa2169e2138d568a7301c47508d3a89571eb43a08656880f01fc212807700ea101c25584350a72406c75b90330f3e1a6c0c0453980fe14e42d387f5105319443d747f58b4e101c03f84250fea20a403b85a11d4d20a620380771f551fd62d38425080e01fc806807700e616840b48e868b4f12ac21a84070b4d1a6e013801b0a8e051430885de8a7312ac21a840700ee1a6c3fa853903e61d044ec47f580ee1d0476e469b895610d407a80770e82420229cc4ab086a101c03b87430e8241b412885388b370a24057453981ce035c03b801b00521d0438787190e361cdc94d8273018242d486090531cee1b747e144ab81ea101c03b80731f71101e2558083085e10ac00c80f500e6101c7a18ed70aca14e44c144078956141c20344ab885e10ac07a807f084a01cc255859b0d3605a42d08f428d373ef42d0c79f254d166e8cc8ed6895701cc7964407885e10ac07a807f084a01cc25584068a73006403f8619004e006c2e08d6f028912ae07480d709ce144a07ac07f084a006c01580f5023f0fe4348907d07ed03d6212807f023e03d20fcc07300e2072c0ea8d4281eb07e407a43ef82d2380a0fcc60f0297109441940f587de07e4212801900e603d42b291991d1503d61f7801903f2131c0a5842500fe01cc29c91991d16075407a8e170952101625587ae81eb10948cc847701ea3b1c3a187af0a8a43fa07ac0f5007a01d475d8067003600a412882b3080a443c759827b0d2a08aa29cc071098e01cc69d8d270b36124425181d51a72343c03880751a5e019c39d87471a8234c48eb887b1ecd0fbe00c81f9098e052c03f8425085e14e41f785a10c6e43fa2d0c0710b362a240398d2703aa11dc033920101f6343c2548f628b37025404d8d0f093634e229cc07f084a00ac00d922d07f507e6696807f084a00ac00d85388297052c0c0807f00ee01c40fc85491a663b2c2178ece83f310942d0814b884a00ac00d807f0a8a18241fb40c98ece1d842ca407f80fe109401580270036032430786110c1a0fdc0a5814503f10c8e3bb87948297009c00d814500ee01c40a58d37086e3b4a0a5c431085234d2064c0c900fe006430c832d084a03a406b85130942052c93981f980ee01c469e8edf08563b620a5c07f0f5a109406480e901ae4aac28940c980fe006430c832d00ee07e4191840302960324761859b217a3f1c31e88c28b37109403b80730b3610dc21c90a71e96152c2ad8a4482971864201832d084a01c40a5859b086210b42ac8429148a152c6ed414b8c320cb403a8073029610bc81e8f57062215947ff824f1305100e013801b0c2218340a2407f8032186489781810646) (ReplayFast.packedGroup 6 0x186472252c392061e5a956c20125594b0639187489eef199c7bb52bf98da17ec63e52bd8ef21dd460c52bb8b6216d4647486790ce0e322d6cc270b5a301295ccc150b662ffa95bc4d70c693e762fc8f9ca56b0c241b8437586e60dd40508308a56716945ee52b1813e02841ba52af8b5616fc6424309860e0c2401c52ad858a09ca955c3bb08e92a3e3328725151e449a954d2a90e0a1c1c5e352a997e21c3466052a78c3a168c2b152a380720c1c49e511d94ea0e3c88e529f8c3a45a294dc5fd0bf62bea7e4c51d1f9102f602c80bca52f05642ca41a983d606a27e4c5c51f914a463c686730ed14a3e1bb8373059e09ca946c71920b54a2e3b28370a50743843ca527b8c0e147c2a69071077601841fc52738bfa25aa513c76b144d49ae3c58768a45b48b457e85fb162d48b630185fd196947f68fe85fb0bfa2bda907c603154d47f665786031621478e303851f00c6017c2a951c1999a2f2c6b38b709ecf3d9c13942838e060a0c5134f4d8e363d328cfc703219236628cec70b11d546666cc895592aa234a7b3c66d1ecd464e38483d92149462e392877b0f6545c61ec8fce850719843cd8905119a238434082830ead45be10c90e2a20b183c882516581ea381a837d06f11a5454630e87b2a297197c3ba90e2a25b1e341a650a58ede429288ec7ed1b61443e2838656a20b141c32948ad82a222b43fc8176a1ff1e2c20b858aa1f71dd43cb50d580b603126f4c60b1bd13d6e1e38f5aa17f1c0c85f50c786020e3c1b950c3a1861c2c3848bc4a1872fa43868cb8a17f1c1c3828bc095eb1eac0548811035d224e054891711261232579caf5217e2bcc2fd8afea17f17f43018c9c95eb17fc2fc860115e942d602d80bea1572c1c3018ca4a12f13343295091899a195a845c7050e0632ea844c10d017d420e18f9081a1c21e6a837c8ab0a79414e1e48678a09b05fc244503f899a11d2800c70902953fb630e89749fcf0f0426a84749fb744143404fd5919e3a2a760cec10c853f3647188cf1b31288e00c8a229443006451045058a0a03c23abc7030ead3f263c3858a9f8f22ac4694f579eae24a27e2c7630eba162a7e1c5010ca5229e45385369f833fb40d74fbd80720c247dcc5290ed13eae86891ee9f43420c6e54f9d8b5e14f27c3d12d0f353e168b287948dcf199439286e69ecf080434b4f6591ca24ac3da4f57920e47da7a6c2ed0e913d1e4758f529e63111422c85929e5f19847744f038b5a16bc6494ee98ee6438a4a8c01912a1284600c8a109da71db47694edf846e483276ec381074d3b4e3818661209939860ba8e609a9318046a44ecf82023e1216ec2b105b9298e3bf8a628e73018c39c4ecb839e467a764c1cf23c5101608184049d8f02547b34ec3820e0b9248fc101123d247607f891c9a231c0c68846518e2a19422cdc0470b35276603689d89d6f07440c34dab8e0636aa759c04122e13abe26491929ceb03ec73a4e318a2e38c26f8c0451be1097615d825c922704144894ea182064702488c4c512212426260890891f701bc47d494f8c1a253a6f5c60b1bd537063038dc09aab08246aa4a4580c6291240fc4b9103d0f5602283d49d1f05bc8fe4e8b8e06431a72bc12b1fb5239e2fc88e69c8b182c7e6473f82561cfa71cc10f223938d608788f48f331dac3cc4df38e223e8231dc6ab0c75127e02c8df285371bb424f829b1bef378c6fb80c09bf311d428f83bb0aa537de010802304e603bc23a4ded8d3e1ee26f5c18f0be137a60c785ef0ece0dda6f1c0db01ba09cc01b84749bc30b440784ddf89b615cc74447c78f8e433a6e2c5cd0ca537060c78a2e9b7707fc1214db186020d226d6c5c30a9935de2e6851f0d9d359e10c870b12c9359616382489ac70864385882d84ae2594466882c9aab0cbc1234d4183fe091a69cc8c70022102269bd20f010934d63b3834c9a5f0bec1b94d2d875a10323dccf2f0f7134a60fb8f309a230f648634833906639147b24d038c1a153a680c377052a449267fc3d907ae2d4a549ccdd07b232fa544c1091aa929de02990f494bb2adc55e83d91571291614a8695148708041154a2f8a3e17ba49ec769077a24ee33980388ac71dcc2b148b3877244e240fc3af08f211923fec37707391fd63578f6a8fdb081c3fe45399faa094429c46e98c223eda19fc0a300e60d1419f916d0ed20f2401c465184d20a9a31dc75d0ec645b416382448c2710cc240804901f612ec1d686131f2a21e443d887111360f742d884ec8c2710cc240804901f6167c2d283dd1f3a13b22d0c097023a07348ce451b8b3e16942d58cd289cb0eb425d848100920d3c88787d9029e21ec20444ab821e4002254c08f22f2037424bc02308350c7e384867e82971dd432f8e350f2d047e08f8a470b46291208fc5af0b3a297203fc70921c5012e34f8f868033047c025807f003201cc0a58431043f05bc781414b80e601c409a84251ab210a46a8914511660c7a08fc07300e2012c03f821f092e350c21280e901ae00ac00d84a90a26047c0a544a9885610bc25480731e0201cc2508efa8953060421780731e01125e00c816f043e012c03f8019026a109407480d700e601c4015801b092e34440d084a90a26052c6ab83f70dd215140e044a98032012c0398071092e34440d0821f026a12a4374918b1aad12a630b81c0892f)) (q (ReplayFast.packedGroup 6 0x2fa4d9d2e314e6006450c86cd14de197c3ba89b30e1645ba9c9c07300ee149482f53918ed2150418c52e380321b1c50c51d78f1a3eba7a4c351068d101638a8f48823f155c08f8a570b3229f2022c04508093b0e15b8ec2a13b1c3c84e46df8e061b7a862c60b21893ff638192e29b331c0c6cc459b8e3a3ff207cc0f90b3537c607b8df0a39f18148e751b78c1646da272c6071cf512c603584e4829301ac0a444af89621eb425751c38d3e475c8e1823ca2331a7c88c804aa33b1db48ce48418c8221043db512b80c244ac0a2538f919a1a1a9c6c2ff06294e2e1098686a71305542c8935d0b1d4e1e0aa834ca70b130c94a53838212030295fc16f02c6352a7c2c7731f0916e695f85f90bfe31c22d6c5b90b593ece1f98fb2a59b1e3c966538185560ab41738278a6ff39046764fe584523f929bec2f91efd4ace2de8c9c851f096c14751cf8c4e1222741d2b317c934ce7418d73239e34ca858c3e50a42154a84ec72d0df13ee63c58fb8a087027c05083769fc33f8466985fb19493f862fc85ff1969399e858909c9cbf078c1b94e519ca2410c73382851fd53946728827d0512397a728ce5105023f82716d3371c594dee2688634a6f3186424450b1a1621ec485951b7831a46da716c5251c594dde1628270a6eb096c1b0537380ae45e2969c0d925a54dc60ec815aa6df05a479a4e75809239d29a4c20104ed41ce17d8314a07340e46f7825120e516ce9a48c390b66313a9a4c5af2691087e10f8ead1a7a05a4746536d85da0ab29b5c717211d087e9b4821f1ab14da60b181651afd4d9e7df8ddd1db305bc76c5365838a46c29b1cf690e914d0e17682a7074e4b461678278a5730d341a481df02b516e695c85b9269d41769ad934325a1372e6e5905d04a240827c2c77d1f094d861698244a56f4adc2f9535f85ae1cd29aec4db08394d6e17c8e2ca6b30dec8f55137a26e0d1a9abc5df0b2536f66de9067085641b296cc60b0a5a063496c9355a58e17ca96cc60b25b217bc23a818d22114d4e0c585eea6a32d544058b58a69f2fec5ff85af18093f96874933f1fc94d363c693370ed14d2e99f87689fcb04ec18a4db58e1a0a4a6c5cdb51b163f947e952af8b7a4aba9a4c5b918694d1e1a69345825e1da29a1c78f1f714d0609d8038a67f0bf417f80389f670f947d94a518ee61e6c1c08a50a66f0c0c99b511180ba444299ec3310ed14cee076841ca67315f42b88768a653149496c4db5a65236d299bc30500714cd6268851292f300644bc533385aa091296ac5b70b7a31f27d9c14126613cde6e68fb31e6d4aee95d92d519a54cc66ae831905fa00e2994c253049a366a990c14106354c7630c8f568b5b16b460d52dd8b624b726dad00f1fca36d2093c12702521da2985c77326514b6630585eca59704b42c84ec983ee3b22949cb83046e33d28dbc52d0bdd3d5e7ab9292a0830e448205199803600ac038807707fa11827a1c773233d33262db8cc88b6b3d0c2da859f19112f262db85ab179133262d58cc89e87332c2d48c829e7f2f4c2cf8bdc9aa33d0c6a8842f1e7d44ee2c891b70b15268600c89a0a18b063c2f94f858ef633aa6fbc4ff0a22431236fc6610dbd229e45382fb2615229e45387731ac2453c17d8611031e0dcc1bb81bd070237dc6f586191f09229e17d88a6a2530f649904f0f826a4c72453cd611e1e229a788c6110b8e4162787c6271c893c36313865289e348242784ec5a2523fda453cec51ac24cb485f92cb0c22063c1b9928f06ee06ec86381bd0702008412c8135014a37dc6f585f30c3214547868537114e228c6768c31115e1df489d4f0d8f5217fc5e38c1116da456c10c8927107a0a42762d32d2596063c6528bd319963584308912506e64a3c1bb81bb218e06f41c98021006e306c7628df721720ff40a88b7704323c3478884791e1d229e6b08611031e229c39292d90cb6176c3638a9323314cbe3be91f30f654cb638c932ba64e3582994c77d0efe3082993c6110f5d4c961ab83a4a647221444c532187ae31e298fc6150a9d33862d58ce0a63b02940e0531ba2860ea298cc78b0ed224ee338893aa62f063c1b953158b6e2f2a989c779261d4c4603183f9006e08aa8f9d1f30ad54c3e330870322dd4c363b98f84a103420434049dba3de276c49449f393e6240a985c1410632063c89253098aa60f3434349578e06255a983c5c304054c16031922aa6070b64147530187b241bc6884d6185f6358297fc70b0e062fc26b0c18f1a5e0ddc8a78d60a5fb482427652fb90da1f52453c2fb224a0ddc18c8259026a229a97cd25f0f353f367e692e2a5ef041c15b9186a1c31c2c3818bd092af1e5487089569f8f3f1c68852f58fce22e431252f3914a2662978c1630ad54bbe30c91d0a5db1714101486190c21eda965c2fb06ae4b2c18a81b325d71ebc974c74307514b9e32f88f8914f229c97152e58efe47427b2cf6525c7198437052e18ff22322282c2370d4513de27b8504a18714ec7e38d98a17f42fc86152df87b24662965c2fb06ae4b2a96ec5bb0b4a31ea96dc61914494b6685c81bca5af16d42cf8c849bc7037431a4d618c16063c1c987af1ac203746f192751bd54b562dd8c82a5a703b428952d18a4e43a245fc8bf0c814b3e0b18642a59b149c3b452cba24a0c4a964c35322c14b1e26b8474a58b) (q (ReplayFast.packedGroup 6 0x4b1c2f580351c02073c0e68e0f1bfe0d040ac449987560eb49638e110c1212621dbc2b709764b1c2f585e70daa380439c81cf039a38147078dff076e381c34f824d1ca50ede1a0945684ff0ecc70a83ad1c2200441d582b7020e12ec03787eb0fd248c4450886b243611dc279827f0e561a6434f8e07076e386c2f387391c0a3bcc9258e08876f244c701427f8bf60ecc1d683b70022041c25d806f1a0a1c14246888b1122237c47e86e504fe46c28f3c1df02be05642bb801f1c3210b42188e1723ce343aa2bce03038a1cfc7004e39a86e112c709881d1c22043c04c82c100da1a7c26483ad1c06383471c8e0f011e109422e840b1b52385aa2ac58528a71ec470d527d8d3e0eb426484108d5b1ab493e52d5887e1fd2857d2d51bba10bc85752d5884e10ac6fa52bba57616fc96a5451862645849dbc05f028915e62db85bd199915be2bc856f0ed14c562bf858322d93ec67d88d7302da3be2785c65f0d4905ce0b6817302ea39fa712cf0b050a09f47124f0b9c3e0a047854f3f9e7e4c529a9c5890ed1415699b90549e5b182c9a94dc39e5a370a76bd09f1dad3b869db8ee108fa385a9dbc48108f238527b7c1011ede4edaa27c6bf0da551365498cf8a89712ec31f842d09e5512603183fca88f11e49db86dd288b22644428466a76f11e49db5443a41213baa20cf991e2e05a46cd543f86ee076c1b8543d821a129499a543b8eca1bc43fe413182620652a1cc709175550de087808ea86b14942ca54338c02180c65054318dba1ed2a17c51d24d53a6628b859d0a6d20ce4198e98a85b173482c542b87d636b26c4c5cd1a05267e260899e9a33361c06f4d179a2e362468a827d1a31362614082851b1150a631a86050be5509e2a483faa31321ec2054da991024faa6c3c0a1013e462268bcd171b0e0a246d454258a4a17d2a11c7050c0623aa74bc0350a563a5c941d2bf0bd936669418d9886eb0dd413392b486eb00e40c9837495b317ec3018ad8a84309a4328941f8556042c05f541da21641cc02f940aa8370dfc2fe88eaa8330f646cc5121a2420ea2786c5c71e1923763e488dca82f063c863541584d229d233fd1970cfd21be43b886e9e07322c7818c7ea82716f46675411909e23fa299c04d0a654616083918490cf0afc19088670479503e3bf838706fa248aa06c7150cde1be2a05c26904de08aa282c7830a094b2e965913aa813086432354078ae61142147c37b051d50167e78f90a39700848e5540380b20312a00c83722f64ffe17e8312a7fb10d48344deb88e237aa9fdc3870ef23cf448791f69cbf077472f4f3d846e3cf29fcc0ff0206041c6be53f78c7a07ba8f9c77d23e61eda9c1c5170efa47bc30e859923e501460289382a7eb01842a653f3870e0bd41b0509d8cde427210ec823103608729f8c125025217ba9f7c6150aa536b628e8daca4ab141c92a4daf8e5a36ba9f6cceb0b3e33726f6c4c91bd94fae0e481050fd54fa61688278a7cf133c210536f8ede18044754ead8046022a74cce191d32066c75651199c22381c70984c903e60eb42149118a4530c441d44f1d84a23c72789d22902ea4dba6a5cd4b02ea05a47954d4ba7ce352a6a2cd4502ea3c4a9f3c16b1b7d35166ca816b1a893c967958d4b08623c929f2c03107f109c69108270a7c7081c92953e1a4421f8a459c6ab0ed10e366d08dd1057e0c841c6443b887622ca9efc7790eee2ff2955c4cd25554f7638d8719177202a463c53d7803e4f5a1b1c2f506c54f6e9218ef0a57f07740ca4e8183c2057a698ce81257e34c28c2c2b7230a3b0a9ecccad02a230429ebc03507f14f560b18e0ca7a70264158918784fa461a43ac8750fbd4f4610382cd04854dc6095937099ab33bc66a85af19f14f3e26a83c108454f3693693cb85f20d4402f8314a7933ac420593c78022005c8804fa5885a3e929e2c3bb258d4f0e26584bf0c814e663889398a7831c6c15353bf88e23a5a9dec12302b94eee16a8248a773077c0af50978c52425c2f653b7897213ba4edc5a313b5428630090a0a5f3145c2ce92f8a76b05048b053b38ece1d842c753b1828241c298acbd30b622f9279fc5bd26292f265e48f3ea75f1c8c7a653ad8a5216429d5c35122c14ea61be88eaa74f1dac1be86031e8d4e961a89236a7470bb41d347c58efe1f148ad53a199f61c24660539f820e13ba3f2c0690fc94e7635b91f0a73712ec2ae8f949f4f028416680f084eb13041d98408841f09d4138820f0ded14ce1d684290a660f72740c16f02d23a027d1cfa71f46159477b53998cd21be2517c607145d3c4e0b48f129e0b03fc0424d5b8cde10120fdc0731ab607ec0b2816f1e094e5e3be87c523dd4e568ca823ea5c717ec475525f80322852928c6f308e945be7db8d608233048408c85369e7b0bd41934f3991f221441954f198032367630e8a1494fb01dc03a80731e7a3c6434f8f3894e717e42d78ec094df01d403987650eba0d3250cc8d70d4926ce229855282f70404082817a930b26144d98a7d00321b4450c4a478a2e497c3ca4a2b9b3a05a478c49b393664b8c539801914321b34537865f0eea0bb451587230f2e4924485838111b60e8c351835124a128ae4d9801914323d34281801914321b345378a2b0e1226cc38d92e314e6197c3ba80d70036052c87183d90426291c3d7936d0c2a) (ReplayFast.packedGroup 6 0x343a0e1c1c329a2385ca618e1301da10d470891f10d5e52e470e41c3a9a2385c0e184bd1c3607846ff8e032942534470b81c30972385425e8e1b2986384c24b8e190892501a24bd4d11c2e070c25e8e1b03c253546ff41c3a9a2385c9188ead1c0652cc68784971c1e077c6ff94dd29a2385c91894c31c2643dc70381c301b205ac70c844924ce50dc70280f51c15125ea688e1724623ab4a598d0f29ba380c87b8e0700da070c15f84971bfe07848768e1a892f43dc70394d11c2e48c415f94c31c261fcc2ab849729615376a688e172462530c70990f71c0e03b404d8097018e385470083c103b2076c0ee8dff1c1e386c3f985570ab6106c2248e18a967380ca5980971c020764a6354d79142244aa59d0f71c0e52e470e94d7056652caa6bd4b91c3a534470b92311d5a43dc70381c3247e0944a5954c98e7a3872918c1051c053ab634c94c31c2648c4687844b2986384c07680d91d5a1072918c6992986384ca688e1721ee381c03681c301da5324a6b841d10760ee470a809b213e48c2a64d0f71c0e0afca6454d7a9ae52f2a6dd1f11c21535ea6184471c25530ea688e1721ee381c03681c3298637fc0ef81d903c2383c7008e1b1c060afc04b810529a6343c21790eca9a7535ca6954d9884e3de2a6bd4d11c2e530c6ff81d91c02025c0e190f71c0e01b4701810503be383c15f81e11c36109487654d582d6380aa68d4d11a1e1174a69c0d9011d5326a648e0ea9a352e4a67c73b1c39533607f94cb8e8e382aa64c1df2983531c70154678206380a87bd0f728c2519a87bd0f7298237fa199c3331c1d52fe35b8244a1ef43dc70e94b91a1d43dea5f80d9004243dc7018d0f298f05a46ff54c59c12381470582a504fa2c9224bc0ed01b2112424b808aa9870fbca60ce0301b205ac047845f1c3152fe0759252a97b3864a5dc1751c0552e670181691bfe077c70781e128a5529e26484cb097e13147098e1b1c2e38542219406a8f71594207546781d6519c12151198e8e385a080c1010fc918ee87b8d0e868b1374211416183be05821a0c63b09760b1c080842f068251ec0209118868301bc3e691d910ee102c34c924b048a0924704820906820d143b48e0f28fa075c0e78e1b0bd23802a3dc42f020212ec03782c724fe4dc4700809728f61a64358840b1c3a21eca5383411c1e0b0c0e791c8a94f090c019815ca8f70b1c920824928f6381288cce051c1a0cdc8bd4f9589720ebc23344579c060414200842508be115c70c8e112232512c027c04f075a041425d806f1136228443d939b1f2a102c6ff85570ab21a6470d924b03c2382404c81f5057a1ef43f58117294e0582a5bc021048952d63d88e0ea9671cf470554b182d63862a57c35d030d52b670e84170f62386c2b994ac8fe7074c0358321001a47243f891db002608fa006c00d001e1fca7f1c09903ee03d47f18e0504a2499c68754ad8c4e41c470c86c5257552ae0458d0ea9530a9413e8253164d529e0e381c9294b37fc1a08e0ea9470ac413e82e0a68b04b49a254a182d2343aa4fc10f07df0fbc687549d82d2526e0ac8dfea933155c2b29468a92f072c70154958b0a386aa49c4451c2d52460f186f32851523e2f58e14a91b1b5413c548b80aa381412694371c155226225808ea90f112c35b8ee50839521600e80a301aa3854045845d1c2e112ca388e12a90701c408780f0a90310bc2188e170c9e3862a3fce0106b20652a3ec09905764722923c2b30572382c9238e08a8f7093c70683371c0d3eb61de8faca8f3074c70683371bfd51c6a379470a8e7070c0e381c51bfe38042bb812b02b551c6082806f0972026ca398e0b27c651c444d91c90396071c0e28e1b1bfe3804095944b28ef485c70c5473a8e6386c40e909f1c22043c08284b9095643dc70c801f1f4a226c43d82752736155c6ff947583c2056aa39c81d213e041425c863d09da226c43d82750ab212ac70c547190f609d42ab9471038e07146ff93711c0151c69f1806f013612e40829213110a231c44b9471020a512c70c54719eda207c70851659dc61a6435b9164a7c70abc15882b3056e382470393e31c3951be2138e1100ae10948bc4107856612ec037810701ba137c26c8e1b1c2a026c70181cb0c7a231c44b946f084e2004708546f897613b4400909ea8db382c1298107056e492c170827d1c1109fe13f84f2a8d70e7c706546982c237faa33c1ff04120c62a32c0712476490c7038e391c11518e30a848aa4ff04040425205820e13ca476c27d24fd220e3728e0703fe041c441889711da21ec45d84c900de10bc279827f0d32492c8fd8e0905a6481470781d31bfe091ca30c3371c1909fe21784c911e648d4207827f1c2a187c1db8e1aa50b1b741588ef304fa4a12726c2bd1c99517e14a831886670ccc706409187660ebc7098e110882024250fc099143d517612682511c0a343c125c6e50496385a372c69f0992041ca2d8d0f23c23864701944b085a226c43d840b081e0ecc13f85591c2a1b9470d545b820e0b041289459885e37b2955c4912555394e2488e1093fb1b54395488b8e5611dc36a84748933075c0e784991c351ce6001800f13f91b960e284998bd638021dbc4bb093223b4441887b112e102c9cf83ab002e0eb423b83b71c2112660e182b709761cac36a8499081621ec44d939f08ee)))) (q (q (ReplayFast.packedGroup 6 0x222436a8df3096e00d400f846b08d20ecc1d784771c26384421f83f8847f12dc08b803309ba137c26c8e131c36385475b83b30665073e0658e0700da04ac7008097025a031c08b80330702073c11f833b09a646ac3ff84b709ba137c26c87eb1c26386c70a88891d6e0ecc1ae826308d51ffe11f812f025a1ab40168027038603c426991ab047e0cec0958e01039e0e040658e07025e04b408b80350066212c7248e151a021ffca578e089c9300d411f8e49106a384c19d812b1c02025c06381cf0196381c036812d025e00b401381c301e2212c3f5888907661cd436a846a9c9308fc19d812b1c02025c06381cf0196381c0368035025a04bc0168027038603c442587eb1112134c8d58381022e00cc70d8e491c2a3adc1ae8e090ffe1bc436a876908d60ecc7098589068939267008d0108ea18242f74d0180da1b543798ec91c11212e4258e1b098e130c7098e1511670d1498a93529097070c41a8e130976385c42584c11c29212e28485111c921da42c38634906b16141a244d3847e0cec0958e01039e032c703806d012e04bc09680c7006a1f9c2698e1b106a12ec25c8e131c2a161435c93ce906b00d4096812f047e04ac70081cf012e031c0658e0700da0cec3f3802d004e070c25b80f109a6386c4258e1724ae044470591cd1a1d134e25e84c71c261ae4a498f6a8677009c01681c301e648c407884d31c2d08fe013802d0386387411f80f3246203c470b84d128a5098e36a87ff1c1108fe70e812b1c02073c0658e0700da025c063826309ee472443d823f0aae5154709869f24fa3abc2088e11084a005c88093730106343a11fd45309ee00d49038e131c1a3a040658e070d3e01b40958e01012e031c0e787e9232a0e04097812d003e00cc18e833b1a5208fc49287691c1207cca2e8fdd1c0a382c334940b21a513de096812b099613242628e1b1c26385489193ce84c7070c131878b0f1a057a131ce1d025638040e783810196381c0368097025e04b4063811700661da433787ff1c1207dc1ae883504c61b7470a84f711661f9a27bc12d025600d4013802d038612dc26584bf099211d470d8e171c2613dc8919138906b045c41a88b3a356061a3ffc37304f1032ea3080ca866711ac1ac948c8487070c0af878b1165032e0198242818f031c15780330486031c0658e1d05860cca066c42f28de343a065c0c7055e00cc92940c7855e009c01680330386381c15982b91c16382406380cb1ee609ca065ce070572382415f8e0f01960dbc01a802d004e007c18480c70582387401986f1019a386c06885291f7a161c09940d18a5a5242066ce07057238241608e1d0de6385436a82bf1c1e032c1b78e0106b20acc70581c3005a0abc06394831a1e009c70192471c2e034406681170c7a3adc4028889117a11ac23486250766427c2ab8e131d120bae0ba8e188197381c1598e0b038600b415780c7057e383c01380f10572382401982eb0fc5031e70382b91c120acc70582bf1c1e0b0470e82af0066070c063839d04f20c14701839f0de24d1c1a193d51bfd031e1608e1d09b2385426e8e130766137c70d8027248e385c15c8e090566382c15f8e0f01a2032c0638117006a007c016835906120dbc7008eb70ffe2014444846b103e1b547088d011c0a07cc3de8041103a343a923c2c11c3a070c2699246a88b488c75b531589b21bbc8c151c783ae515c19a8e0e991b070c0ad441580d201dc31c8597097a48c40e188c7112e471c84980a30782135497a8557084610540af86a9003e14b49a6441580d218e491881c325ea156c105c15b1bfd0826a2293151c360824105856f1c32081c01b8021082a10742258d0f0a4a45b42c49092882b387470480dd09aa105470a86ff0dba52ac31c84390d7a3232a22c03708464f3c1a2841f096e136c70a8e1d1c3651cc70382071c121b74223844b087e38646878e11213e18e41d79445122951ce26d8e1b096e51ca876c1cb21d951ce2128447089610fc70c8d0f1c22427c31c83af008624547678899049e2214702846704021b7470453d3888a44e297bce070d62492a933c4bf058647228c4ce0f0392380a782c4c90d3e102a1a0c2511e09013e709842506821a6434f8e0708be490470c8e05009e244a1a0ce13075a12ec212840b10f6226c489433f9c22384c1d684bb00de028c21292310386135c39e8e1d1c060cfc038810f290648ec92182c91c0e3824707869f03924624a3e433f8146135c39e8e1d1c06384c708842509c6070c687846106821a6434f8e0724820b1c91d80651aca0914019949f0bce0cfc6ff4341875a12ec037840b02d222047068dff0aee0d0474093711c0e0cd470082c11c1e025c9f551c7a462138c70a8ee1097213b28c3c4dd03860b2ca41801d1c690786918806d1c06117c7b68e1103c2109c70d897b21d9459621391c683c3380ca388e1509ae028c0e181e11c16043c91d873d1c0e1a7c70e41e18d3207848f08e05049a381c047917901b652da0f0ce0328e607849f186991c0651c470a84bb246201bc038916521ee38248c38e1d0d3e492c70351878de63da28b2c4d7014612ec918806f038603c48b28e070d3e387416893d31c1145960e18fa705aa382470e809904fa4bda87bc099230d3ab62768899110a207a24bce03020651cc8b281e1a3c238120e1c1c329a6) (ReplayFast.packedGroup 6 0x380c0b5911f1c3104ae37993e881eb1a7ca2e80d19d624f1c20840cb897e1abc70e40c780965302045c08b0109024612883410117001c11c40898ae6424a025c0c7022e00d4095812d025e380404b80890122012c70e82cb05ae0b4416a8e0b1c1e3824703946706ba01b404580cb1c2620d470d88b31c2a3adc26191a0819702240258e1d05aa381c06582d11c12007c06d82cb1c16034479d831d0386057c044804b1c3a0b5470382d11c1207dc063801f01b60b2c70580d100da04ac70082d71c1e0d74a33812d06f2024404b812f022e00cca628187100646ac90d87e704ba131c13d8e1b0456161c73e40d184a218ea065c089009638740958e0105ae383c1688e0906ba024408b80cb1045022e0258e1d025e04b4356404b812202240958e01012e04bc09680c70116382c16380d1009603d48868e1281eb381c03684c9242648c488c404b81a2208c044808b1c160b1c703806d025638041628e0903ee024404b80c709ee484c07a8e13009638e40408d0e81eb02240458e0b02560b24707812d01de00d4211912328a503460958e010112022c70582c91c1e0b14704835d0122045c065d1a5030d022e0458e071c1a04b40978033066e090c123408b8112036c00f808b04a2517468788f51c25022ea338091011203bc0958e01012e031c01a808b1c36132c0658d0f01a2384c07a86990896107207ace0300da519c3f4884d143e38241678ea11c1d0346a33869f01ea092c70240cb812201b40958e01012e031c8e4887b0fd246540e180cb1c261a7c0258925002e0c74208855702bd032e048812b1c02025c063808901de04bc09680350196109449040cba47e1f9434c804329b5022e01a808b097e132470b8e130b0a4f4a045c06d28ce0244044812b1c02025c097812d018e00d43f4884d232a022c7078ea11c05022e07782cf1c1207dc025808b1c250246095833b1c01022e2c2910d0845022670182631c26022c70e802d004e070c04480f1006a024426584bf1c36385c2c2850f227102460958e01038a025c063802d004e070c04480f101e6032c703806d0fd622841318e1301a23854096803501221a649e7841d224610942228e1b1226385a048c0cb1c0e01b40958e01012e031c01680270386022407880f30fce46ac04881cf1c1e045c11f892484c7022c70e8091005a009c0e1808901e203cc0e78e0f0196381c036812b1c02025c06381170d3e132470181c50fce24948d5823f863a488c0c340d181163874262802d004e070c04480f101e6073c70780cb1c0e01b40958e01012e04b4063811701a2384c11f815522460e7470d835903a2468475b423f81a2384c0458e1d098a118c048802d004e070c04480f101e6073c70780cb1c0e04ac700812f018e045c01a84230d32098ca148e1a81a3022c70e80cb1c0e1a7c199408b812200b401381c3011203c40e78e0f0196381c095812f025a00d41ad835f1c2a1334045884b0ed21bc4a1d8e09063a055479d8823110a08fa045c089038604ac09681cf1c1e0d6c048802d004e03c40798e01018e045c1a1808b073a0d648a18e0b05ca211c8d28eb71c36161c06844cd838604ac096812f039e383c1ad835f1c2a1a6435c83331c250d7e37786f301161da21adc089039e383c097812d0d5a4d7a199c091005a009c0e1808901e203cc0e78e0f0196381c0958e01018e045c26082631c360ccc19dc1c51c050cce04b892527920c748f3426380da025c0e889250fce0c748d59444847f1b54337846b068a0ecc70940918112073c70780cb1c0e04bc09680350122384c490844b099902460e78e0f0196381c04883331c3902460658e07011204bc09686ad0122382439a873d0e761bcc7058e171c2a094468794711c050246095812d039e383c12c81c30ffa0cd4706408b86861ff2044c1cf1c1e032c703806d0256380404b80c7022e007c0168d0501ba12dc044823f1c12098c0488e130666387404684df09b2385c70d8e1503a203341d987e723921fac8d5887b11123adc0c1808b04ea11ac232835b06be1a74350833a86675174199409184c6032c7038089047e382425b80dd039e383c036812b1c02025c06384db09aa137470d8e151c3a07443f5888912220244266cd0f04a20cce706839f1c15098e095812f04c6384c26d84d50be9098e1318e170196381c044823f1c1207dc25b806d0256380404b80c7022e34141998e1d09be136470d8e1503a203341d987e723921fac88091ab10f6222434e86a11d6e060c13a846b08ca0d6c1af833b8abe1b64872433383ee12dc0958e01018e007c025869f1056287c44081d10116386c1d984d71c29098e044823f1c1212dc06e81cf1c1e032c703812b1c02031c01684cf011a13447098e1d1c361a7c0e88a1e811348c470b8089299a343a044d2311c2e380c08180891c1508fe0e78e0f047e383419a9456847f12dc0658e0700da04ac7008097025a031c00f87e70fd247243f591ab232a22ec43d8889047e387413184d5099a384c70b869f0116005c025945d1c1627f4019945f04e5022e25b80dd081623cc04542638256380404b80c7096e032c703806d0fce46ac3f58889047e38748e4887b01ba045c00f80331c2a098c13c83591d6e386c26d84d11c26385c34f83b3246a102c045cd0f084a022a131ce15096e025c063806d0fd6)) (q (ReplayFast.packedGroup 6 0x22e70594c91c16022c1048e090572532c70b9231001a343c0348333013247248ed8d29063a08fc0f780770096070c0ce8e15014603c4164833f9c1e0c84a4d419d9c16022c1048e090572532c70b9231001a343c034819d06673834705839f231108fe1048e09057200346878e0d2996385c9188e0b03de022c03484b709b6135426e8e1b1c2a38740ce91c703aa37fa0cec6dd01320672104c00d1a1e0824706824f1c0a532c70b92311c1607bc03b80690386490c52284db09aa13741cf8e111c36385470e8e031c1e10d404d82c124310826a658e172462382c0f780770116070c706823f2486082425b84db09aa13747028e1b1c2a38740f9809b1f160b048ca833f220108fe70694cb1c2e48c470581ef00ee022c0068d0f00d2070c70480990572159c8ed9195066608fc07884b709b61fa470d833fa38e3d746ff423f9c12028c4c8823f1c290cce704809924620034687806905960b2470e8e0f2312499a11fc6a90d5e1bfc70e86dd13250826a658e171c1607bc03b800d1a1e070c9218a4509aa384470a8043086a3dba0f7c74703de384c045800d1a1e070c70b9231085e12ec1998e15246a21ec44d823f1c12028491d8e070e7a13bc70e909f05820824522824f1c0908fe709808b001a343c70b83331c2a48d443f9195047e381c15c8d29067e247c22bc31d28ae37fa11fce13011600346878e170666385491a8879110a07bc0e1823f1212387220ac31d064251a219fc4bb001a343c91880691c1a0e7c7079189064251f48ed8d28866707bc0e180a32476381c70b8e1301160034687873d1c3a0b04104824f1c0a38341769143073e00a400d80731c1e08ac6ff83210d820d444f041ef83de384a104c00d1a1e48c4a2c41ef81161cf470e800d1a1e1d1c70b804b038607bc7038e0d1c060ccca4e41ef801a343c1608e0d073e380c70781c9123e385426b9452820f10bc93f40cd898a10d41d794468117022c70386990e7a0ba470e869f1c2607bc0e180cd09b6041a0f7c00d1a1e111ca5e41e1887e38442238e19084a003468794970829041e70d946b2969033603b80f100621072045c69924824e946b2404fa2da0912006c00d1c3a013c709844b0fea008c8bc404f801a38740278e0b27c6477c70b92311c0607bc6ff81c700d612ec0b58e1908be4dcc8f08e111c0a109c06691c910f6022c1708e07049a0782066c09912f6382412692f6801b013c7058e0303de37fc00694b11c26477c70b81071c0e5174066400da3be385c25f8723009e382c9f192311c0607bc6ff81c7089638341048e07067e026404d80971c12385470084511076155c34c800d0fe6383c18e8eb8867f112c8ef8e17097e013c70581ef1bfe0cfc70d94d5092e386219fd1df1c2e48c425f81ef1bfe01ac0278e0b27c6380c0e387eb117a112c31e9201067e38547278450867f477c70b9373213d082622591df1c2e1adca438ee51aaa08241e28421259a091a027ce03290a0cfc0278e1c867f477c70b8e030386461c2698e1328e23852027d437103a38448ef8e171c06112c709804f28e2386c19f8e1483df07bc8ef8e1683df133470181ef0396071470d8e010b0a384ca38948e83df380c0e181ef1c16043ca4284a909a6115c70e8e1b09ae5192254ce031c2a51c42548e1288af18640f78e0b103a3844701948508ae138c26681c309a6387427b844b0af638d41e08e190cb2521c2198b592916381a27bc1ef1c162074708810f1c06013c04744d389b20b2ca4144cd80963232254c1ef1c16043ca4441ef8096070c0f78e131c1a112c04784a902b245e406e85810662008c49041ef83de384402b91e488af380c025863d0c7e51dc70d41ef89764f8c70192310096109c1d68457242e386c31e81ee88af0eb42138e0309764f8c9188e190c7e07be706806f1c06012c0e1815b02b246442ab831d1c1e102443e887b102a21a48e481ef1ba6025c0cb947e85c312ec21391e8820f117c70194711c2a12ec255808f1eda45e40458e0b01b603747088021004621fc43d82b7084e091445d889b273e1a6444540cd9c260adc70184bb2462033470386e50d3e38147c5882b23b621ac424872b05c23a8447686d504f6383c704918d06d60c62066c45f1d86212443d808b8976023c7b6917901b638440108427075a091434c840a80f7384c06e8e0700f638140838e1d28b6343c22b808e80f70acc0379231096e037402581c30dca387426c84df1c2a386c04d83b3019a525c3f488c7239246543e6887b081252642ac831d1c32022c03d8d0e820f0acc26c8e1509be386c066809b246212dc0838d0f0082525c3f242079c3a137c70d806f246212dc0ff82071c0a3824158949721ed075e0ea81d729490d7e10494be86bb0d7426d835f084616148494379a4620b4c16682d51c1e382470e81d30132499a1afc35d1c3210e4918803707560ee41e08e111c2a12e492593331c12511c70e435d888e3b8a1adcd650687380c19dce0d06670cdca6340918566012c0e191d923b60244849831d02b10b1ea3384f281970944159946700d21a6439c80cb118d0b1670c82b728ce10c41318e0728ba37b2131cd41066e424a125c6690d2d090e0ad81590ae215f499e423f85aa1ac471e41cf87724b520c3c7150559057e0e59172818f071c701404b809637fc00f80c71a1e) (q (ReplayFast.packedGroup 6 0x37fc2c083c1099e248402581c302b20cc470640cb800e384c1e084cf00f601dc0068d0f011600ec703825128ce070c81b8e09088a4f4c41d869904fe159c7f18e11234e010c3e68341086e38642bd94071bfe075470d4085888a20ea03dc00d1a1e01ec84980071c2601dc0e194a71c3a021470d84bd0986385c70a8443236a1ccc41d4085a94e38740038e131bbe15cc70880851c2e110c063c6af21dd02160068d0f0086033c0038e13011600ec7038251097210d493f8e150f9a032c9e7407b800e384c02581c302b6161470d84bd0996533c70b40078096070c00380cf00f5001e02581c3000e0c74a4d80c70109021e18e804b03860534a4d4007810a001c70b800d1a1e022ca33803b1c0e0acc12880cd0e7638743dc842b1c2208f4415886b010e470c70a89fd2555021e02581c30aae053c10540858096070c03dc07b010e0212066c69f299d021606684c1098e38540428e1a819b001c70b808b0076381c159946701ea533a042c0071c2e13440068d0f010a109421594811ca6144a042c0071c2e022c01d8e0705660034687825128ce37b4a67407b800e385ca67800d1a1e022c01d8e071bfe001c70b82b304a2519c0e18ded099203d421885570aca386470d864f26f5001e200808b0076381c159800d1a1e0944a3381c328b601ec21784bb1c3a021470480a105a203c40398dff033a24cc03491c90fca463c8ed800702a208e2042c03b1c0e0034687808b04a20acc25d9467085e1ee434c945b1c3a100403d804b010a383c16b80cd033a37fc835809f0146380470a81d10766386c90b935f01221b54443846a833b07340ea8e011c361cdc2f187ae819b00ec70381f7013212ec0068d0f085e022c159825128ce01a402581c32392463c8ed85570472054410540858076381c0fb809909760034687842f01160acc128946700d2012c0e180852392463c8ed8557082a08e2042c4bb001a343c217808b0076381c15982510096070c0e98dff010a08e441591a70f9a0d04004815b0aae4962042c1d308ad00ee0459467001a343c034804b00ea067407082af05aa0b341698e1d1c12383c04c82091c2e12fc0668e13085e021470281ff110600ec34c86b50e561ec436e8e0d1c3638540eb83b722ca384201dc00d1a1e022ca33819d05aa0b3470482091c2e0334709842f010a381416c803b1c1a098c3cf86d30e2e1d22066c03b0412385c0ce82cd1c120b5470e80ef0116519c0068d0f273a1adc708883b019a385201dc19d05aa387404582091c2e0b34704809905a6383c1579467001a343c21280851c0a090c01d81e11c2500ee21284bf28ce0034687803b0d32350411f8d41001a343c0218e1108a60b148b0403b840e00ea121c00d1a1e022ca33819d055e0b347048425010a38140ff82091c2e02640708075009638340f08e1304860b2435a81d683c3003468786b703c20d7470d42439c220034687808b1c1a519c0ce82cd1c1210940428e050412385c20083ad08c2090c1a18d408487003468780690096070c34c86ab11e6090c43d83791bfd08260068d0f04121164a5e427d908a0b92120c4451c2502160208253010a1f4442694a2841306741668e0905aa387404582091c261adc41f924d10760f1470a86ff0dba09046a092cd1aaa3832120ce0905b200346878e05054a094c13e4209833a0b34704809905a6383c16a8e1d055e022ca33800d1a1e01a426482410412385495583bb09221b549cc83f90932018c3f48e0524363bca104c19d059a382416a8e1d04820824045946705964a1470242cb8d2a350496486d2859301d40068d0f0096094c7028e0d03fe350419c81d6848300346878e11085608240ce82cd1c12022c16c82411a8252a47024241801a0d0c687423fa8f21f92104c19d05aa387426482cd1c1202641698e0f055e038403a808b28ce003468786990d6a1aac120823f1c2a09fc7088043075a10ac1048e4284ff4274955423f9c3a382404c82d9001a343c23186dd07661bfc1048b5d0856384411f8e05054a09f613e8b32847f012c0eb8e0c84131a642649467001a343c034804b0386094c7028e0d03ae384421594bb0816386443d82432392074c6ff41d786163eb20cec0750116519c0068d0f00d2070c0ce8e17236a385404d82091c26075c26083b304a61cec7028e0d1c3a47ec9088dbb066e0cbc19c82b70d321aac7078dff0ed2074c8e4887b0816104447d8425086210ac2ab8e1b1c323844a40879f0ba908260ce8e1700ea070c26780f100621adc222924c83af067470b80750386118c0eb8e1b09a23e9c0788e090e76387436e873b0e821bec4c941d7833a385c045804b03861cec70e81d7056e519c0068d0f00d23aa442281ef856e0b920ebc1d703aa526a0cec08b001a343c0ce8e1303de1a6435886b50d56387415b82070076094c7028e0d242236ec19b8e0f065e37fc3d8876903a6386c48f85e71c2900eea33800d1a1e041c01d8009008601044798e111c0a21fc34a81ff109a489c115420789760034687842f28ce1f343e98877114209fa0f7c19d1c26022c16c800d1a1e070c8fd8e050082094c08387d1109a51b412282071c79067635b835f0d6e070c26e8e3c811700346878e0b03de022c70386b706b5022ea658e171c1607bc03b81c3047e022c25f84b91c3a385416580a301e1) (ReplayFast.packedGroup 6 0x17c8af4017853a005a261c4c308f218f440f9323122910de6d38d951a4a21946df443183b640da168c2d10de63b9a214c75f1a6907460e890af086210b42148dda83a3074441a84370866379241ad0a70872375a0e8c1d121510bae3ae876505d520ae2fd83d90b5e501240ec5bd1f0e45a240ac60b22dd200e38d8dc68fff214c19347f382a208fa3f2c7831e791f6e30e838723a11f460a887cd870e0bd49cb47b985ea28323cfc76f1f751ce630889bd07491cce4f987948e63184432d472f8bfe45c2105c76f0415162e20b878b0a3a162a395c76b1e8d1bc630886548ddf197c28246e584323452370c60f221d1b661ec8517026e35220e8c1d12179087628f91e32455011e12681f30512011c10e46b9a26e0562358c665140918ce3198f2c85270dfc054860321be0a4a355c5250ed11a862ec850b0bb51a76386941a8c7716fc2d585b718f518e696e92d718fa16a466145d580c2509a1e2c3c51c4a388a2b3c66724d5157e2c8812322750b4e11b81510655092612482d306e11566137821089ef0d2c1a682d3009d134e2fb914c89a30d4c91b44cd86ae0c4c3b087a0898b0be482e424b8e22092a25bc387175112a617a88f889330d5c4d8449780920f7443a80ac892319743a7894b0df1012e0258763277d11ae2de879a8647168c1914457a2860e9a21ec1850f9d107e2bb9370882b17fc8e844118c164502206c65f0f021d6a205c6b1277510061bf837d17510fc63b7889487df376c23d8dd886c326b47a0435d86ba0d845b343c5814a389478482891e3d0ede7eb841a86f30084019814486c348e41ae83d316b50d7e09f813b12750d7667f923886b7130c2324343837a01640dd43418136267a19fc3d921850cee79e88dd0a090ce6370927906c10cde934935f06e10cce38d925c86630164844432f80b202fa175cfd7083d053e3d6814f216e0c6216ac71312a50b3616682d51ae2093c7cb42d584a609346b642cd9f1a35ac1288f8881ef012407b819b0fb6060a165c033003e08aa164c05522f10b1e1be8e94858b1c5413482aa854b1c6486d423d827e08f213fc72d1ab509f6398872e84c71e142ce8a46848b4cfc18c424387b20c7a09cc3f1027109069e593a4847f1e6c0bb87f7121908f611290948417180410542398b8e164a105c1371f75081e28d82070b6e16f466142098b6e504a103c51b19ca146c2d88cca83ff03ac12241ef85da0e8a0f0cdfb1bfa1ec46ea41d1a15e10d46f341c39e263ec20cec51f0ee641c42a98597079a36620a7c3e507e6152c998411586fe1c3444940f5870e0bd40a885ab249d034612d82f5070e0dec1b040cfa6b20e1c0bf903b261903362ce808a81231864517408b8a2e0f642ff853481130f9c2ee4087827606ea042c71504d21bf203dc14323c64252025c471236500ee9398984802f042c02d80c121ce480a007c1db0371003608291bc800f001c6ff800d07dd001e00380f3001a343c034804b038613342ab800f0226385c701801710ee00eca4e81750676383470c8e07066a15ec7078e1303920afc2178d388077001c00781131c2e133425d84bd292a384a00bc8971c06003468782eb000e003c70181131c2e13340068d0f0af615dc7098e1b085e244a007c4cd001e384c2bd8e19001a52ec687400f9c1601ec70382b3001a343c12884cd0aae00ec3e68877234e003c04280cd0476005c2064085801a0454003400f80761f34705807b1c0e0acc2668557001a343c21784311c2e38640668577001e386a01dc00d1a1e382c03d8e07099a155c01d8e1b0aee52f201dc2b3001a343c12884c7292e001c079800d1a1e01a406880cd1c2e10bc01d407b8096070ca3081588077463c0018106801f131c43b800701e60034687806908220044a4b88c6800f001c709800f0076136c0a7403b801e001c70980770076381c045800d1a1e070c03d8dff03a6383c81b8e09010e247203dc4cd001e001c709800d1a1e01ec6ff81d50112386a03dc0851c2e01ec0038e130076381c045800d1a1e15ec2c28e191c3610e431c809111360b1a007c0851c2e01ec0038e1300ee022c01d8e0705660034687825128ce012c0e180f51c12033c7088043086a032c3f287cd0136003c8d38e150472135418e9037067d033e07a8e09014201ec0038e1300ee022c01d8e0705660034687825128ce01a40e183b9019e472404d8e1509aa40dc0788e0f05a2067434c94ad0e721094228419d800e384c04d8e1509aa47c2067c0f51c1202840038e1300ee070c067819d083a40dc078841b1c1e0b44a56419d801a343c034808b28ce00ec70382b3000e384c26a8e1504a2136c70d917304f903d60428e1700f6001c709808b0076381c159800d1a1e0944a3380690132287c8e4869923b2032c70883b9019e3dac8c28e1c819f0034687808b0076381c12880851c2e47640658e11000e384c212843d0121032e021843524fd021639d80cb000e384c042869927ce033c07a814fa92e386a07ac5851f5102160428e151c3a001c70984cf038601dc0679189206e382436e803b1c0e01ec04582b3001a343c1288f270acd033e045803b1c0e0acca3380851c2a003468780691c3a3aa4422825103dd032e0038240810b001c7098085000e384c34c84450196383c0038e1308a201ec04594670076381c15985570fe6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46435889e5204e273c415884113b9046631186210bf211ac48688c50fee24144528597084a01dc0398067046a08c44d2924902f219243dd8081239221ec1da8efd02321fc23ddc0712282360a0bcc5f90b2e01cc038806703da18f43f3921322261eec0bc851982c611646ab41798a6e05e428c8eea8f7717e403e816f1f3a14dc1d885190f75269603b80710e461ec434f8a7d1f6a05a46e847bf88d6242c46d890510b61efa4cdc7b1064d1efe3b980e701ca01dc03985251c8a4ca42ca839d0f161efc4f889ff046e1ac4501847113de20ac4fc88418e221eba3dfd3fb019e4e8c4dd456d81ce039403b807500e601c44f585251c8a16541ce8a090f160e1c548823714563e6a1c1c263130a25744b385970bb2155c21280e701ca01dc03880670c3215b4434839d071a24fc4f58a57141217e417a83870efe456c42087c5124e24a4496814d114a214c46283830c8607b40b48dd109761efc1da438d8ee60e344e989c90bf21ebc380871b1d2a0dec4cd486985f6063c8628377037a0a6c3d7438385ea08cc1c18326871b433448688c5120a22943bc8557084a019c531930d0ac60e041c4838b1be627c449b85f914e644c49e181ed27d61f9c4408869071a0ed64498e1d076a14d21c6c07700ea01cc03889a51cc20e346a949a5862244bc70949679c1a1eba4aec26300e601c49d583511f5e1e3c70d81c284c7098c7db850b0d8e1c6c3a58f4d05da03a407380e501ae009c00d86110c1e051405f93ab27460e746a4873484c71814131494592d625144ae89492626259a131c50b01ce035c03b807300e200ac00d80290f5e0a944c78f63018209cc11586c70e8619e47038263233211841e683c5061a150c3b487711c46270c4db919f137d0f1671b831884c71ebc1528f630e86006c014822b131e00ac074908d1cfa009c2e385cd04c604d471c8319212a1d9c4844263803600a411580e704e6035c060807500e20b341e289c3133626bc4d489a50bfe098a73ec01b005239249d24e65828a4eaa709c07700ea01c429c90111b7209346c74d4b828a0c626a2c07500e601c410f8311059a352c7098d449ca701cc038839f1f3e087c18892771ab20c846ea4e2580e601c47128d589c9f0c4410f4e499ec608aa721c80f035d38f628b88189c73035c00d8da30dd20a94060411f823e4a22706c7190e82383271bc7671a0538d603980270036054409b81451d1938ae302898e9a2f18147db448b8c0e122a1e2c07300e20f140b48d169c4b01d40398f1d1e55388e68b8e5102da0f1270ec4bb0811386e0a085d89c33001c1888e1e9c2f1d9c2a94ddb9bb6252270ac6cd1311384e03a807104a638461268da69c1f0f342724d5b80ee01cc30c8fa30c7a356c794482b8e1220aa706c6cd233137ce17d93168acb37cc3ca890d118a275c4a4856522d125fe0a0897f27dd370e03980711b85382e4c189411302180474c4e09a8163bc2703c07500e2362a702c50b0e91380e30e8f369b8b18346e24e0184a6369a6ffc60d285937ee13783769be71ddc3bc89d69bdb0dec1be8ac29bcb0dec1be8ab4971f32447208bb2958b2e3c1bf8ac48aab18542aa4de181ba03026edc601026e3a62147c843051d3766292845090df12040248427075a0b8443783de9baf025404d8e369ba7027c4d6415f8c7a057a405ccf119d2202c66c4dc78992103a6ddc76d0ede33626d7c4b908f613b490480ae8c7704dc31d4d99a196154a6b5c3ad00de13248e249ad8ed214b6296852b00710f1e1e3937c86c326b41b08e2b09023d3a5bcc59d0b5e2de26b2c4bb097e12e485d469b8d3621e215cc5fb241d097e0fb82b904bd356e83b856520d907366ad81c5039a3bd26adcf591dd93526134920a9a73181432b4d358ed647fa480c4d924a10db64498e65069d098604b826082bf12e4082815f237504c60ed836d02611bfe37f841d10761bec3d68900926324c487c4d298c0617fc5724d278a4a163a687c75f0eba17bc3d686f89a0b42ac30085ff15f91bfe33a84730dfd34061bf8b9e9827304c2cf85b71841304e60985ab183533fe30286290be132360ef83a498f7026415891c896b7155c95785a5191d09d6260924504e92d662ff83d920de090a523d2af191216ec6724a45948a32ec3868bea948b1c2c3848bc6943f4bfc5f5870719f528165648709159d27f600e93e493e705ac6934931a6ba24c24dec0e1266e1e3c8d49054933f14743674993988617f456a4991a1a2449a488c525122125ee2db92b292a71d9435f4911922217b2492c6272209247e30c904c85770afc15d90029223149424488270b190586096816092134a0c2f948fb870e47ba47cc38722b51cbe384872e8d631dec35848f5898e51ea476c105289523763be915088df11bc74b428f8e0e0a3a45dc7751e1522ce30290968dfb12fc9cf403380661bf2453c67b114d13062609294912b11e47ca489389765362445c72122a5221e14b915c8c9b1934a1e48838e32495243ec2ed278121de38d936c90eb181c7be486b8e1e36ba432c71b268520663b7881885071dac14144b1884e12c2425c71b2701211e3818f64907f1c0c96f45a180d6168237ec01f25b118ee2ff930085bb132416e416782ce4da22dac63b0b691bde3818fcc86070c0c94843c387720f0c2a944dd8dee1bf426e8de0906b) (ReplayFast.packedGroup 6 0x19243f98efb1a860acc026810085c3260c4c280e901ca18d447d861d12ee45a46e0894084c726144bf929f128107ee2cb80030bb2260408c80a7000608cc11a8795121a23144c281fb0a2a098c0bcc23322d225040bc82a394a237ca131c233046a1e5448286190d9a00ac4c486090e5e25f2015c0e9005617b484687ae846b1de44b941fb930a17e4119879b03f6241430c88a5019214dc09a8319026e2504305872084670d4406b41fb8bf21e6c48288a50a6e04d40bc9087103a25020bcc97314c625da0a6d3c3230a34c208cc0031329035e5378234814f25e4001c0031446000c00c80a7139a046450885b7219a241445280d7130a284400c82a5141e17fc0a68e3912a204dc29e8f81214505362ff8027003604d40a2853d0c223d8c85140d78006046450885b70032029c4e686370bf2177c866890d118a0064039807101ae285419686190c8605e478941198032000c05389cd0ed605344c28799120a0ccc4d081190f5e416c30a8a0f0d3a25420a6c60d0f5e3edc08cc0190006029c4e689a100321c5c3878a1b26262882053c0030032046450a85ab014e03a4072814d130a177431a8d9d06a242620a6c019142a16ac03a80731e921834072802707020e3c98686190a3e28bc0ca87af228a489208cc003014e01dc039851d0f1e164482f85970c32294403980751e91029e03a80731422029c7a485b707024c3430c9392814f176c01dc07300e20d440e140298c321bc2001c0a70076098c4c280290646241445285a30aae000c30385d901ae274c3058dda81af01cc0a88f351ca63892053c03b0052000c13189eb130a16942ab86070c16295c2ec8e3512d500ee014800304c6261406b807700ea01cc0388027003600ec4f586070c12182c52b80bf147e05144b585b1043e07ac09b80071cfe3a9c74d80a9014e116422982331d5612c4752403b8052000c1318985004e006c01d85bd08d64c344868381118a45a4303860b028a0e340fd85e31a5d00ee13189850b7a00ec01480030232275c0bc86070bb10466235890d118a241445285bd0c3217dc06b807700e6009c00d832d0192170c30485250c1602fc2ca81450f160c64109814d0546274c4a486eb0232273a151c46b121620bc11b825504ae0b6476e846b1206213c03a832508b205942b6414d8036035c05f8a4f146a258c0f58119826e19244a380068077000c1318027003600ec08c8619065a03242e183150c16051208cc263130a16f44f1930c807701cc03886070bb2070a014c0030f5a098c4c2807500e601c41a893a508520d1c53791d726b60e041c7803b14d216f48ba80290e46434c28c87488077039413180e906a229bc039807508524d6c31a898500e2380a014ca6122ea1c8c39286f914c9000e131898500761eec49b897f1b5a13942cb893500e6403400189eb12921594541400384c600ec3dd893712fe370c7b1900d075a26146d684e508b23ccc25d807300ea01c4a20852f084a019c11b823305c221e443d87d710e200a423b83dd000601f46a68d73029a101a014c98501d2039406b801b017e00a431a807105460462014c98501d2039400d8029045609ec1a786351c7e18f473649378f7601cc0388453038524d639093a49083385c18c47f182823d543b393ee8fcf05047aa87670a9d1eee1a887210076098c4c280e900ea01c401586cd0f5e3edc4c78743211a1eec9838141128a07ac16647bf86fe34d23ddc0e901ca18d443a47218d9a168600d80291f6e08aa28cc4591b9500ee131803b0bb2259a073c01b0052039c3d742a380ea01cc03882a3049e5102151cf8f1fe618f47f741f981ca48dc8858a37074904666b98dcd0c7a3722073c3a9053e392201dc11904c6261421280270036155c01d832d028a4e4c0648319062a039c2d081f9054601cc03885188dd707ac4a442a3865a01c422c8d7c83f3009c00d814500e21bac6c084bd03f20a8c4a4813713a50a8e03a80711ada01cc6a180771af2006c0148321046e35d4207839f11021ebc6b889d90d26344c151822a8dd718f40fd45a181ce05bc07385a100e6039c1288165225e3bda2d0c07500e6059477a40e7823200ec039832d004e006c0a28263130a01d4038845901ce15b412881fb0b4218f487945a1a25e3a7a2b6cebf1d3618f475d40e79a5634fc31e8d3a819301dc03980c880770464013801b1cca15b413185250c3204644c2807500e6009c00d814505f6259c2cb85750ed2039c4b58a5713d600ec0f581370efe42b443040e7804e006c0a290950c324c341c08ef1074e039c01487af052a1bac139456d8c320464131898512ce165c1c6881d0bfa28244f581eb0efe0e1c430438d92d62524531894c870703a401587150e4211d211ac07500e60d44214935a846304d49d541799ca6351208cc95d04c6039c07289670b2e176408c817913d60e941c0839d258a4c320bcc11904c6259c2ec855702f107b64c78d6082f301cc03a8071288208bc11b8233201a165c0cb8263130a1094033845308b2370c79983ad1a5a12ec43c887b0fae39d40bc81ed03d218f48e4893f261a298c1c08df3126d05e64b7807300e23be46b98e3f010201f40d885a11ebd0466131898512ba259c2ec8597070615b42ab80e701ca01dc039877308d6242c46d87bf126a274c2928e450b2a0e741c6878b13c2)) (q (ReplayFast.packedGroup 6 0x28924b1c76d1d25200e72085fb18f107b640181ec92bb018c1f741ed8c2a07b24a2d28d1289256660285ab17f9255646588df1ff9254628e87c6929b2bc42de8ae89293324c2de8c8a928f2b4c2fe8c38928b251430185fd18e1251657485fb15c5154e2a988410a461484112822100710a860e0805d05411a26344847b08f239a2344d07f090239aa00cc0190d1211e42408d20928342e432d493f8b562eba49ec61502821f9c2aa8d0300c6373a49dcc930b56321a49bcfd510b924d699d885692670de418c400380063662438c0031ba521a600189ac8a5b000c2964835800620d23f9c0031379137600184dc8863000c218473980061ce221ec0030879091600182448fc3000c49d47c780064c621afc00306bd053e001814e8f77000c9a544578006115a13ec00304f91ece0018fac83af000c0eb437580060dd23ccc00326991c860018f828dd7000c9ed463580064ad230fc0031c59186e0018fe4898b000c26245d3800641022e7c003267d172e0018fb28b93000c6fb45a180064cc22bac003266d15b6001931a8613000c184456580064a8a28cc0031279137e00190368967000c7b940b7800602da235c0030fc1113e001902a8853000c8a14407800643a2202c00321d503c600180f08807000c86c4039800600e21f7c00321950f9e30886e9131e229a1eed37106950ed603a8404871b0bd48cb438388c617d2196cfb717650c8e3859438863f1c243818c7685c318042ff8ae2819b2ee45d580cd175d0afe30085f915d10a3e19a93b884c73f9c2ca423d91162e4211ac88b176108ce4c78c3c83f71c648a941f98bfe0f64415874f0ea2255418f41e98e5e3e420c2c5970cb505e6323828f11a905361bd9374823f084c43e40b580064efc0c9902708e21c3c1b7843d0df61f8428480b509650466134928b010903a6183826f06e1039e06280d780b2016c84a40a789be49d203bc76900eb000c0c24067847a019a039cb5b148d01c6389915280cf000c6f48ff504ce14b201dc003027e4d02013c12302b5006e9a2815a80330fbc68e40038006019c0fc83a88007000c1ab80030036009c00c85c924bd006600c80030b961864013801b00ee01cc50a87872869009e00192870036000c4d886c900ea01cc038925b2881006e03980710386006c2ab80030b9e1744053401b8036009c4c280030c3a172a013c0030ba600ea00dc0270036035c4b781450c22039a06bc55701ad0396215902c81af000c053c5cb1e322612033c357000500ee00187a10ec20c5420180e680570eb41ee4003800626540158135007626142de806712e61e64482890d114a1fdc05389832012239c0bb898103d605044a040a7800626540338973005604d401d89850b7a25e43cc890d118a029c4c08027003605143058905114a17e429b851510b621a43d7897714c6033c30c897107064ca2053c9850b860cb430c814122d22502033c03b130a000c07480e500e601c41a880d70c6a380c4c1403b814e000c01d80671302183489740c98b561fca033c02b0006265401d8027003614bc2db81450c22019c1cf835112e637cc4bb80c90caa186453140c98b8e03d44c14067804e00ac00d852f028a184400189950b6e01cc03883a501ce070c1c08313274a171c17989732012493a015c02b000626544bc80c9130238e403340c980e601c410b85cd130616ac10f406780062504015899512f214bc2db813701924eac2e3897324c6382a015c003132a25e4212803b00ea01cc4c285bd019204642e1898112de0e7c119897300ce15d4015894103d604dc73f8ea31d35019e11989730f32241445287790aae24cc03b8073023e019c30c943480cf17e42de807700ea01cc0388067226229cc0b781631a8e354c6a783b509760afc6d4411f8f3224344628905114a17e42de807700e614dc28a85950c32298c8b48977210e250208cc003132a26142de80c9275625cc3cc8903121a434446282e10bb103260398071043d013628b879e8077000c4bc80c90006265401d804c80571494015403b89c61164227803b00e601c40e1403b89ca0d4411a8797121a231448288a5130a16f40398071130200ec2fc898320121924473816f1ab10326001804d0a1625e2026c0a7000638540538119009a1b1c06441018c322562064c003131a0a944be900100ee01c41e683d908c217344c0404d930a000c0538119009a01dc0388461019226042fc83cd0076260c3e3811e807726144c085af065a00ec30c82350f2a2434462817881930f344c283eb07ce26244be87090b7a0324878898d0cbe420a064c9850b7a260c86789051206243446690d1118a1a1c10993a505c225ca026c119014e000c2cb80c906a225cc8668903121a4344462804d0b860b82026c1190b2e000c02680c906a225cc866890d118a240c8688905114a1de449983cd130a01cc0388067130217e429a853d0a2a04d409b89410056186453986410f6607a40a6402b8c1600aa064c0a7009a0f342cb89850232000c08085c3046626044b985f9219a241448688a5118a14f409a8e8f062a190c30c80c88203029c02685d90a8a0fac2a485a10635013605385970232109400181fb0b86260c867890d118a098c1a88973201201340a09462809b433c48688c51266261403a807300e225042fe916903d6356c77a861b0c3e) (q (ReplayFast.packedGroup 6 0xbe419a921d02b50afe0a182be863f0e0c18f8c9087bb0c041ee8372892313fc07844698ec61aec2ca4383863e1c146394343a7ea153a196c4030cb50b861a893b485271c3414942bf827a00e2105c5170415098e302865b0caa18ac201425f8bf617e464f420382460d320cec39701e1047e29387c6822b04940a240cf8702124201fc5d30c6900a60148c93180a30fc3b6803f15e20df40678c8f0bfa0454199897317721c2c47f41158052324c6028c3f007e2bc40678c8f19060e1c2fe837d0eda1dfc08f8bb904be27443ed88ff23a2326464488590c3201c429291eb225231e40bf83830229047e1be876d111644a463c870911fe21649f98259023e441a067cc93187e033c578833317721c2c28f860d06fa1ebc4c793dd1932096c9f9885f104a23944b88290819f2bc4641860506fa0a947db898f18f22ee464c825b0cc24fcc42e88cf048500fe0148c93180a30fc01f8c8f05ea1db41c380cf190618544c78c9906664a344018bb8819f182c4c78fb7193227445dc403f805230fc64980cd180a18444c78c990cc22d7c17a876d070e1dfc01f80cf10ba214c47783290f723cf428a81471912325c35e86270f161b8413140cf931e32648f593f302fe096412d81bb17720c4443e403f86f61ba45dc402980521dac067803f0406067415f82e106fa2524199897304be251447f42e18b7a30e215fc029019e00fc10185970c1a147c838813d054a49ec484425f8e02454c191419d8052033c01f820315a625341c392db0339080e3cd89030406097c1be897280971834025425f84061e6c4828c3b04be251c11983331735097e3cd890506662e6c11982a50c0630ca11ac5c1133d080e3cd890315a60ccc6f28972833b183407a8ae70097170432a403f819e00a401f896f0e720674781825f0ed6012c3b585af1ea6123c9d482350e1231c20cec96f0e72165c0ce8d290c0231b449285b480973d4c1be885b275247ac9f987090e0605fc12c8c6d009632020cec76b1ea608f49d4403f819e1de4014879b120a240c42d90d1109e0674101838705ea298c1be9175249e0c9c30c91eb27e6051c0bf82e1065a00fc12fc2bf0bfa31f201fc1f704b208b40a384cb0c321de43b582c7091e1c24381825f1c9a20e434c865f111212a423485150ac200fc2f7883b0c124d5c637432d90b60df49f9825923d605fc3918c7f19164dbc47d86d7190e3244292909d1a1e1bfc2ca42e18f36241442d837d27e609648f5817f05ea240c4278779070e0c9c1168a630c3243443b582e10c0a12242f885ef08a214543af87630952435c32f8661192a1c3c24842e186fa31fc9b7823d8c0a3d42101c029019e06743cd8905114a30ec61a86010466080c5cd423386fe4672101c601026e14f41ec888b186506763cd89050ef22b945758ad3070e45d439182030e36067457481f922a62b8a101cae510b6379455a91eb27e6096c8ce817f04b22bbc02582e0833b3d3428381e915c5033e0148c01019e06745ff85bd046506760148c01019e1dac7a9860d158e2fcc600819d27521c0c4c2419d958e180c0fd8bf8819f1dcc5638bf317f6180406785ad058e1c24385823d17f1033e5638bfb0c021dcc5f9896b058e1c243858bf921ba2e42066c61107520e941ff8a3703c6076c6b786e1037a0d0c85c4029805203340678597033a16f461c86150282080c2dc419d8b7a2ffa067c2330b1a0cb43cd890510b618544c781410a3e0ccc067819d176d163661d8615131e30f40a0819c84671e6c4828c0117e62ffc199928d17222fe41bd85fb2339033601492bb005208cc066888c865b1e6c48190d1120a216c64588fb190e182c29280cf0659033653186190b66182c53186190f3624142c680cc8b7303d464240cd914a3edc3d787190b72123c0668bac8b6726042d9488d805208cc3bc8c3b186a30e44468381130522369d18b9b168e4c3c0fc8c3d235e30ca119c02918022fcc5fd934f17fe1e6c2fc890504660e0424793a31721123e1bd919c84674d3c5ff930d13b618644c08bfc80531844014898f0466223424785970cb6141c49e488d8ef20e041c393a3187625f461e448f8c22263c98686191ade1b8427f848e8b6703d4643448f90ea05046fc42338c2200a44c78c0118061dcc247838112b208ca247d3a317224c3c59c42338c224c3430c81811add00a64b3877904660e1c24785970051123e247838705ea1de453186190dc218444c785b316aa320498786e9175916ce308898f0ed616cc0f48c77261e1ba45d545b396a62d742ff8e411f6e2c9a247cc7f070e0bd4308876b0b6e298c30c898f0dc231cc2ff86e9171d08ce3088c3b091e0e049d18b9b168e4c3c119448f986a16cc308879b261a241430c888d114a35bc37084e318661c241ec85ff091e3c3c29e49678c2230043b9896707024e8c5c88b39261e26164c78c0292cf1dcc5fd8a2512ce18640f486e117f1260e61c930d13b6186461b89818c16163629284892652177c39f85930b1a106441d497d97364c3c5a3497782a20bd41c38977141925ce1c390d110b225cc8ad497982a24e5a4bbc8510f8a216c4b9c61906c605fc517497184261d5c6ae8463121125660a086150b2e080c4ac496f8b6e2b9239cc5b718691bc607187390de125ae2db8bfa8b67165c01485b292cf165c2d680298052) (ReplayFast.packedGroup 6 0x326635983b6992f35ec1288c95a05e10ac81a4c9395ba0be461c4295852a4ab219ac2f90f1a0d241cb82f90f1a0cd2648c6b31fae44241db4c8f9b1e365c68a8d851b26363434f886e9917363c6c984271b19321e6d28d9f084e3682072c0e5086a10bc81440e581ca40ca642cd1d1a46109c68f4c81a6a22d5a36ecdb31bfa1b746f74c7f886a10ac7a54c7d9bea36fc7618dfc98ef16a45ee4c738b522df2012c3511b0e0092638ce2905924dcc42043e38c1a4a6209cc54907c604e22ddc5bb0b5233922d0c3510b4242540124c6f9c520b2418d4c6d9c520b249b983190ece1542626c15116f931060a88c2a87af180409b83d720de36aa61fc63919122bc46418c8f180a07ac4f38137115930f60a88c269877096c5e940ef81de475261cc313062a017c87a4c378a2e28043cf4c3582a23c5a56fcadf063530ce32f8b5895732ae43018bba984b31143018ada983f147c5f983bb0be51e667bf87e10f31022683880890915305615290be962b2c542ff85f919650286050809d0555303630286270ca9300e8e786bd0c4e27c2600d0b110820fcc2d04bff8bfe2efa5fec5fb18812fee9e78460848b0884122467f8cc219fa09cc13906292fce28f9355145d2ec6306942a975f09649f94ba58cce50ba30dc97f037e0f9430d46b1846e1ac251fca3f05f6442c839928f045204525c7d17d27a23bc25bcc21917392d6e2fe8a26962b328c2fd8cd0911b22340a249618ec2275c20985ce82731d9c09c48ef8cce23ba234c75d08d1019e4b0806683f316bc0fc4ae5820a2b92433c10510cd172e2e589a1837e26824f7c1bf13dd101e0df84069623182c83d47e78c2a1f9a237c60908dd00ce01a803295ff025c6eb4aef8ed636ea0b0c33d02c11bae2e986ea86771e0c19d434180de0d0219fc709067d2ba617c9450896303ec258440d8eda1032006c1cb00192b9e38a9420911322249f64ae589763e92433c1cb27ed074e0e9886693a717fc41f4375a5620dd230dc61b13a52b8e1bf8bd095bf01848094ad795ae0df46804ad795ae0dec55c4adda77a4e340ae4acb95960dfc1bd8ade959b0df45584acb974e0df456045cb837e172a55ac71b0e9510663c587650832173a35dc5b308ea03b41b386ba953f0ef4548c06107f929863c584170a3a170c89d494f94c2253a541c1bf14fb1fc44f58f5494f3361c17d9073027a254220cc4190d7d29ce53c85250f8d29be1098311261115966c3856482730bf415f81390b9d29a62cb865b040d29961c387b8935f4a6c4d78603196529861f683e1057e0fbc6c4498393062a7c1bf8b2494af2c441bf8bde94a3294456d837f174529461bd837d1579293e5e6837f160112a628b84a91209291e2de8ce08c6b185431a4a158b8e285251fc2231265062e06c818a8b1b16345b885fb16c127c639f89f0934305043f893ef045226824cfc5cd09ca3b3428f88b3133e0f8423a458b8b86162a50ac5250c4e43fa504c5bd1429217e504943310bd28d651a8b050bfe2bea51ac6010c06328a515caa90c062d9a511cc0b0c062b3a510c1eb0c91286e3bb8779183917c62e190508323064450d85f10ece397a50dc1910be5270e38d893c8ea31d4474a46e193861b823a8c7510ef21dd495e8c0d232630a24d2c775134928562db8c149423142c2e687308c6b0504983425f84be18d46574a0f96320dfc5f346e18dc22c02504d4331605280e5018abf06fa2e92501c37f06f62b724ffcc250b5e30624fcc037006a008c1158d4a93e33f9c2c949ef828225fc18a89eb87da0f842e749e593ca30242ff8c1493cb17ec2fc8c068c6718cc29291b7252d278664683a503c616524eec3d91031275e3b392ca93a70c4c18d813f0b9d273e01d8318939b078c0ef85929393036c06c80dd073a115a4d8c9b10bfa180c60442b985722d942fe8aa2938718042ff8af6937f017c01c49bb862626ec18a49bd8b6e2bfa4dbc0eb04e626da4ddc2cb276d24ce17e8932936f0e4c77849b1959217ec56649afa5362c524d6d0e1179a1c1c66b496792ce301c3018aca92cf18042ff8ac892b3259c300895893532aac3018b68934b1ddc3bc8c1e931302a44c4404b8c4e012a49ec93d054d268611183ee8a470fcc1f28038880f18540a090b10fce153c2918406933f16cc8384995932a2eac3828bb6932b1c1c3868c76931b043485a4989826e001a4c2c71d22a5260e1be837b1535260609194748007154400189458c1a1772347c68f128925f6093814492e3016c02f81c0929314a44a4496f87de153241cc839196217fc667444f874a1954227865a92d7171c35e88b308e9259e5b08603154925662ff8aa2924b19ac492439b96f20e6a4a6cc4d0b46313a4a4c78f2711251e55a870d15c5251629f8768927b42d41544931880e19ac26249258cda0afa477c66b126113e628484f901e1223689f8126911716ac2db8cc4911316dc2d58cc690bf17fc57c48398bf217ec65048038e121c0c65e47398e124b8a37fc037004608aa370c603193d1aee51784d70b6518d62ff8ccc8317182c0c58d5e8c671494319462b85f20d449d293cd069116e61cb835103dd16ce28f86070b5b242409285f2866b0cd41a6458d8bf217fc5b2456181b2378a293c51f0ed1141e27e850f01e10e6e5b785a316e10e661cc839b01e10e0e9b88d2e866b)))) (q (q (ReplayFast.packedGroup 6 0x934023824f0d0d0936645824d086d0c86072846302ba1284306828306422aee9868ab18c32195a4dbc7170d2e1d9433589b695432d4c5938b5f1542180c159c37f0e5508ee7c5823b056641e2437c0e510de14e40238251085e419a437c0e5190a323c1268dbd1b6e21bc6dc4a9da0fa02f254dc219052529b63b38521136f0afc18c49b5817a151c3d7404781ca10ac21a8e770a7236f47fc90c1008e3e2a001c3ef00050a3e637828e934b431c1c78953a6e20d1a19ad26d066921ae387925c88174f442059398906f1cdca2746398c72366a3f1d28d26211e760c0865a851f0a3c05e860d25d512866a88c7f09410a0e5a08a9d16462d0c5a28b3b0c060a0a345d3cd066b0cd436945bba2ee49041d145a7a4060ea2147c0bd051e0c6c2d3854b25d5169e147910b274a0c4c2d384cd0eca1d9c05e854d0f5a1a5c01489b500e63e822d3c0bd063617742a384f98f5e1d0c1fd44a18b4e354a147c0bd051e1c5c92e428f817a4a341ff86ff051e018c1fc428f851e02f418ac5dd09c90a3e1ff80bd051e1e8436587610dfe4a3418a814307f21392147c3ff0d9602f43ce821c80e70a3c03944379b7236f42138db6859316fc639428fa55e16ea0b6d02102da3c5a142cf071e2a0a1471040bd817a092e1648e29011e4e9484a812f81b603641788a6c817b04bc49993a5017a1a2c1ab85db0b6a20dc1d3828f086e1cb43c886d30cd212841254437817a04bc499868b106e0e9c14783570bb616d49d281e5095e00944c7870f0e921eec10f82cf0b6a176c2fb8135093e21dc3f18393086e13e4895824b06ba3b1241bc0bd025e24cc3458357131e0bb439e839f0f764ddc84a8d2f024a0514030824b106d1a2e38783ff07520c4c885873d26ee1a2a41bc6d30bca21aa3ddd09d27321b4a345c7650df118e680d842f203d0e0e1478382899f18e464044a98df21bec051807487f70d5c1d440bd9a1e02f474e887712664e946378e29011e0d5c18c909501b20bc42ed85b5104209dc1d388331ca20e045618ab115762acc3bc8795121e1ee205ecd131a1e24cc9d28adf06ae176c2da80bd05f642549478135024a051402c81e507f60e9c257836f1ca22a6c5958601086d0fee174839f04e60dc20f2c83720620e9a05ec1e515be0d5c2ed85b51a26343c49993a504ee0fec38b86c1048e02f41d38749051e340c3c884a9095e2ce45a38b5d16ae2c9c12d81511e4512be25792811b2a09447f544afa02a38047ec44a983a21a2c250c21f092701844be40bd95be0d5c2ed85b51a1e4e942508adf06ae0fec7b182f11a1e4e9468981e5126609dc38b86c10bee02f4345806119250bae6ca8fff085e3fea05ec933048e16d42ed86970eca0bac18c81d1026a4ef45aa84931f2602f4254824f1a4a0a146d944a99fb23964142900a89272e445dc8bb527f62e6a1fdc1e515be0d5c2ed85b51a26343c9d286d30052124c1d3828f09520fec10f44a9874e0a3c1ab85db0b6a343c9d281d10d6603bc4a983b689271d0c249915307e90fee186806113f20fea249cadf06ae0e7c3a185db0b6a1ebc2fb8d0f12664e9441b873d0052344c13b81e50926128618c82ff0f75124e36985db03a21acc35484510b6a335c09a830d12fa0edc02c84db095e078416e835d086e3fdc82782851ce50b76950824f086a3fda0f2cadf06ae176c2da8d131a1e24cc9d284e30e821d1c0c083a70bee40c416e81e5212a328c1c88135093e3d9c7288437254236fc7088d94886f2cd459692f91655079616e8d0f274a24cc3a383a720622b7c14783570bb616d40c0873b0e82138c6898277086e1a5c0f287650cd60c64249849f1ca22c9c5db92a10db910de250912b043d079636093e70bb616d40c087470e761d049d28697192a19743b2866b0632124c24f8e5103ca2cd45968b2516462cac3b589a509521e5216ecd0f274a24cc3a383a720622b7c1ab85db0b6a06043a080251a2610dc17d909519464a3c4db8391099e27e424f836f0dea13e472882dd187e2eac5d98ce1175910de56f8747074e0a3c1ab85db0b6a344c21b84cf12a70c3410f443795be0d5c3698d0f274a24cc3a383a720621cec21b876112a510de56f83571a1e4e940148d13126609dc3a383a72062176c2da8181063227e424f82dd07af01841fd42dd8e8e3944249873b192a0f5c0f2c083059a0b740f2843687af2cbc5998a9b07ae2caa56fcd0f274a0ea41d2831322160c6c56f87430e7a50043b087652026401c3d780231a2a133436986bf1a3b03bc20d4d158c0a175a689cd0f10ee21f43ee893310ca4e8c7db82fb212a0dbc24f80591e9a051409486ad1ed24d7c23584d90be9343e164812e899f44e426784210d8227e2681c6c121dd33869ef81e885bb020c81c8dbf1b6637f416e8de699271e444be412f99260d5c2da85db19c204bc1d3828f043d34069fe9074825f324c1ab802519c24eac17685db0b6a04bc00f87bb82ba087a097c5b50bb6087c0ae812f006a0b2c360868d0f221eea649cce1192634ca670c311061e324c1ff89bb0d96176c0e14cd799ae369a5aacb5716aa4be45af4cd7a05e10d481e4ccf81de1082249c181092640fa63ac23718e932066e58c80992b32546d34c879b4e40d4217903c81cb03946434cc7a2f645f41d14cc5806a008c0a24ca385f6425494780610229) (ReplayFast.packedGroup 6 0x3a9a11dc16f02d23a142158e8683cb074c001830b03ca0d5c36941e58cde50ba0e9c1d303ca415c0f281d3049e000c38b823b06321d9c3b0876505fe139c7b186970e92192c0e783a72322165211dc7170b8244ac34b87630eba19ac2738f630e92192c3fa83a7242a16520f2c1d3054a08ec49981d3049e0a0c18c87670ec21d9417f84e706ae1b4c1a88003074e07948c8828f0f5a20dc2b98656851f139c3d787490c9647e2141c1d3049e0d5c369828f06a2000c11d893305060c341d380ef10ca27e4164c4750d790a3e387882904a10a0e18683a707220e4c2e486271a710946387872d0e91093e0e983510006093c3878c02849f1bd40e9423b83a6012c00141e18ec61d943ae866b11de0c6449a855e83a707ec0e9414f829e30020e9c23b074e074c1ab81e10bbe0c640988545131e307a11dc35703c2177c0e9848a83c30d5c0e9831905fe078495d83a72322087a0f0d07103a70d5c0f085df02863574001851d061a00940e941e1874e0d440f0893303ca0d5c95d912b242a000c11d88ef049b1c5c34b423b895e0d747a28ddd02d23efa0f0c1431aba000c28e830d004a0d5c0e9c7c702731b4c7b1854b03a501769d2910b0739000e02e80031c523a747e540e983e60fd44fe91cb02821f9c4ae854e817b03a46b0405d817a078402e86cb017a000c0f0805d0272453c1fa413983e60d5c0df932102723edc988405d8006176c2ee81411b464dac02e928d07f20ee49b5823b0dd24c4211dd36b0282368c02e83f9077e4eac8e581e51eaa1d8441b874a83e7185430b83f483c302f400181e126d608ec0a087e703e6153a11dc00326d602f48a683f483c302f400186150c2e4dac1fa40bd800602f40f0823b049a0d5c362897f1da24f9c6b785d6849b114400185db0bba06fc0a087f10786220c2a98da312e2378420d423b83c202f427c80030bb64dac0df81410fe24fbc2a9875f0ec625c43d7926d106d078605e898f0006078437887af1f6e1d0c6b083a3049a08ec3628355199d08ee12681e1017a000c37887af0e860e8c4c78fb71ac23d8c11d825122c2093a128c24d03c202f400186f10f5e1d0c1d1898f04763edc6b08f63027e0cd4127c6ff1a3909360f080bd000625fc37887af0e860e8c1c081811f6e3d8c11d898f03a2093436283550f4235043b091f5099d093600186f103a23584345802883c308ec05e898f00060d441ab831126d6155436985b50f5e3edc0c087430e6e1c6437f87311ac200a40e886b70836335c26d80ef03c23404128835d1ccd08ee05e898f00061fc49d284cd0b6a4dac3d78fb703021d0c39b87190e623584014821183a21b4c34c86b7095e335c1ae8ff71bba42cc8348f8b058203fc88b40bd8c16000e05e828f06ae000c636894518e103963a2865a808f260c3954003851e00941ab80bd008e0c4400180e483e71484031928d07f1000e11186950452000a072c0bd066602f402387e3017a0a3c02380738622122a023c28f06ae02f4023821101ca01cc3068f63017a165c147835700e60f142a1830d028618341a88d5d02ba0094369893b0fc24a343d78fb706461da45408aa10ee207cc1268c0483e70f3449f90c91395039610880bd1aba0a3c01280e507e60f940f9803881cb084402380bd1aba0a3c012835706a21b4c01480e5251a0bec84a898f1f6e1ebc0a185430a9226543a1851915421ad42574211851e0d5c05e802503a61b4c6ae804706a200a484a81430fc20bec94680e5131e3edc3d781810e8639ec2ee854127221ad4359823b042109365788c8917724f740a882191c3d084684a82fb004a08441bb82bf1a7217ac1e5423b8bba08ec5f99133074d08ee014803707964a3c2f5865683a70c544db4047817a0a3c1ab804703a601cc3068fb700e618341648f63251a2a042df8c77010616a46568b0f19d202a437241d3808e02f414783511aba0d5c0e985dd0a92151429f83e3063242543b0876505fa2a7411d8451121108ee0f2883683a7011c1478351017a4a340f981d305da21dc7db8e790a960e9c06d80d9212a0e720f9d28d004200dc8e585a10a963d8a0e9c047017a357414780250a4602f4147802514da4a340238a8106a235740ae83570da61a64072898f06861ebc0c0854f00721d0c39b830d07720ef417586b5095e321c0f9823b1046476c40d884918fa39747598e5104ee09cc1ac82af059e0b9479281d320c1039630380bc808f0a3c1ab80bd008e165c039860d0f39011e05e8333049e00dc05e828f00421684141854706ae1774152898f03020bf418a86d30a8219cc34c83511aba05744da93910d5a1d0c3b886b50d6603942508047049a0c866268b44808f039485f8021018a1e5448288cd008e12840728547006e1aec1ac81d315750c5638b866d0d2d0a0e27280bc849f0a3c0128357017a29b412785970d9e01ca127c28f06ae02f401289b70da629b46ae824f10ee0a0c55a85dc850715442a68143061a127c64881d0849f0a3c1ab80bd062a0a3c1ab80bd004a26dc3698a6d1aba0d44306898f1082050c18682bf0fc20a94127874b0da605743a1874119221da41e584a10d6a118c0728283049b093429c8251085e36f2141cc4d0505093e306898f24ba031485f86d30ee61e5448288cd0fc21a643a187370e8232443b483cb0d6a0394190804790de)) (q (ReplayFast.packedGroup 6 0xdec40993588007005c1d480c3004a005c00183a5072e020c3c782f904824eac9d28ae912fa30e4016834d2482199c23480730c5a12ca061c017075200947c082ed004a000c00b8d1901860e944dd8131239d030e2e0860d089d020e2e0860d01c901ce17c89ba80bb37b42008ae0804b07ec00b8003004a1e1c41886c500ba0be45748c390a5213da02ec025002e000c3c386cb0d8a20c402e82ed137634643b382ff05f6020c03980230dfe4012041c0ef264901ce214841d13c101761fd8025802e000c03282ed004a4e949d5824105f21e3c02e85df187226ec477897c80bb1e3c17c851d1c66440c89a4025802e0e9402e80ed004a019417882ed1a32005c51b807309aa0bec4dd8083147d01ce00b8065000601740768a37004a0bec3188072817b1e2c3f086be80e7177c61c859280bb005c1d2805d00ca0ba417882ed1a3203c400185d303c6076ca1285250782030c88a93e080bb01940128017074a000c1748d1905e203c42ef89cc804b01cc032800305d2005c05e80ed074a28dc02e907300be215c53c802509aa136c43a4025804a18c427085930a8e129a012c4d7004a164a061cfe7213a20ea05ec017074a019417482f11a3202f407840258a8e009205ec1db03c628ba039c06505e21d149698003002e0e9451b907325a6215c03985470bbd01ce6c893350b25019600b83a8804b3d8c369401780e6453c039936b018601cc00b81f307ea1ebc0a082a0802f030c03980250006005c308874503a635ba00bc0c306a20d5c00180730272177c95d806506221d0c00b81b90e7e087a032c0c306a20d5c00180730272177c95d82f105d20bb41cf8025017a425418c80290ece1d847b089d704e2364466b86d30e861cf43dd87af08323f9c03281b503ea0b741ae8ed91f7d02f6186800300e604e41ab85df01860e7c012835105da0ba405e40e99ac20dcc0d9898e817b04fc09d86d30e8e1d0c39e835f0f8e047c05e802903a2376435b820f1fbd030e039936b00e6030c0f983f5000603a42e08141004a0d440f68fb70382272491e40c380e6030c1ab80030272177c0ac86110c4e195a0acc35700e6030c00181390ea6177a09cc51d2539030e1ab80c30da60944001807322b21cc495d835102721abc3a48f4d0f5a3584014821106160b2c4b88a7282730d5c369825100e61cc41a881d1102a00a2061c0730c160602039c139130a01cc1ab8003004a030c1858139044608a411d87470d261ebc3468695044e0d44901831104260b640ac85970ade093410b933903ca0a3c0f08aed158e3b7c57841e183c21e6c63c8c8313122ee20f0c905121620f4417825503c2093c164c37f015236d2126c6070bbd07865da8237172105660398003004a1d1c0ac865903a718bc316842882b3030c188800302721a54828807306ae0094185822304521d1c34987af0d1a089c1a89203073e4aec43481590b12087a0acd051257617dc0e881590e7e178c2c941599a5e20cc569894715e23794513413980e60d44061830b06ae000c3a187af05da0b2c369878b02720874164414f95ee2bec55b8afd26262b2209cc5250f161da4354913a81870d5c0618139004a053c18c81590bbe074c34886f483a71d94126415980e60d4409c83190186000c3b089d705fe1b040e983b923e24d740768159276504e6061898500060d5c01280c3061a04e40f08f810bbd0786061800306ae0094039830d027244ac1a881d38d821d0c0f0869682732e9409c40c380e600941ab835100061b4c3c582ed05d21d0c39e82f103a60c643b38f610832454c06141f59a7a35a46ea86dd1b6636546bf811b03ea066448c40c38186019492e83f483a701cc1ab87430f5e1b4c001835103a6151c164c6050bbd074e18685250f16446c2af407383f601ca041c6690e221372039c1d3010601cc34986f4849f31d45fc41e583ca1282041c1d3000601cc1d3830b004a0d5c19186d30106093c001807309ce0b243168d388593074c03983570dfe000c18583230591020e11082250106144427f89c30507174c968424f80063034039423b8cce047a0fbc1f71c99020e7a686a7023d01ce04181d306220c2c012835706a2000c03982290446089c346823b074e21a4127873f2322161c9478035284a03bc8c1424fa576177c10f423b83a6093c03941e5847628a40b1831480e7020c0e983110616084c012835706a2000c369878b074e45f403985df25760fd4141827b0442089438d8fb7023e087c32e86a70d523f1439f87490bc2193499a936710662bfc079835d064a0c7c0f24325992a325c0368dfd1ad236fc6f38d7f058213249b2428385961bfc8c885251a4e48cc89d407380060d5c369878b03a60c2c012807327ae472c3d9407380e6074a0f2caeb21022bc2041c1e503a60c44185802506ae0d4400183230452088c113866908161a54062811f074e149443480831236160c3e78eb92849020e1c092bb0bbe155c041828f043e051c39f883315da2bc45639167046e243c192408383a2325439d87bb1d724d9c4198335010637f46b48dbf1bce34946bf84c924fa07141414335954a0f4c551411f9f72047c01c43238da61e2c33786aa83cb074c0f2824f86221a54245423b82ca08ec1274315943a34ea175cee11dae3b52147cb2715421c345a9428391022762127cea50856) (q (ReplayFast.packedGroup 6 0x291402e814f0eda30ac674897718c9053e91688ff122e231410b8973029e30840df8c26842f2b8462c8c5f037f169494f40c5965e1c345b34081808e13e4040806505e603140df821710be25644b3914b27f6086417842178ee634d456b8285094906fe52886e11116289a062c7730f4e1e940ed823d040e1e5448280c50e121c2c15084e1178604a69fd8b92818b1e5448688c5018a281460e929f184503163ca8903109e43443d280c5094204dc16940c5969e2dec47d8b7e8103019402384f900061d9c17e894f13d60bfc0ae824709160c3404080c5094a29444c18a03229608dc10c8f1702a24fec5d040c58ee634d44d880c912e64b0a040c70124b9011e02382710252007c18c8123000613e436380c501021e444468a45026a341402e8e2b040e06fa094c0030d8e09c40238035063204a427c813504ee17dc579898f042d09de3c887730ed2197413b872b15ae129452882859306280c0a5914b27f60f645bc427783b61e5c97c890508d223345eb8243177909c66ae8046837f2bbc3d581bf0f9206320dfc04d07e210bc674418d9996299460d414f84e22b42064cad9132502065fb8ae118ca31645d48c4b16a2054410c80a91c3d011e02380658d8e000a023c791063204d4a0183bd09f20324499815d198a091c13b86790ed214540238d05010210f4032843d09ae42fc57788891792304c32f8285071a10aa032d0bf095a0194298408196fa2ddc5a8859f0101011e023814f10be259c51a86e126264fec178414fa17e1cac56b8a5115960cfc0a74047a17e256402340c986321e441de84f9153e04d40018933028a3314123805301921c3c71585d9040e063426640c99266091c00187730e1e38ac2ec82070192063625793770e8e06fc23040c9840e1e5448288a515e6260c20c818d09ce07e40f58b5b019211a21dec1430a4e01d41e243a39eaa101c10e4385877a05e21aec7770e650d162cb89428683027442542db886e3a0a162c3bd0a8109161629094837f4f3c0df41fd92aa191a0dfc3450df506365968e99165505e68818e6e82430a9c9e88522810f182c0c6808681032d145b68b8916fa2ddc5c682f507b20fea03ec1bf0282154c1f683e1048a00e2032c07d1822306c6158c3100ca308203ecaef09ae0bd403e8cfd19f2513467584cf19b901f617a8aef09ae08dc1d1866506ba1354332823705ea2bbc12d842b1ac608642a388cb010201f40bc81fd109e237c3e082db0fca0cac3ab8121070a0d021aecaef19b233a41ae85171e710e8e6608cfb19da0e8c66f45898bf617e45dd458397ce0dec630456f9ace3cfa2b1cb710b6e1062273c4e71681157e1658d5c8aab28440014551966e2d3c3bc8550880f172c30d840713420c2c347455196962d344158b4885bb0b74513454ba1164e822a3c783046e28646b3454591ae359a16ec2dd1a6915065489449063114fe2de89bc8a731de417a927083f32aa45538aa503f22a8a252cac506f62b32173c71b01b60b9c167893d055212943a4442f885e332a298cc55189620fc632414f829e0dfc1be8b9c8a47372c18584ae8a4308640d9451996662e04a0d8aac8a2330844f38ad089ff279c67344f98d9a000a27bc2471a824ffa26ec5bd09b9139e59e8b3f03f22cea270c76b03d21e545b18b69120a145c97342d396320b4c58544dd8b562c2226dc5071e99135e26b8c210f0230ba26bc7830f0a33aa26acbd3178e2e645f78bdd17e20f643c184cf8a2e19fa266cb8316da2cd45be8b77155e2e240f586d889672f740548cac895b337c67e8c33198112863ca8905114a3a642348bd70e5e2ef2234c70b0e1a32a2222c1770fee2152142cc6917ee0a1462c443d99f233a4615820f046e054478a44378b7a16ac5ea442f87b232b2215c219077e359ca26428582a208dc142439b87362e0c5be859916ed10665bf8b6503d22dc2209c5ab19c510366ae8a6088172c842fe8cf687f71e1428b866110310fce66f860116410f9656185fd17c90f8e3e4840c87a72c742fe8cf087971db48cd420f841e33ea1e2c6bb1eb616ca1e1cbd3194a02a458343bf8d0a3a2c32f8cfc8747197c28b89dc86bf43cc8dc435d988233a219accd90b6233c2192c48b20e2114c2ee424b9aba050c12542c595ce016416241079a623a7c6b881651ded01060208106842f04a430282168647254c1b9431f807211cc21e4211827a050c01c83bd0421092e4e3824a862b1d3c0d942f1956618045cf42eb97f612b2174c94d0b3a16bc62b42dd8eea1de44ff42a18ea246743848b9c851f17fc627427192ee2c3a128d3c30c42158a127c7090e162efa126c13715ed092e03a85268473104c11c423b8bfe464a114cc6518561ee467442238b2e229a00cc2eb003205941b04217a7e24b1c2d64211828625ba107cc6504b62faa0fac18f0c1614ac23985f283e7337c61d8c5483db23f41f890a511a214c20f2c77f0f6a1ffc49441db83b61c243858bba83c3507c15341db979a1c3464f41d38c4e24420e8cc5926fe2f720e0c3ef129d06e667a861d19d506ce3b68fda83131cfc8e9837283032fc41bf8b2082b3318c1bd8be882734adc2f740ef99ba16c467a40e596060dfc5e740c38312020e1c98d2e80cb145c4e9402d8ec21d9c2c784470b2900963b08459088a275a001c24b00ca000c3a1908e802f) (ReplayFast.packedGroup 6 0x53c0808b67181632bc0018067150605242068cb727f61ac462282451971019e00184f9195e302c5b391f71206434464f85af0496019c62293fb11f6298c65b8ca90c321e2c20b8632849713e412f8c0b16ce47dc482885b0ed62bdc1258c4527520df452a93fb27e61c8c65b82590dae503465c410182020ccc0234101829e011c080804704ef1c6c84741d183a20bf443241d190ee42540c4c1b71f6d040600184f910fa21dc12c80a51512062412581d109f21e9c38281011635092e3ee887705da1c6c00184f9212a331402c857904f20dd20c4c8771512029443e8259000613e4122818903a307445548acf15b64fec10dc6c71631074643e93d105da13e412f800323ee242c46d8905114a4e9c5fa8c5b169e31442d786c7095e318422c81371e9a14dc39187550a09062627c87a702022aa456781d115b5040627c825f23ee241442d880903124fcc60b81011845062627c825f1012316c6288101826e07ac0d7406785f6019c0809316829f345c023414b862a34d2023d3a5008d052657b81bf1951011e00186c7008d03a60a8835c808f03a427c81490312000c68c8a7d0f26011c17d82b9018a1dac8fb814f120a240c47090d102960dfc5558a8f10d614620a5d1f7121a231448190d1120a23845978b310c0e052a0c4c14901d21dcc27c879323ee241446680031a3229f402382fb0c0e07e410d8189139608641e690e31b5a19743c885268313425417d81890006346453e91f7121a231448190d1120a23840a58be1157e20740df861917b236b42e1843f0b25052e84a82fb0f26052c54783cd1b5a1e441258be3158206fc5ed421b83f247dc48588db23fa1cac10d837f16322b3c358898f1635086e5cb8be70d62263c5f441f9931e42fa0f4cda90811052607481299bfe000a074c2850ee613e409485630b7a13e42b18149018a16348fb89051a321dac0f4941b091e03a40fc41e9965207a4595414989f216340a780c523ee241468c876b0af22cbca0d837b155203a60748550825347dc48288cd050a13e43c981290af215bc10441298ee634640018425050a05248fb8905043604a407488cd04ee2f3c6298839091d09de6b38b9527f62e7a094cd19000610940a491f7120a1cbc07488cd025220e45e1848f188d04a66b38129173903a688580e92129086e27c828504be1dcc68c8003084a05248fb890b11b6085416e82770436346488580e99ac20bec001870f01d20e7c13c4277850a13e412f87731a32000c2128149042a0b748fb890b11b6425410dc58304360dec5fa86b102b2091e387908e84372e5c9fd8ba2842b1c048474149a3ee241427c8793008e2bcc49982fb212a091c0c481352806052429f857904663cfa0a4caf323ee2434462890b11b6241446684f905420b4c0ed82dd04ee039432f91c11ace452c1288a5d172a2eec4d5821b042a07ac28283cf0c9208fc39484e902910b4e57991f7121a2314481884f1216236c48288a509f214dc397853d0eaa1d6417890e304322efc52e8b9305a62f0a178caf309f2093c38580c90cfa29745e18505046e391c78381eb0e5222ec258864885430a8466681db1602293c5ad42a195e647dc48288a50a6e4be429e87550eb20ec415082dd14ae283c8fb890d118a0944481884f1216236c482876b05e2506c4af895b159e141411b87290d4a0c9c20487b111023b049f5913085e347dc481884f1216236c55e82d3172d0a868fb890d118a240c427890b11b60a8457b8cb7181632bc169c2370a0a266c40e42a18e1a11fc55e8a2117bd0a1600182850c22142c32b8619144a0e041d38743264d0a1668c84f90f26011c4999095198a000c715850b05f61e4c33c928f0c0a09c43c887690bd2195a13cc38107260e448ba85072581031604080c484ef09dc0a5883884ef23347e792a50d0e2dd410c8bce84e3142c135c6051e1908be07d8dae845b26bc57d93a91891063602c818c84530c041c78a750fda0c8a10bc603091906360f0832f01b609e201fc26b007d012e2e38730808f011c27c804a81931c243858b9281031c243858b2880971dcc117800323ee240c427818d009612940648081070e295417a878b082e289429c83270e4618640a3822d0b2a1d8c35f40c9a3ee241446680c915ae085c5ce85b70e5d085e1bf89cb07b22b52064c7a723ee241446680030b8610345018e0f2549012e0c691f7120a216c4668773042e34d4064822912ce012c4d842298ee634d42fb91f7120a216c1c391eb123e2892064c0c90452149431385c70096359c87f885e842f42fc384870b173a2e4c9f993fb04b242745e1418da3ee240c3b98a51042e34d485f818d03a22e5c3868c0a83a30e1c0e8422f9306053c00187a50bee25645158dad079a10340a589a884532e743018ab2842f30943708973144507468fb8903109e241442d9249144a132c3b986d527f60bd49f9832704b208bc84e8e4d0e1a32da0c6cc450e1a2e8a0a7c77323ee34d448280c5233a1c245944081894a4fec5014047810213e40a7804700ba2bbc5228d05122e22ac138876505e61d9c02e8aef148a341448b88ab0f56218c3e4930b031a14441c393f323d647444918329045209640bf86190e464f6410b85ef040e1eb404586f903a109c65708c5513ce316210bc6050bdd053e27c8081008e0bf43b38003129e))))) (q (q (q (ReplayFast.packedGroup 6 0x35f40b28f00868f26cc2a74317a036131c81143158ba20d52178d24b26c20dc2116c78f04590b761e683ca82af1e3c17c93a5000616ec2e38157069a0d243788c39072a183419641918f1a064216ac6c70b750ae61ff93a5048208ac37f82050c3d080e3b6873883ff0be4101916103fe088491b42b391ce45540df42798c3a1df44f191d083db1db40f642519f56232a101c2f904a2080c18b82cb257245dc8fd834b01d6056a128c2f9246e458409f813b24da4ae2101c37903ff07fc9b08203257107fe1a5834903fe009a0abc39702ae0d1a11fc259108d08f639287a7078a2a140fe4229a23a1e3c114422d860a4e1a10accd303d62c1a104cbe503d62b0a0fccf850f6d07de1cb83a483cf33d42fd8cbe83c33f1c1ba41d38c0a18a48488cfe838716245ff8bca8273181c09c41c1a442078209cc51f027106860898490832344b409192b882fb09f426d415381d603b439a40e5871e36c2053c0e50ec6029a08cc0030f26019c08c861101c61554788850b14d20f9c06689c903f600944b883111b46345c060411980ce04642cb93b10232000c0fd8025042625ec384914b0d8e082208cc00300ce04644f78a830ee61e5448288cd042a185428f8a6e8233019c123806703f60094109800304ee47dc48288cd0ee6255c58a867b217e35844b2872b0d8e04620a7c6110dea3b6c14f92291f95047e72781c28233319c1bd8bec81f70fbc03b40e588e24312053c61708e20b546f5818f0322029a067c5bd0b6e313a064c70b0a4102d623786090c4e3f0c0e9408588e2021408c8763016902060fb832680cf07ec033407f8a3e0b5481387232639019e0678025042603243d3914b0f52000c2128081044a088403f814f0eda1dcc8fb90e3120a243432e87550cc2233411688c5147a28ec6598c0f197a1a1c17d811f1956276c953861d0b460e241c586410c86019c2b440cf8102009410980c90f4e452c3d4800300fe1db43b991f721c6241448190d1019e1b1c17840c9804a084c0a780e5029617dc4c780c881cb020413d8025042601fc0a787a50e0603945b58773147628e46598c0f15f601943cb88031216243411b865f105e236c46286a304aa095c39187270e5203fc7a691b109c6188c0f3864481cb000c36380e506660202072c17d038200946a091f70e02000c040827b00fe053c1ff831101ca054c07d8ca112f6068207dd1f7121a231448288a510121e94212827b0b5e094409b81eb0a7a06bc32480fb28860d3a0d0c90d118a242c46d87a5046e197c28287231e9a138c4c684590c9239640d08ebc82a747dc48688c5120a229440487a51412301c09b9169037e07ac0d4823f0a7a188c0d78649023a054c3f7834e81cb0bb43ee8003004a089429f8ac915f24fec0728ad482fb07048fb890d118a1fdc4828809119a1e940018425004a020413d821300fe2a8c5b48b610cbe16bc34183db026e07ac0d7817d0c9203ec69b834e83831c0400180250102089403f814f145a2d946048c9d19620bb49fd8c430b6e039613c82dc819300941098f2f135d020633d806500fe053c064808101ca0094109872b22960c52072c60703f1032601282130f4e452c11e4081829e2bcc03f8081004a084c8fb872b12162434385824f0192076c41788db118a2adc4d189a7178616bc377823704a21ca4906825701fe46c4311916881032a8c15c8b2901020aca067c71505f63c8413480ce80ff053c07281c10e36009438482130ee647dc8a5807f120a1984466868707b2497420980028383263c2fb8709004a084c8fb872b22962414466868707b2181c00186c705da1f7438d80030382082417d82791e410396072802500061c240a7879304261dcc8fb807f120a197433088cd135e1a1c39583cd07b22b2c20382fb0a3e1da43038dad0d8e1e42072c98f0bee1c3c01282130e1247dc395914b120a233434383d924ba000c36380e485e32be49d48c46847b2f0c1bf8af8829f345c012823d0006053c1098e2b06ba052c6ff82f086bb0094109877306ba438c1bf866117890bc64b38a3512b24c4c17841c196060df4629414f877a1de40018709004a084c8a5807f0f2e198448288cd0d0e0f341ec814f07f6052c20682210fba08940e084138d8e336a206c0031aee101e5718b0487f735dc51a414fa296000c387898f0d8e1d2c2fb814b029e03921e7c2fb22490f164b2899111950ef600180250d8e084c3b983bd0e1201fc8a5866118590ef63b9870f0e961c248a58797183224141ec938e876347f439542d3860e0b4a1c6c5c309c906360c6938086eb0f6429d435d8ee62bec551930f156d0a4610c8290867f18344c74323995e1c345ef4315996217f457c42ff815238ba178cab90bfe180455b42dd844e3822169c6770ab10a863038c1e850b181c5f9424b806a2522105c76710e107463be87da8313167c1054149820a43b2090c2ed138503de0e280f680cf04146b54025804a019a023c5bd082500960238025029221dc176871b0e9204840e881890631048643b810d066202fc84a802110c900960238333000621dc0a782ed0ca2263c38d91f7120643449d2877309f21e4c0a4874908b2127c22e86c706320bcc0128207024210642a884e709c223ec5b7414f8a163d340a4c723020349241c093a280cf4e948fb890d118a242c46d804709f2) (ReplayFast.packedGroup 6 0x3f4a0dcc1cf2035053e0cd85eb1ee104460138f16815f02bc39d9024815f04446cd8f99029e40840579023022751040b7857713023ad2057c14f204202bc089900f0e4604446cd8069021a39547cc80d90996072c763887b08b206e4519811101ba0364a20857b1ce106e66cd8f99288205bc75a80270aae15ec180901a829f0444081cf99017b05d46cd40af8222366c7cc80ef029e406c2648113201e0adc0888d9b00d2043472a80951f3203cc22680bd0372484c3eb80af0205070e0138eb4815f018c01e869503421bfc13d80af1be211dc75a8549075d040e04a8d9b00d2231c422900f1b16040c7e941b99f32072c811864f0ac102f67cc80bd0396071c81185771e2d02f60a7901b0992044c80782b70e4604446cd8069021a395404a8f9901e6036406a9213118e1f5c42280bd02de510405381031d6a15c42be81551fa6440c18787b2817b11340888d9b021a395401e8f99022603cc06a8d8b0d2a018c0d080350dfe02f413d86d3015637c475a85090b8a065c89541a187f2175423b83d51d69053e088843b029e15eca20414f8222366c7cc80ef82ea408205acd9b203e18e421a91f12031029e7cc8d9b288205bc42b8eb4810f053c043879301de17dc7b1825f03722414466898f0b1a502458a4087810e07ec7f04087814e17dc0a78f6306ae000c364883907ea02d4077827b010e062c0ad858d0f46097c0ff865f1ace279427b88cb05ea1e0c11b87c10342070c2ff8517194d070e0d08c35198506862fc85fb186a326a0a7d14f0169029e05a80a7229e17dc05a87af01de09ec0c5814f07ba35840c78df305f60e441ab8711283a1ff2053c0ef04f602d47f080a7034106e68fb8fe0834331542fc8c5e814f029c6b0414f829e0a3c621414f8bf22ff2077c5f71f6e02d48a781c2816b134c579404d809a1c6c847804d2746013405a8c6909f21ebc67c82fb00062a541c8839305da141c3a4872301de084c112822103420a5c0a7815706ed068605a8c69009a1b6c6a4825903fa33f20abc193063d053e02680b518d203bc14b82ed152a0e4c00183910a0e1d247b481fb127903be02682ed09f22a5405a8c690726000c1c885070e921c8c1c08cf901de30bc3bf8651054e08fc67e40b589f2013405a833319b902d602680b50e2a1bd467a85f919f21db40778c2f00e2423c65f8b1f0e120df4a0788ff0e4621645d7835c816b055c05a8cdd19fa33e4026871b029e217449481a106fa423c58f41a181de30bc1c3877f28624fca0abc0b519ba33e467e8703009a0bb438d814f111e238c3ab86df04b21c8c1548f4d014a1b4c281850b197e2a4c0f3848c829f013438d88cf22a6506465f40b5866601361fd814f009a2c7c05a8cf50bfa2fbc1bf870d0152000c0f586cd19f21db410187ab118220440df81af19d604d42e19070829f02d467a8cdd0ede013458f85fd17de0dfc09b81eb03f632fc3868af48253245c09b81eb1c8502d6001812919d6053c67c8bb119ba2fbc0268b1f20ae32fc054870d0c021dbc1bf8137016a05fc52440b5800604a4675814f19f22ec466e804d163e2fbc05a9057197e1c3430085c706fe2a5469780830722100c32c8381176233743b780ef185e1dfc97740b5800604a4675814f19f201342e391cf0c4e149437a80b5104e08e4388896a829f013418a8bee825303bc6178003009a2c7c285812919ba38c430c8d38809b2fbc0a7804d06f631a400183bd044501360a780030c2241640ab813517de053c0fd8cbf0aaa33742ff870d0006165c2e3804d19d5055e0778c2f17de053c0fd855519ba32fc00186111b4606ec028873f02ce165c2e38ceb0a2e1ebc0ab8cfd031e31a417a80d1070e21744298a0c82af1c4411d8cf8829f33d45f780ef185e000c1238cfd1ac231a44e8838701a233744318635125e06e40fc40898006050431a808881df0a4c2028c69152a103c66e876f06a24e940778157029e0e941d481f71f0a2fbc1c0839503424c9c0fd837b1ade1c0465f8619082903be2078cdd19ea17e407793a505264eac09d835104622a5430587af0e0230dc67589310571103e1708293852610361a883fe85274e9410993ab06a207ec65f8b1f17de500c0548d0705260b641d4440786a24e94100829525a20e82202c2f1071e29d41a893a5052a0e8218acb1f062a0fee0fd8cbe862b2e2c10c80031c56181467e90591bfe165c31d8cdc84474cac6b087ad0e2e33e4111905883ff0d4c3c4800307ea1b2418a81fe87eb126400143af8d2a0fd21adc3af08fa0d6c97d80ac87df03b4374851282671d8c3b2813287bb0bc46b043019ef2103c842869f20310bc653a826f0602410c1ee82f106a20fbca0e43dd8cde1e34a0a830120860e3c1a8862b0ed210141ee43ef8cd20d449d284c513490f9e0f184de878b1c9438183c487970e1c3f24339870e0ce21dec611131d0b7e25b8b988207040c14482de86e315ec0ae43238646091c1b84323a6d60c8a1dbc41d0d6624842bf83b6864718444c78a4300b6017c5889348849f093c19143719ac24d221aec71b05da0aa443e8f4d0df612544c643558b3218742fc851711ba4cbc493892d114a23149678998869f08645a2421f8c0a19520b9c4b908f224520b3c21f02e60d3c0b381711a850d3e0b989f31a550d3636880028697036441043499d56)) (q (ReplayFast.packedGroup 6 0x12e4756400b82123954057901f00124064240800520423e6431f804501e639d43ef88a109e90026004901b000203741dc8441076d00260848e551f3200148108001015e407c06a800b2032015c004847708f640742f393c50bd63dc40cd81c50056060c08b811d00ee3c5c2c394748057201445088ec801302bc80f84bb1f32042472a80052042000402280d915ca226c44c887b110a1f5c1ea8eb5004e002420485570aba0442013c1091caa01047cc400b9f32042472a8045015e407c079848100922b9444d889910f621cc3eb939b005614cc0568f170a5e3ad40cb8a76800b0004005901b004e395402180ab203202bc80f8481021e403c0228005204a1bf444c87d703410016057901f09020eb402280531ee217ac80e82750aae0012029c0af203e12047cc804501e6066c07b8497022e046c2978eb50822014c0a240ab9eda010a002cf99015e407c25d804501e6158431b84ed1132469444287d7008213041ea8005203a3ad42f5814f13023dc40e6818280870034000404181e602b426081e6804f0004084800c802315dc0b48f16801b3e640898d9a8017000406e8573088e32647684001800202bc80f90230c7a3e62000d0230002406c0058e551f32025403780af203e01140a4800d015e407c25e80111b36043c80782b50562405c80180bd113222143eb8027203a0ecc23d8464804f02bc80f80f301b61bcc01380f91fa60804773812b04f60dbc0e780b0804f11dc240890107764062008c1cb001a1c8c057901f097a01140798d0d007a00443ec889b116e13b423b847b09061214240901d20320eec4809003057618943be8923050e068c055401180f20114057901f01b2035443d8175288205bc05390211d6a048c01385570f1e15c470e83ab106a48da006d025001a403c0878d9b1f3201bc02280af203e0044489889b0e52011406c887b1b8e23d42ab8f1702de070a008cf99012a02bc80f80450291003604a806f015e407c02282b702923e62005c001203601bc8118045015e407c085900f1f32002c80e809b001a409415b8148801b40741d98f990216403c0848d9b00de02bc80f9023097a0114079872300224064006847709da22644429384802312f4021817308f23b3c44d889902be094c439888505620f7c0fe8894801b407404d8f990216403c03780af203e0114006900305620522006c10b021202bc80f800d00220a5c1918a808023366c6c580411fa5002e005800d8fa62284006400b815e407c25e804501e6002c279400d808a02bc80f84bd0169002e7cc810900de02bc80f84bd008a03cc44d889710f6002c0068261002251047b884090aae4dc2005c10b201e04246cd80af203e037415b82b1204a400c379800b08ea00dc1d5812b11e61a6419b400b8216403c1589003056e40940848d9b015e02e480f4001815e407c81184bd0002002c80e83c1018e3954084810b1b36403c15b82b1017a4094801889b1202476405cc0b909360b4480c8d8b0195031e81180af203e12f406387df114202f2063d0230002002c80e83c101aa031c6cd810f201e3e6415b82b1204a400c480847701f20f543048fd31d6a4fc410089be818f3e64063816f1d69073e0cd8f70818f3e6403c80d9039d002e057901f097a03640638899110a1f5c005900f0216043c72a8f991b3611ec1ea8eb5039f05d4a2090210af6009a005c0af203e0adc812881f0015031e02280af203e03cc276847b1caa042c902900e800302bc80f9023097a000472a8109017a366c0348f99015e407c25e80f3112e09840ba94411ee2395c81040bd808a02bc80f80b581e613ca000c0af203e408c25e804501e6037404a80011e2e01ac0ea88c70fd6225c45e84ed0902406431285570ab63a24810400180023e62005c1cf2031000604a80af203e408c25e804501b602d42ab80bd10da003403480010016366c087900f018e407423d822f08ce09ec14482810daa3f4c7739002818f01a46cd844b08a102f602280af203e03cc06e889709da120423d9019203a3a242289021088202f205ad02303960254057901f097a03cc97a8045015e01a46cd844b1426285c2bd8658808b02bc80f80dd084a01148108439086610b46cd90192036043c08483b9039e403c72a8f990836409431f8557056e07fc81180c70396248405a858100d63c5a0ffc0af203e0114810842d203610cc80c84251f3211540fcc16b1e2d079e0a7901c818f02bc80f8045204210cc80c84391b36015c216901b0772043c10183a0816b02bc80f84bd012a03cc97a404583ce1094057901f01ba01140e780c70d5e40642bd8573016a20ec78b9023021e042480e8689118601ac8078e551f3206843ea886d001a225415886d524d2400a022c1e7084a037481281f9204607fc80c8e890af63c5c03581d5008a5102101c0d901b60354184857507390116057901f097e03cc0878109201e39547cc82b7012a1f0c02241ff83f2408c057901f097e03cc21a8d9b021e04248078e551f3212040d0863d09e107e6057901f097e079c21280f301ba03646ef94070ae6406480e841b086a026c23c80351b36043c0848fd11f32403c72a8f1703420adc03581c70f85079e21280af203e18e480d842726e64062022c057034211dc23d901d077601141fb85491d69068607c91e11fa501160d080450d2a) (q (ReplayFast.packedGroup 6 0x14a418280d51eee092a06ac3531f0248ba069cbdd02322f5a058c2430eaa02c2057c0d31aaa0922023d261243e0ab2022c0450f26081c02386050b6a165c8fb890321a2142c329861923161b1c44440458006165c838804509ca271c30383eb01aa291c0128311015d03562cb84e5079a3d0c023c0450b2e011c66484e500060fac06a85ab19cd03568fb8905119a13948388061138e0f84150812500720fac1e68025044230549c540458b2e038406a86090b2e1e4c10385b50a0203bc445871d07d21b0c02240ef81de1dcc03387030cc2438c079c213274903be3c982070b6a14042cb873081ab165c06a40e19992035676680028197147c6c440278582009a064cb9702322e62063c5a5117d02f617c835100064e943c682cb05aa4ae205cc51d2206084205ac2f1045102c62ff837480fb185403e40af889e0ea2056c2d705cd00fe070803e81570be44b040a78af20cd2052c5fd035100461bd801081470e1c9f987b504b21c8c1ae409da526309a047cd6711ae1ac2046c34d18be13e462d8119274a084c8fb8905119a191c62e88a5275604d41a889f7131e1c3c15c85f718ae3a6492e8014807b0dfc01e407989ee00a2037c84f1195017e2598b0e80af31640a88bf680a730f4672402b80562e62028c2f10231012637788d72549011625a926105d5010e285800280831c1c395403d8c061c3447b403182164d8a015c34f185500168859073224a04940024029846e0002013cf050d3e4e5443f401580061b4427c8ccd19a6046400a840d1795006e27b8000802319943928010802b021c5b884f9199a1c2c10c834d19a604643b9814b261e0dec66882f1189d004e32f80c880231c1c12d82f50671003666f81371641002e1b792d080132a243748050800b051402f910a80033e6400080051b36002478b816321363ad2004c0051b360004004800d203e002c000880120324dc42ab8e5708be4784255901b1d3a3f4c8078e5505120db2006c00523be366a005d02102e223c475a4009800a366c00080091d6a05c481090fd1eda40647b88eb50332485c811800d084a116c224901f062e041431e800b24c23952006c001011d00260028d9b000223c2002c07902de05d4a208eb52042048c0069023000a00242bd837102b6064407691bf279e108480c901d0886130c80f400980f25104646801100f205d4810800d062e001481181cb02de3ad4a20812301fa01a4053815b0f1e155c2b893390026395404e80590e42027480d83132206221c915829d0f66400c80790191466002463d40138246056c99c85710f1e3dc481180fd007a066c00980a5062604fc9da8015037a00c40518617203a0d6c34683fd2031005688188350f660f2480c835b2039004e5178c38802301e40ba9021001a0c5c0029023039605bc75a9441024603f40348001013e076439f93710d72155c0098e55012a00440cb81eb032a44cc1cc900325ea189415e88b9204a227404684d9203e18e480e847b09d9004e04f8eef03620e64236832e80234dc42b8873f024601e401e85570f1e027c80d83132206017c49887b324564064519827b0d363de2002c2f90009002643d8f78800b001472a876100f205d4810800d02de3ad4a2081230e7e4ef41b88f710aae0c5c0cd8633203601e41878fd30012406451983ad081221e43eb926f1cea403c3a3901e80131d943b08549092500163b2876100f205d4810800d2046072c0b78eb52882048c07e80690002016400281df03b23dc417c93bd06e2002405f830f12fa0bec2cd85490b863f24519802880130c5c80d8557012e405c02c809d032e06dc004820d00720eac008840910f6472415a82c3201e129c81240118002109431c8a332222128c1f74009a036025c80182bb1d9651f43f48015002621ec90d825d081209ec31c91111465001617c80a6800300240088f71000239540cd8f98800300140008767002217bc30487ad0bea3dc4004819701aa3e640cc8eb500b2500c18782fb0b9e0bf4239818c802300040048197069500260048f988017120497e8e748013001481180af203e219c0029023015e407c02294d7102d001600480111f32000406c81091caa009c0059019015e407c0848e55002200040028f99003639d43ea87fb005605840988f1720ca3dc2015c10f0741004600481970016406402280af203e043c084900f1caa120473a87df11421bf42089024801700440054027833620847b8401b8392071c80b81611e2d00467cc800500021d943b080d902d6006c78b4009800a00043b2876101b2006ca20400580123e64002901b0ae616140fc9020800b001480c81091caa0124057901f0902155c4498879110a1f5c0134009800a4064057901f1b36004480d94410aee408430980091ca900462b9858502d90016057901f000a12fc25d81b920490016002800ba0423db40064005800a040c2cb80010ec21d9c06a8057001616441dc83090aea45fa005c0010ec21d9c19e812d0b0a44ea002cf99202e00146cd805700163db4810400b800a366c087900f056a002472a80950aae000402280af203e036406a817102d63ad478b858510ae406c2ba806f075607a2004c1091b363e64002c01101dd00067cc80011b3600140774001800a40840008045015e407c07981091caa3e6431f800920321204005814f203a) (ReplayFast.packedGroup 6 0x91c6b04109800609dc31a8f11007633c206ec6051f6e07ec52240a18dd2505c63280998c22263c1528098802f32ec2fd8beb148a0284615801715de000c31a87d119d1005e615877f070e0dec00b81d123a205fc305937919d10286170803a8133062c67d8359151a026406e812f06a215b204ccbeb151a010c6b7862908ae028404c8c2a814f07ec2a5403b83f6291465d8cd90bf22bbc5f5803b163a02a41bf8128807700ec30e8ce90c32291466c85f915de2fac084860b26523194244846306f605fc47f885911be263c67d820f0dc61ec41b2403b97d62bbc66c85f90c6e029c5228155163a182c01d8c6506f623ac493898f000633ec8c5809282ab0dfc4c3403b8c6e00ea084c6190c3a3914674403b831e2a346b081f5021200ec843414f844224ca0a5c2b7058209520a4cd971b1e1a7c416414588c2000a09ec0d304120f947f68be482730d9c09c413185f20d440c8412d870247ca04cc011013104ae9528092824f1c6c08ec7dd0239049604a809280830dec02041238b6e04dc8508487000d04761a880030f5e07bc0568381072e492428393ae82371c8c0c983b4822f093464f411382260884112871b05f60ddc778943f1b0e1ebc00182ed0722141c15486c71e9a06d40fd90b500fe3da2089c71b05f60ddc84a82a705560bbc0d881fb065d04461ec81ec821f04dc159410b918206fa084c3071bf5041632f866519f500e601c88c6820700e43de40fd807246c207cccc1178e096c62540f7a60a0c62024c7030e4a0122077c75923e5038614c8a428187038c00180c30a1a13ec2e986eb074d033e0a88c3081771c3c3858d67009a4274396825926061d2204dc76f1cc50266032804c812f0dfc00940958d62236446d88e112562a3a049c6c70099014631087271ead00e601c91f7019d00e606789051206233445288e121a213e40fd809302323c6c1a880391c56009c1ff80508073033c08c93ab026a4e94109824114761c24058803912ca294c11580bb0a3e0c0a049c00311c2216c404809b013203844fd80ef13be024c07b8a8681274eac09a83510126025c04a870f131e38ac92e908f0bee29c415c8a4d12be06b45008a5e81c3033c3b981fb146223843b582fb01f22a1c387898f1c56423c0708a7112be1a744dc40f98006026c04c80f78dce1b1c05d40b994ea0a5405c8ee681df025c04c83688073024c04b809b04820d4417c93a52756088410989650d0202ec32e878d0ed200e41058f7a80731e3409383c70071014633d80cf012e025404c89c100a209041a893a52756290c72d8f751dde06c48c040e585f60386134871520963c842f2838112961bea067c34d01de033c07289970e0203dc54b80e112da3c6c474884301f21c6c4e240f9812a02641bf829081ef1c3c077c6f5019d038607086e9019d038606780ef152e27144cb855514b203dc4658f811516086468880e081ef237c78d80e481df0ef406740e59f022a2a067c34d019e25b4305898f14fe07ec52085fb019e25b4305809b01322a5c7b187af15161c6c40a8ed3138a0dec50540cf94fe07ec52080cf138a03942fe809b012a0ccc27c8a5915162bbc1ec8217111e224446788fd28324a941be8a97017609fc50540e5800607ec52087090d9a2a2a067c0cf0e1a03860fd8a40819f0dfc2fe8097012a033c52c876f0f5620443a640cf800617f404b80950c0e07ac0d5881111921eac0df876d14d650ac545407f84d2055c8254067a74a09045218a74804f01fc08c82e1004e04648fb8905119a01fc033870b04f619ec3b580250426452c34383cd00064eac1a882f9279a02d4067838d0321033e5018af925c62c4a013c119063a1dcc03f80670e1609ec33d80cf274a000c9d5835104820be410993cd045610947f4914b21c6064400081f109ba2c3458987550cc64a9c30e80270ad1033e08c82e100ff046413d867b274a4eac1a8824104264f345218a75026a0be403f80870e161dcc8fb872b21c6452c482837b0eaa229417485370322314a03fc0870e1609ec33d81190f1e4e9400193ab06a209043158213279a04d4072822b0702081403f914b06f6033c3cd9081120a1d54452853718a6105c86b407f8ee6021c3858d3480cf065c03380f3032e019c1bf870b04f619ec0a580e10c0617f417c800327560d4412093cd0456081477480870bee019c8a5874f0cc21e5c48288cd0d0e0f346d68191196201fc67940e1a74a019a06ac5b70b562dba05cc391074d02861ca819c809f0d7c1a440358d7a189c9558658803f007c02782f901de000c1c6878f0a3a440c2e18385128605544e387b2803f02e431a80b9006a170c17c804f0f1e1474303854d06860f8400f8e33014203dc3398565068102860278fe901de0be43c7851d1c661c6c07040358b863fa407782f9009e1e3c28e930701aa17c4719931f0f5a0fb401a80a112a2038205cc2f906321c6c17c8e3301f2028407780b9057e19cc36940f985f238cc07780b90ce21b4a07bc51d003e1e62077c2f9034e0be4719871f044e028449240b98c0e0be497685c50f1e13444e380b881c319e40bc8021038103561f085f0809f4eac28e935b0cea19dc3ee82be806b4eac00fc01f02aa1e3c01a843f275900d6229801f806a007c09e83d6803f007c2948155060a00d43c780d50fe608b42b3804e81ab)))) (q (q (ReplayFast.packedGroup 6 0x31841be8a5505ea0e1c9f993c3010101060fd8045004e0104032803d0ed647dc4828051049e015411b8b1917ce1a7465b4055807a0144380802700ca47dc48288a5004a4354109801b241a0c4492e81db00aa1c341468117000d015601290d5004e2f040918abc80a3009c020806523ee242c417803d004a43546a0821323fa01143958a57141e014411b801b241a095c188806901fe015455e881d0b7a188c07e814b071245d202ac28b000e05bc71d40458ee6009c5cb8c0b159e288c38687be808338ac0194019948609b437680550806006201ac225004900ce27c803300ce01ac050872a806701040228033004e07ec8fe82350b8200d2022c04100d607ec01286ff050a0114035804103f600cc01282cb00f6186495f821d23c61dc452187951de2240c1c087ca80f7010443a809f00d600cc02081fb004a1bfc16590bf00ce009c23a80ed032a00dc1d84067808201ac01980270f2629446c3800323ee07ec2028903004a028c868873f006e01ec52b8a431de20e048b189db0c3221d47f3806701a60dfc58540678b86164a020c033018a00f403580b1016e021c013806716362af402091f715b6241448182fb11c2434454780651631019e04380270ed603248fb890500ce23aa064c087004e1cac528837f05f62fa45cb809500ca2f9a062c06b014102de1388002816301ac0198027016203140338c15008a289c01380b6818b021c01380450142289c033c06714a102c6019806b007a009c0588a4f135a1cac05bc1fb0dc102c60138003008a286c3ca890b11b6241445280b701622c6a05bc0270c0202dc1bf872b0e0e13fa05bc9e717ad01ae01980b700d61c6c3d78609004a4e8c8bf80ad2346048205bc7dd000604043918f4d09fa143c2e993a281632b3c358821a80d7049c019c06b054a00cc05882a50dd2038c0c5800306a2142c01d86290ad902c6058806b0c2204bc37480cd03f600944b8831101823f2a058c06b0c223edc8a7818f01470f3c012406b84ee01ac050c70122a642fa035c06b1ac2000c3c98027007a026404385790e561e6c0ac890b11b61b1c013879301420dec06493fb17cd02865fa86b118c102660a08635064901ae1708793004e15e49d593a504820d4409d822b03ee448401782b90bb2056c08f403d89f2009c3b981fb013200945548b67131601ac01e876b23ee2414481869d21a22cbc17d822501422e1c77f904b0702046c3da40a180d6009c0fd91f7120a0bec5b3890321a223840018705151e1b1c5c24099813201ac01e80270546186430e8e4516f502662de803c80d713e40358027169e02640138aa9007a07ec5b385fb0ee616f41638333018902660018027169e18d45bd80f505c22d02035c03d0c6e009c043806b09f22aa45a78b7303f600f42d78099144e09dc0624099804e0dec13b8b2e80d7009c035837d013101ae013806b013313e45a7406b832e00f431b8087004e1dac03585af09f21dcc3cd8a27120a240c42d90d103f62d9c0629423081a2e1c0518b4080d7009c27c8b72807b01ac7c0802701322aa48fb8907007a345c5974099804e3e04001850b0dd215547888d6f013203545b98b7b0c322d0428b80e880d7000c01386cd16fd00f6013876b007a07ec5b34027823207ec012802705da48a49d54027823219ec03580270133000c9d283510a160b2c01d861913c62892035c1190cf64e9412083510596290c035870f09521c8c4f1924880d7046433d93a50482290c53a806b174e02645e882e103f62b0485f93a71789026608c93ab026a01ac8fb8905114a233405881fb178901ae08c91f7120a2334079864680770d446b78dc515d100a603589e914f6299c3e68a06802f00ec6748099185600a463282f5070e005c4bc8cf0802f1bd4380802918ca005c58e837d12ee062466c409986a2026497486f481334eac09a8351002e00a41d28381072e04e44054079a74a0d449d582f900060b540c8403b8a4a00ec615878f274a0904206922a807700a46328017163a0df45c48003070e0bd403c804d0fca08dc42887c910b624bc138836327e633c40bf825922b6079430c87230e4a28bc67d835d007501e60148c6505ea0e1c3bf8525002e2c74001878b082e285467883d303d601e430c90ff0b1616542cb8cd9028e04dc222832880f31dfc3e28861028e0d1201fc31d00f100a6014803e80f301e4026403f802e00fa014c1fb0051024e1528a448107218c0a6403f963a2fac1bf82fb151a00fc04181fb19e20f4c65d81eb007602a492e807b0abe1c3c67d8093026a06bc40688071022239486888c9151e06fc026895119d1024e01f8cf10076181c28f8347000500a65c482fb00060264189840518562e3c0148092813300fc6788017163a07ac5c4835101320bb4089887727a22a24166409986a230ac110822517122a3400b808305f6000c03f812519f500fe5468099006f147c001894f00f617344598263006e036c01f409999b203743028017163a3edc5f5837f0006005c58e8271031233a2044c13713ce167c456408385f607ec2a58a45048a09a48258221044a055a00bc277010633c400b80890075020e0508c2b0efe09dc084855519d233640a8859f0a2e0264632818f0106421c8318df30186074c09a82cf1ade02dc30c8cbb0ad617fc97988b0802f09dc678801718ca) (ReplayFast.packedGroup 6 0x186402d80588033000c1a680cb001204d49d5802301ba425417d8d2f1de2480c14f82950e7e27540648e5f0031016604c807900b2018c17a87c502c6342a031c05925c9013e715800a808724dc0684023826a000c1a68023001204dc04f93ab006a029c7c08e2b002e002c047802c80331c4407080630031008e1a680288013010c308898f1f021ba409a8da30376049409383a9074e0a9485f800903ba038c31b8731083e0304010802312e202cc963846b228e46b400b862901e20abc09a8003020e013c363844727f235940269265113e213417182e5043204a416640c1826a18440dd818f026a049409383a71b461ba415280c0825305bc0a440c181824eac8bf41278c2206ec0ee80e30c5210a2092c6111271032e09a80cb0005048e30385ec823f10942774113884a13aa01dc03b000503fe09893aa81db17e461b40bf8bfe078205cc0b92749016e076805b017e000c19f899e81db016c05f80e9938e00da06dc98f0015036610c8066817f03fc152805b83f603a202cc099070e01e2023cd67009900b6363804c8053000c007c3330052002c02c805b04ca02fc2dc826909f2005c363804d0cbe263c176871b008e4e8c1c0800f0c1e38140338081018a1c8c19d400f801e00a400593a300e200b2023c029001638ac23b800f274600b6014800b00b2016c13280bf01da1b1c3ee82ed09f21c6c1f3906b0862011c0168f310d42081c0b3811f0662061a016c7490de617d4a12875f0ece14ac2ec8423058a0512007c0290016016402d8265017e03b44c787dd05da1c6c1d3804707ce41ac1d4800f030e06dc18c8167005a1762007c2970622003a05fc7dd02f901d604b806700661c2401e405b817e16e417680290016477408980bf01da03ac905805b00b2263c3ee80d9093a1f3c9d1906b23da48a403a40d985da016438d8277127901d60998074817f0164014800b0fba09f413b835c80b301649d183ff02260d448bf40598052002c13480d901b60ffc1a8839d274500a60fd86d50fba0bb438d80291e9a13f42878277127a0ccc0a78283274500a636386d505da1c8c9d182d70752054c7b4835109f2005c1ce82fb1f6e044c12c81fd04260c6443b8059036e02fa012c025005100fe012803e802f009400b4053804a014a090c02502790416012810481f3009407c40bb804a02ea08ec025078500ae012802a813b009404e405f804a017a02bc02500ad046e01282de809b00940264119804a0d3a08bc025041104460128214821b00940f94109804a287a02ec02500b90406012832081ff009468240fd804a291207ac025080103a6012922c81cb00944f640dd804a296a06bc025199503560128c2081a7009462c40cf804a3392064c025194903160128c10818700945e340b1804a32b2056c0251969029e0128aae8147009457e40a1804a2c5a04fc025158502660128c1a812f00945c14093804a2f4a045c02517c902160128c2681030094625407f804a2ea203dc02517ed01e60128c5480e700945cc406b804a2b82034c02516a1019e0128b6c80ab00945ee4051804a2df2025c025166901160128b44808300945874035804a2b42019c02516ed00360128b068017009454c8033006a0104025800b001900c69708176801b1c6c0fd887710fa02fc08682671e9a00c49d1852d06d61ab2005c0330666009400581fb1981002e012804509f2005c0208213001a00cc1108cdf164200d40898d1707fe0a5c67b83112746001c01e81eb0016067c748400d804a0104006404b806a00cc11280d710ed011601284f9014d00d60128c6b00822c841be803507e6337c3b7800309f207ec00b854b19820f6447e88d10255010613b8032806b0ccc019c4f9004a00d45908b8d006631ac5f88017043201940268d67119623544278843079630c49d2824106a2101c93685a7224200040fd8cc101520b2472d891d1a3500d600186cd004a00d467b8b8d00062fc40198c6b06f6005c50f821903f6330401e809919bd00f62fd85b1022100d67c080030a16009439885971ade1864001804b171a2fc400b8219143e155466f8035229e330201ac02519da145c3be801707b2022c45488a311a222bc1df856b00f2033a019c025006633dc01a8017007a184445380c3030900f6012803319ee2a6401b8025006a005c5c68bf103020fcc009804d006633dc0498cdf1642000c0c48a1519d900d601280331f0233da019c405004a2e3400180330c6e3584590840b17e200d466f86cd002e157c04b8a61009900d601286371ac22c840f5818108162fc43b7813703f633049548af48067009431b8d6103022c842058ced004a000c3668017143e07ac2d2876d1fd900960198247004a00cc387811d00661c3c012800306a21ebc30386cd00e60092013c6cd0dfd009627c80410666010401987dd004a021417d8035029e01fa012c0330082011401e80510c6e1c54001802700aa01c40128067070245fc92490b50e4615e417687af015a3d3491491ed08b220ca033d3a3008101560138acf27f62b6a028c045008200f487d890321a200cc38a8773004e1bd461193fb011a03943d74045808200cc38a8065004e011437a8cee808b01041998637004e01946148b1900821dcc3c98cd50f362414481890d10b6434442788c5004e01942fe80330e2a09ec36a87af01ca)) (q (ReplayFast.packedGroup 6 0x2428b80bf0a2e3e0400b800b0cc22bbc001850b0c6e001401483fd258e030c07c8081208a411c3be904907b60f4425c81131136040c17b80830eb50046001850b1f0200a40088099016a4e94120802714860b2c01d8e2b021a412415280c907fa4b1c8228479208d00460198003001b1b1c01f40079f0200a417d800713750016001802906a200140498033013200347c08009002e086400880d702a2004c03c800707060a94073811d1c31004e7c0801714ca214436388cd008d00467c08017013200a404980230d8e01e40268d6700de0f2a006c0330052024c0018087001a008c03c837b0d9a005c009802c801b00540438351013200a403080d70bb2081c3e8815100f2001c1c1800d022234247f64005804a0044002835100a61764067851b010a00a404580870ede01840fd8063011a0deca088a6480c702b404580070706039c17f80a0800b000c36380048087014402a80d30432010a002cf81002e00241a88029009a197c0028073008a03546098d6716b2234c06288ab00e22662002c029009a3e0400b800500a20154047804e800b3e0400b83510052145c7158005001601fc17a83e314c9004601483510006018c00582710046022c0468085002200b2031c35100061b1c026877b0052008c36680171c5600f6026808b011a021404e8097070e0bd4193806f1acd00963b78351000600a403085f9014604dc0128023007a00d4053805d00d61eac3e486c70796013201ec0b9229e02cc05181350052008c2fc876f06a2000c33d803d042600ac18c82f30d8e0134392807f12d20e1c031804a807b00a4011835100c20194026807f007a046c1e2407f80f601fc0478068807b17e43b7896900730dec01e80c4804b18dc2ec83512616028c09b85b10bf21dbc001802900c202940128041007201cc03d80d506f6145c30e88eb1fda22c49784039805200e402a80d313a202e6123800a807316c42fc851706aa05449c1861d227a0b0c1c580c7116222d425f88a50ff24a240bd8039112e047c1ec80b38c163d8c00b4041806a01043e8806a814b000c36380b28147000c36385f90ede00a403080a3014a065c0f5810f03f6017c02a837f1f8102962d880a30c6e1764059804d06a207ec05240b3809a0d4400380af070600d4053916b008102962fc876f00520184010803500ba01ac0e88040814701342d885f90ede0d4401480610046028c0fd8021006a0174053806b0f561f241e540218bf200a4030860b131e3d8c0058017020a008429e83d90102030c4e880c4804322a44688020814700a4026800300c2026e0f5802301ea16c42fc876f14961eac1f889750a4a204430c80a5035e05fc24085ef0c121b3406180670026005a044c76f0a2e1df43e04071854a021a031c23703c901860fd802909f203f2011c007004500de05d86610015008e03284f9004600640308071006d016602d81b2806f013400b865f00b603f404482130d02232c469884f11560164026805b003e0034202877b006e0f64031853d0a6a42843ac809f006a08dc6b181650655022600b865f00b6425409a8059001a018c5ac803680c700342d88f3f06fe028202cc0fd002e197c57788fd11a2008402c40619c56008a02cc0330026024a01bc0c306fe028a006c00d06fe024a011c00b0032000c05c86cd002e0424032804d0e4a008c0fd87250cc200dc1c08ef104b23ff447188cf004100de8938927119a0082011c0330132024c2a286ee8043090c34080d90185006600186cd0d8e0d340fd833301fa005c2e18019009a4564010805d05f6007c435800b047a0254015401f803e012a010c34d0b86456402d8017009a197c0fd833301fa258c2e1851d079a181c2a6401f86fe029a00cc4f90f1e007c28e8019028648ac9d240198f1e007c28e82f9000603dc2f84007a6d6423c0148007264e00641de80170052229c2cb82fb031e18449478021128206f200cc0290e264cb2003c70f1ac1001620280030a16001c7c0800304d60a9400240079a3200da002c01705f634640028019006a0104006860500122ac40034019802e0bec30287af031e29a40de8377114e221c14d826f139e14ac2f940078a2e167c0a889f507b2028c0c7812d06e5001630280db080a0a9436a819700b618143d787010012001400780031a3200dc08e800700be022428b859f03461e7a003c6050c4e14942e385ed13e217ba002c6d5032e016c30287af0e02002400280c500e6039417d80e706fe00dc003809906f24a3c0bf81ad1022026a002c6d5000a181449c4005832e002430c86271d02000c68c82fb01ce001c01b8cc5000a0de49638311251e04540308f810a16005c00c8e3102a20d84064401980a202c402a899d01ad003e03980a901890026001800f0012181422c8656801f087c004c01900060d34065800900b20e9c16c80230c1e0324019800d1f02003c00b8aef1536024a02cc0cb00060d3401180190f5a04d406e81e300b2381423586c71c563da200cc6190046032c1a681352756026400c838100c602cc31380d6816701e417a81510f89018e00c81e307021864001834d0196008c09a93ab013203741c8832d0b2e171c06b815101de1f1202cd3ab146e0e7c8394019869a032c00487af004600341d3801900b20df403c4059804604d41a680cb00124eac3d780190e02) (q (ReplayFast.packedGroup 5 0xc000801900ca1e440088143002a1b3400b804d1a3200241e6854300ee002c006872500fe096c37b400d8096012403940098002000c6bb80030002006403287910022004c02e86cd03f603f498580170eda0034004800f007900560018001003201943c880110026057468c804d0d9a07ec3b382fb05fa27ac4a7800d0012005400e9403061a389c00d8e4b020208dc015401d8002000c68c89eb0915005600091490915004e0008a8300fa27bc18583a28023000400186cd0052157a007c1eb00b6000400c88ff122e434440788c5035606fc0bf80d301aa024447c400d8002006402080a08013000400186cd03f603f4004801900be003405485a5015900260008019013e0b6c004400d8002000c0fd801900be016c3668017001202a4119810b01590026000800303f6006402f800f02a21b3400b876d0116045c09081bf034a00c2003c0e90001001607591568003018400280070012000418d8135001a00cc04b839b01da0142006c009040e000c01493a50d9a005c885800915ba176479a8ff100a6015c01582190fa20152000c0030d9a001400380130012021c014806115de0004019804b012e01440768279026a0dec83980688003001400383a50022000c0148001001a01ca000c3810022331c000801700120194026809d007e359c12880d48027002410340118012081c00493ab026a021c0148011002a022c04b80cf09f2145c00b93cd002614da008c009010e00a403080110126035c27c8aef074a09e41c7837b00f1004e45488d11ace03fc0264011a75604d41098009010e00a403080ed00aa13e400b83a5071e034c1bd81ed07b207ec05840098052008c27c8009005e007406f822b246d002627c82b90006004c189831b00221b1c09a859700360274055813f0011004e00186c703f600a401184f9002e084c0098cc70002018404e803f013201cc01c807a802700a4025806906f601d2008c4f9002e00a4011800306361b1c09a804d00360274004914f002200840194011809a197c18d8135007e02645ac80c480130134001802900c2002401f8099013600d2004c00300520184019809b014d001e05b8005000e3e0400b800300520044004831d019a016c4dd82f3054a004c1ec804f063a4c2c33080430b3e38f2009c0b100ce030c0098080801300140088f81002e000c285800900520094039804501aa046403d80cd06f6016c4dd899905e622a445188d1104a00dc0444025854a00a47c093a50dfe090452193ab229238ac0058005279a000403681f10006142c165803b074a0e040798011002e0ff4012805501a602c412d83d9208900960058f81002e) (ReplayFast.packedGroup 3 0x69a000400c800303f61b3400b8005274a0d4420293b5042600a405e80fd009a197c02e8058800b00a40018001003201943c88011002607ec00282130d9a03f402d8017009a197c003805d05ba0022003c0050002000c366801900ca1e440088d19000e41cc00581d70915002e28f9102800f1bfc28f8834800b00540088001003201943c88d1900060c641898143001a02bc003800505a603ea002c0010a3e000400c87910026000400c87910ed2002c36681fb01fa01349858017001e0e04778922120a609cc0028122801f1c9402d876d0f6a248c493801f119a02546b38072801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36486 : (runProg 6 (evenMask 217) (s36486,get4 s36486 0) p36486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h80 h84 h90 h94 h96 h109 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s36486 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3446,Z7567,(R u1 Z3 1)⟩,⟨(R u65 Z843 65),Z4403,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z5448,Z1765,Z1765⟩,⟨(R u62 Z2367 62),Z6885,(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨(R u12 Z158 12),Z3651,(R Z7743 u28 28),(R u12 Z158 12)⟩,⟨Z1079,Z4668,Z1079,Z1079⟩,⟨Z1937,Z5668,Z1937,Z1937⟩,⟨(R Z2582 u52 52),Z7042,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u7 Z341 7),Z3854,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1274 121),Z5015,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2067,Z6001,Z2067,Z2067⟩,⟨Z2772,(R Z7197 u80 80),Z2772,Z2772⟩⟩,⟨⟨Z620,(R Z4150 u84 84),Z620,Z620⟩,⟨Z1553,(R Z5174 u84 84),Z1553,Z1553⟩,⟨Z2230,(R Z6790 u80 80),Z2230,Z2230⟩,⟨(R u57 Z3032 57),Z7383,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3498,(R Z7593 u28 28),(R u65 Z22 65)⟩,⟨(R u90 Z895 90),Z4498,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1816,Z5479,Z1816,Z1816⟩,⟨(R u63 Z2409 63),Z6904,(R u63 Z2409 63),(R u63 Z2409 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3696,Z7782,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,(R Z4909 u84 84),Z1118,Z1118⟩,⟨Z1961,Z5712,Z1961,Z1961⟩,⟨Z2633,(R (R Z7072 u28 28) u80 80),Z2633,Z2633⟩⟩,⟨⟨(R u1 Z402 1),Z3879,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1358,Z5052,Z1358,Z1358⟩,⟨(R u121 Z2117 121),Z6725,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z2818 126),Z7232,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z663,Z4206,Z663,Z663⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),Z5226,(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2247,Z6811,Z2247,Z2247⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7428 u80 80),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3533,Z7637,(R u1 Z38 1)⟩,⟨Z956,Z4547,Z956,Z956⟩,⟨Z1848,Z5532,Z1848,Z1848⟩,⟨(R Z2475 u64 64),(R Z6937 u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨Z296,Z3759,Z7826,Z296⟩,⟨(R u7 Z1148 7),Z4933,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),Z5748,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7112,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4050 u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1384,(R Z5096 u84 84),Z1384,Z1384⟩,⟨Z2166,Z6747,Z2166,Z2166⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7266,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4239,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1698 65),Z5262,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2269,Z6838,Z2269,Z2269⟩,⟨Z3327,(R Z7465 u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,Z7701,(R u65 Z70 65)⟩,⟨Z1047,Z4602,Z1047,Z1047⟩,⟨Z1866,Z5572,Z1866,Z1866⟩,⟨(R u57 Z2512 57),Z6981,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z325 71),Z3803,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1205 u56 56),Z4977,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2024,Z5796,Z2024,Z2024⟩,⟨(R Z2741 u61 61),Z7158,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z545,Z4100,Z545,Z545⟩,⟨(R Z1469 u61 61),(R Z5138 u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2202,Z6770,Z2202,Z2202⟩,⟨(R u121 Z2957 121),(R Z7298 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4350,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1740,Z5293,Z1740,Z1740⟩,⟨(R u109 Z2323 109),Z6862,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3382,Z7508,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3452,Z7573,(R u1 Z7 1)⟩,⟨(R u65 Z851 65),Z4414,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,Z5457,Z1787,Z1787⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6889,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩⟩,⟨⟨(R Z189 u76 76),Z3670,(R Z7749 u28 28),(R Z189 u76 76)⟩,⟨Z1088,Z4686,Z1088,Z1088⟩,⟨Z1946,Z5678,Z1946,Z1946⟩,⟨(R u116 Z2587 116),Z7047,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u71 Z361 71),Z3861,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),Z5022,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 Z2072 120),Z6217,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u62 Z2789 62),Z7203,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z628,(R Z4166 u84 84),Z628,Z628⟩,⟨(R u63 Z1571 63),(R Z5181 u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2235,Z6795,Z2235,Z2235⟩,⟨(R u121 Z3048 121),(R Z7398 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3505,Z7605,(R u65 Z26 65)⟩,⟨(R u90 Z910 90),Z4518,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1820,Z5494,Z1820,Z1820⟩,⟨(R u109 Z2429 109),Z6909,(R u109 Z2429 109),(R u109 Z2429 109)⟩⟩,⟨⟨Z267,Z3712,Z7799,Z267⟩,⟨(R Z1126 u94 94),(R Z4915 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1968,Z5719,Z1968,Z1968⟩,⟨(R u116 Z2642 116),(R Z7076 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u65 Z422 65),Z3883,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R Z5062 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2125 121),Z6732,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 Z2843 63),Z7243,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z675,Z4214,Z675,Z675⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z5233,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨(R u12 Z2251 12),Z6818,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u62 Z3193 62),(R (R Z7445 u28 28) u80 80),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R Z7647 u28 28),(R u1 Z42 1)⟩,⟨(R Z968 u84 84),Z4564,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1853,Z5538,Z1853,Z1853⟩,⟨(R Z2480 u64 64),Z6947,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u7 Z310 7),Z3764,Z7837,(R u7 Z310 7)⟩,⟨(R u71 Z1163 71),Z4955,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),Z5757,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z2700 116),(R Z7129 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u12 Z496 12),Z4062,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1389,(R Z5104 u84 84),Z1389,Z1389⟩,⟨Z2177,Z6752,Z2177,Z2177⟩,⟨(R (R u120 Z2928 120) u128 128),Z7272,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4314,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),Z5268,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2274,(R Z6843 u28 28),Z2274,Z2274⟩,⟨Z3339,(R Z7474 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3610,Z7708,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1058,Z4614,Z1058,Z1058⟩,⟨(R Z1895 u45 45),Z5579,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u121 Z2538 121),(R Z6993 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3809,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z4995,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2045,Z5805,Z2045,Z2045⟩,⟨Z2748,Z7163,Z2748,Z2748⟩⟩,⟨⟨(R u12 Z551 12),Z4108,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1473 u61 61),(R Z5143 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2210,Z6775,Z2210,Z2210⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7308,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z765 12),Z4361,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1750,Z5299,Z1750,Z1750⟩,⟨(R u109 Z2334 109),Z6866,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3388,Z7516,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3458,Z7581,(R u1 Z14 1)⟩,⟨Z859,Z4474,Z859,Z859⟩,⟨Z1791,Z5462,Z1791,Z1791⟩,⟨(R u126 Z2390 126),Z6893,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3675,(R Z7754 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1101,Z4702,Z1101,Z1101⟩,⟨Z1951,Z5694,Z1951,Z1951⟩,⟨(R u116 Z2598 116),(R Z7053 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 Z367 71),Z3866,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 Z1328 90),Z5036,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u120 Z2076 120),Z6714,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z2803 126),Z7210,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4172 u84 84),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u96 Z1581 96),Z5210,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2239,Z6800,Z2239,Z2239⟩,⟨(R Z3069 u127 127),(R Z7405 u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3519,Z7612,(R u65 Z30 65)⟩,⟨Z921,Z4531,Z921,Z921⟩,⟨Z1827,Z5504,Z1827,Z1827⟩,⟨(R u109 Z2438 109),Z6918,(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨Z271,Z3718,Z7812,Z271⟩,⟨(R u7 Z1132 7),Z4922,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1973,Z5733,Z1973,Z1973⟩,⟨(R u116 Z2646 116),Z7089,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u65 Z430 65),Z3899,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1370,(R Z5068 u84 84),Z1370,Z1370⟩,⟨Z2145,Z6737,Z2145,Z2145⟩,⟨(R u120 Z2855 120),(R Z7251 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z683,Z4220,Z683,Z683⟩,⟨(R u1 Z1668 1),Z5251,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u12 Z2255 12),Z6824,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u63 Z3231 63),(R (R Z7449 u28 28) u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,Z7667,(R u65 Z62 65)⟩,⟨Z976,Z4571,Z976,Z976⟩,⟨Z1857,Z5545,Z1857,Z1857⟩,⟨Z2491,Z6955,Z2491,Z2491⟩⟩,⟨⟨(R u7 Z316 7),Z3780,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),Z4964,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2012 71),Z5770,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7139,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u12 Z503 12),Z4074,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z5113 u84 84),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R Z2186 u122 122),Z6756,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2940 57),Z7279,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4328,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1720,Z5273,Z1720,Z1720⟩,⟨Z2282,Z6849,Z2282,Z2282⟩,⟨Z3357,Z7489,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3633,Z7718,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,Z4651,Z1070,Z1070⟩,⟨(R u109 Z1905 109),Z5656,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u121 Z2547 121),Z7010,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z333 71),Z3824,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5000,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R Z2054 u56 56),Z5841,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2758,Z7182,Z2758,Z2758⟩⟩,⟨⟨(R u12 Z559 12),(R Z4122 u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5150 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2219,(R Z6782 u80 80),Z2219,Z2219⟩,⟨Z3018,(R Z7322 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z811,Z4382,Z811,Z811⟩,⟨Z1756,Z5308,Z1756,Z1756⟩,⟨(R (R u109 Z2345 109) u125 125),Z6871,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3425,(R Z7527 u28 28),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3477,(R Z7589 u28 28),(R u1 Z18 1)⟩,⟨Z877,Z4486,Z877,Z877⟩,⟨Z1805,Z5468,Z1805,Z1805⟩,⟨Z2401,Z6897,Z2401,Z2401⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3690,(R Z7763 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1109,Z4716,Z1109,Z1109⟩,⟨Z1956,Z5703,Z1956,Z1956⟩,⟨Z2613,Z7064,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z389 1),Z3875,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5042,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u57 Z2093 57),Z6720,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7218,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z653,(R Z4184 u84 84),Z653,Z653⟩,⟨Z1590,Z5220,Z1590,Z1590⟩,⟨Z2243,Z6806,Z2243,Z2243⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7413 u28 28) u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3525,Z7619,(R u65 Z34 65)⟩,⟨Z938,Z4537,Z938,Z938⟩,⟨Z1836,Z5525,Z1836,Z1836⟩,⟨Z2459,Z6928,Z2459,Z2459⟩⟩,⟨⟨Z289,Z3754,Z7820,Z289⟩,⟨(R u7 Z1141 7),Z4927,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1981 7),Z5739,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2651,Z7101,Z2651,Z2651⟩⟩,⟨⟨(R Z465 u26 26),Z3939,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1376,(R Z5090 u84 84),Z1376,Z1376⟩,⟨Z2160,Z6742,Z2160,Z2160⟩,⟨(R u120 Z2908 120),Z7258,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4231,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1689 65),Z5256,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2259,Z6832,Z2259,Z2259⟩,⟨Z3318,(R Z7461 u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,Z7675,(R u65 Z66 65)⟩,⟨Z1023,Z4583,Z1023,Z1023⟩,⟨(R u116 Z1861 116),Z5557,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6967,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z3786,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,Z4972,Z1182,Z1182⟩,⟨(R u71 Z2019 71),Z5777,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2729,Z7148,Z2729,Z2729⟩⟩,⟨⟨(R Z540 u76 76),Z4094,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1447,(R Z5131 u84 84),Z1447,Z1447⟩,⟨Z2194,Z6760,Z2194,Z2194⟩,⟨(R u57 Z2947 57),(R Z7294 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4342,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,Z5280,Z1729,Z1729⟩,⟨(R Z2291 u76 76),Z6857,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3375,Z7497,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3644,Z7729,Z141⟩,⟨Z1075,Z4660,Z1075,Z1075⟩,⟨Z1925,Z5661,Z1925,Z1925⟩,⟨Z2556,Z7022,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z337 7),Z3835,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5007,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u120 Z2059 120),Z5855,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R Z2767 u125 125),(R (R Z7192 u28 28) u80 80),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4142 u84 84),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R Z1499 u125 125),(R Z5158 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2223,(R Z6786 u80 80),Z2223,Z2223⟩,⟨(R u57 Z3022 57),Z7347,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z825 1),Z4398,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1761,Z5443,Z1761,Z1761⟩,⟨(R u62 Z2360 62),Z6877,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3439,Z7547,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3447,(R Z7568 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z4406,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1768,Z5450,Z1768,Z1768⟩,⟨(R u62 Z2368 62),(R Z6886 u80 80),(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨(R u12 Z161 12),Z3661,(R Z7744 u28 28),(R u12 Z161 12)⟩,⟨Z1081,Z4674,Z1081,Z1081⟩,⟨Z1939,Z5670,Z1939,Z1939⟩,⟨(R Z2584 u52 52),(R Z7043 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u7 Z342 7),Z3858,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),Z5016,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 Z2068 120),Z6009,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u62 Z2777 62),(R Z7198 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4154 u84 84),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1564,(R Z5176 u84 84),Z1564,Z1564⟩,⟨Z2232,(R Z6792 u80 80),Z2232,Z2232⟩,⟨(R u57 Z3033 57),Z7384,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3500,(R Z7594 u28 28),(R u65 Z23 65)⟩,⟨(R u90 Z899 90),Z4506,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1817,Z5488,Z1817,Z1817⟩,⟨(R u63 Z2411 63),Z6905,(R u63 Z2411 63),(R u63 Z2411 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3707,Z7783,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,(R Z4910 u84 84),Z1121,Z1121⟩,⟨Z1963,Z5713,Z1963,Z1963⟩,⟨(R Z2635 u52 52),(R Z7073 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u65 Z415 65),Z3880,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1361,(R Z5058 u84 84),Z1361,Z1361⟩,⟨(R u121 Z2119 121),Z6726,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2825,Z7234,Z2825,Z2825⟩⟩,⟨⟨Z666,Z4209,Z666,Z666⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5229,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2248,Z6812,Z2248,Z2248⟩,⟨(R u62 Z3189 62),(R Z7437 u80 80),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3534,Z7639,(R u1 Z39 1)⟩,⟨(R Z964 u84 84),Z4548,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1849,Z5535,Z1849,Z1849⟩,⟨(R Z2477 u64 64),(R Z6940 u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z297,Z3760,Z7827,Z297⟩,⟨(R u7 Z1149 7),Z4935,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),Z5754,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z2695 116),Z7121,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4052 u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1386,(R Z5098 u84 84),Z1386,Z1386⟩,⟨Z2171,(R Z6749 u80 80),Z2171,Z2171⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7267,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z705,Z4246,Z705,Z705⟩,⟨(R u65 Z1700 65),Z5263,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2270,(R Z6840 u28 28),Z2270,Z2270⟩,⟨Z3328,(R Z7468 u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,Z7705,(R u65 Z71 65)⟩,⟨Z1049,Z4603,Z1049,Z1049⟩,⟨Z1871,Z5573,Z1871,Z1871⟩,⟨(R u57 Z2515 57),Z6986,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z326 71),Z3805,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1206 u32 32) u56 56),Z4991,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2030,Z5798,Z2030,Z2030⟩,⟨(R Z2743 u61 61),Z7159,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u12 Z547 12),Z4102,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1470 u61 61),(R Z5139 u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2204,Z6772,Z2204,Z2204⟩,⟨(R u121 Z2961 121),(R Z7301 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4351,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,Z5294,Z1743,Z1743⟩,⟨(R u109 Z2325 109),Z6863,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3384,Z7511,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3454,Z7574,(R u1 Z11 1)⟩,⟨(R u65 Z853 65),Z4415,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,Z5458,Z1788,Z1788⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6890,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩⟩,⟨⟨(R Z190 u84 84),Z3671,(R Z7750 u28 28),(R Z190 u84 84)⟩,⟨Z1090,Z4687,Z1090,Z1090⟩,⟨Z1948,Z5687,Z1948,Z1948⟩,⟨(R u116 Z2589 116),Z7048,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z363 71),Z3862,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1316 90),Z5023,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u120 Z2073 120),(R Z6313 u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u62 Z2790 62),Z7204,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4168 u84 84),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u63 Z1572 63),(R Z5185 u84 84),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2236,(R Z6796 u28 28),Z2236,Z2236⟩,⟨(R u121 Z3058 121),(R Z7399 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3506,Z7606,(R u65 Z27 65)⟩,⟨(R Z913 u84 84),Z4526,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1822,Z5497,Z1822,Z1822⟩,⟨(R u109 Z2431 109),Z6911,(R u109 Z2431 109),(R u109 Z2431 109)⟩⟩,⟨⟨Z268,Z3713,Z7800,Z268⟩,⟨(R Z1127 u94 94),(R Z4916 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1969,Z5721,Z1969,Z1969⟩,⟨(R u116 Z2643 116),(R Z7077 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u65 Z424 65),Z3884,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R Z5063 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6733 u80 80),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z2848 u56 56),Z7244,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z676,Z4215,Z676,Z676⟩,⟨Z1659,Z5247,Z1659,Z1659⟩,⟨(R u12 Z2252 12),Z6820,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7446 u28 28) u80 80),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3548,Z7654,(R u1 Z43 1)⟩,⟨Z969,Z4566,Z969,Z969⟩,⟨(R u116 Z1854 116),Z5540,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2481,(R Z6949 u28 28),Z2481,Z2481⟩⟩,⟨⟨(R u7 Z312 7),Z3775,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1165 71),Z4956,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),Z5759,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7130 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u12 Z497 12),Z4064,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1390,(R Z5105 u84 84),Z1390,Z1390⟩,⟨Z2180,Z6753,Z2180,Z2180⟩,⟨(R u57 Z2935 57),Z7273,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4316,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,Z5270,Z1706,Z1706⟩,⟨Z2276,(R Z6844 u28 28),Z2276,Z2276⟩,⟨Z3341,(R Z7475 u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3613,Z7712,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1060,Z4615,Z1060,Z1060⟩,⟨(R Z1897 u45 45),Z5582,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2541 121),(R Z6995 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3818,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 Z1222 96),Z4996,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2051 u56 56),Z5809,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2752,Z7174,Z2752,Z2752⟩⟩,⟨⟨(R u12 Z553 12),Z4114,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1484,(R Z5144 u84 84),Z1484,Z1484⟩,⟨Z2212,(R Z6779 u80 80),Z2212,Z2212⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7311,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 Z771 12),Z4362,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1752,Z5301,Z1752,Z1752⟩,⟨(R u109 Z2336 109),Z6868,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3390,Z7518,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3469,Z7582,(R u1 Z15 1)⟩,⟨Z864,Z4477,Z864,Z864⟩,⟨Z1793,Z5464,Z1793,Z1793⟩,⟨(R u126 Z2391 126),Z6894,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z194,Z3677,(R Z7755 u28 28),Z194⟩,⟨Z1102,Z4703,Z1102,Z1102⟩,⟨Z1952,Z5696,Z1952,Z1952⟩,⟨(R u116 Z2599 116),Z7056,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u71 Z370 71),Z3868,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5037,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2078,(R Z6716 u80 80),Z2078,Z2078⟩,⟨(R u126 Z2806 126),Z7211,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4176 u84 84),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 Z1582 96),Z5211,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2240,Z6801,Z2240,Z2240⟩,⟨Z3071,(R Z7407 u80 80),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3521,Z7613,(R u65 Z31 65)⟩,⟨Z922,Z4532,Z922,Z922⟩,⟨Z1829,Z5521,Z1829,Z1829⟩,⟨(R u109 Z2440 109),Z6920,(R u109 Z2440 109),(R u109 Z2440 109)⟩⟩,⟨⟨Z284,Z3722,Z7814,Z284⟩,⟨(R u7 Z1135 7),Z4923,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1974,Z5734,Z1974,Z1974⟩,⟨(R u116 Z2647 116),Z7090,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z436,(R Z3903 u84 84),Z436,Z436⟩,⟨Z1372,(R Z5069 u84 84),Z1372,Z1372⟩,⟨Z2151,(R Z6738 u28 28),Z2151,Z2151⟩,⟨(R u120 Z2858 120),(R Z7252 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z685,Z4226,Z685,Z685⟩,⟨(R u1 Z1672 1),Z5252,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2256,Z6825,Z2256,Z2256⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7450 u28 28) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,Z7668,(R u65 Z63 65)⟩,⟨Z982,Z4575,Z982,Z982⟩,⟨(R u116 Z1858 116),Z5546,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2501 u128 128),Z6959,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z3782,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z4967,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2013 71),Z5772,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7145,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z519,Z4078,Z519,Z519⟩,⟨(R u90 Z1424 90),(R Z5127 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2187 u122 122),Z6757,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2941 57),Z7280,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4330,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,Z5275,Z1723,Z1723⟩,⟨Z2285,Z6850,Z2285,Z2285⟩,⟨Z3359,(R Z7491 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3635,Z7719,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,Z4654,Z1072,Z1072⟩,⟨(R u109 Z1914 109),Z5657,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u121 Z2548 121),Z7012,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z334,Z3825,Z334,Z334⟩,⟨Z1235,Z5002,Z1235,Z1235⟩,⟨(R Z2055 u56 56),Z5843,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2761,Z7184,Z2761,Z2761⟩⟩,⟨⟨(R u12 Z561 12),(R Z4130 u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5151 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2220,(R (R Z6783 u28 28) u80 80),Z2220,Z2220⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7326,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z814 1),Z4384,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,Z5419,Z1758,Z1758⟩,⟨(R (R u109 Z2346 109) u125 125),Z6873,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3427,(R Z7528 u28 28),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R Z7590 u28 28),(R u65 Z19 65)⟩,⟨Z880,Z4490,Z880,Z880⟩,⟨Z1813,Z5471,Z1813,Z1813⟩,⟨Z2406,Z6898,Z2406,Z2406⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3691,Z7770,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,(R Z4904 u84 84),Z1112,Z1112⟩,⟨Z1957,Z5708,Z1957,Z1957⟩,⟨Z2626,(R Z7069 u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z392 1),Z3876,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5043,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u57 Z2097 57),(R Z6721 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7221,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z654,Z4194,Z654,Z654⟩,⟨Z1591,Z5223,Z1591,Z1591⟩,⟨Z2244,(R Z6808 u28 28),Z2244,Z2244⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7414 u80 80),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3527,Z7620,Z35⟩,⟨Z940,Z4539,Z940,Z940⟩,⟨Z1845,Z5526,Z1845,Z1845⟩,⟨Z2461,(R Z6933 u80 80),Z2461,Z2461⟩⟩,⟨⟨Z293,Z3756,Z7822,Z293⟩,⟨(R u7 Z1143 7),Z4928,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1984 7),Z5741,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2655,Z7102,Z2655,Z2655⟩⟩,⟨⟨(R u90 Z472 90),Z3947,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1377,(R Z5091 u84 84),Z1377,Z1377⟩,⟨Z2161,Z6743,Z2161,Z2161⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7259,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4234,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u65 Z1692 65),Z5258,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u12 Z2260 12),Z6833,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3319,(R Z7462 u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R Z7691 u28 28),(R u65 Z67 65)⟩,⟨Z1032,Z4584,Z1032,Z1032⟩,⟨Z1862,Z5566,Z1862,Z1862⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6972 u28 28),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z3789,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1183,Z4973,Z1183,Z1183⟩,⟨(R u71 Z2021 71),Z5779,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2731,Z7152,Z2731,Z2731⟩⟩,⟨⟨(R Z541 u76 76),Z4097,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1455,(R Z5132 u84 84),Z1455,Z1455⟩,⟨Z2196,Z6761,Z2196,Z2196⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7295 u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z745 71),Z4344,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1732,Z5281,Z1732,Z1732⟩,⟨(R Z2292 u76 76),Z6858,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3376,Z7501,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3645,(R Z7735 u28 28),(R u12 Z152 12)⟩,⟨Z1076,Z4665,Z1076,Z1076⟩,⟨Z1928,Z5663,Z1928,Z1928⟩,⟨Z2560,Z7023,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z338 7),Z3837,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5008,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2061,Z5858,Z2061,Z2061⟩,⟨(R Z2769 u125 125),(R Z7194 u80 80),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4143 u84 84),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u62 Z1509 62),(R Z5159 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2224,(R Z6787 u80 80),Z2224,Z2224⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7356 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z827 1),Z4399,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1762,Z5444,Z1762,Z1762⟩,⟨(R u62 Z2362 62),Z6878,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3441,Z7548,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3449,Z7569,(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z4408,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1771,Z5452,Z1771,Z1771⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6887,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩⟩,⟨⟨Z164,Z3663,(R Z7747 u28 28),Z164⟩,⟨Z1082,Z4675,Z1082,Z1082⟩,⟨Z1940,Z5673,Z1940,Z1940⟩,⟨Z2585,Z7045,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z343 7),Z3859,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),Z5017,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2069,Z6029,Z2069,Z2069⟩,⟨(R u62 Z2780 62),(R Z7199 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z623 u45 45),(R Z4162 u84 84),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1565,(R Z5178 u84 84),Z1565,Z1565⟩,⟨Z2233,Z6793,Z2233,Z2233⟩,⟨(R u57 Z3034 57),Z7385,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3501,(R Z7596 u28 28),(R u65 Z24 65)⟩,⟨(R u90 Z907 90),Z4514,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1818,Z5489,Z1818,Z1818⟩,⟨(R Z2423 u45 45),Z6906,(R Z2423 u45 45),(R Z2423 u45 45)⟩⟩,⟨⟨Z247,Z3708,Z7784,Z247⟩,⟨(R Z1123 u94 94),(R Z4911 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1965,Z5715,Z1965,Z1965⟩,⟨(R Z2637 u52 52),(R Z7074 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u65 Z418 65),Z3881,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1362 u28 28),(R Z5059 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6727,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u63 Z2836 63),Z7241,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z669,Z4210,Z669,Z669⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z5230,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨(R u12 Z2249 12),Z6813,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u62 Z3191 62),(R Z7438 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,(R Z7644 u28 28),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),Z4554,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1850 116),Z5536,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2478 u64 64),(R Z6942 u80 80),(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨Z298,Z3762,Z7833,Z298⟩,⟨(R u71 Z1158 71),Z4952,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),Z5755,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7122,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R Z488 u76 76),Z4054,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1387,(R Z5100 u84 84),Z1387,Z1387⟩,⟨Z2173,Z6750,Z2173,Z2173⟩,⟨(R u120 Z2920 120),Z7268,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z707 7),Z4247,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),Z5264,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2271,(R Z6841 u28 28),Z2271,Z2271⟩,⟨Z3333,(R Z7469 u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z87,Z3608,Z7706,Z87⟩,⟨Z1053,Z4606,Z1053,Z1053⟩,⟨(R Z1893 u45 45),Z5575,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u57 Z2518 57),Z6987,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z327 71),Z3806,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1207 u32 32) u56 56),Z4992,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2035,Z5800,Z2035,Z2035⟩,⟨(R Z2744 u61 61),Z7160,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u12 Z548 12),Z4103,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1471 u61 61),(R Z5141 u84 84),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2207,Z6773,Z2207,Z2207⟩,⟨(R u121 Z2962 121),(R Z7303 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z759 12),Z4354,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1746,Z5296,Z1746,Z1746⟩,⟨(R u109 Z2330 109),Z6864,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3385,(R Z7512 u28 28),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3455,Z7577,(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z4416,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1789,Z5459,Z1789,Z1789⟩,⟨(R u126 Z2386 126),(R Z6891 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3672,(R Z7751 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1092,Z4688,Z1092,Z1092⟩,⟨Z1949,Z5689,Z1949,Z1949⟩,⟨(R u116 Z2590 116),Z7049,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 Z364 71),Z3863,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u90 Z1317 90),Z5024,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2074,(R Z6409 u28 28),Z2074,Z2074⟩,⟨(R u62 Z2792 62),Z7207,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4170 u84 84),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1574 u32 32),(R Z5188 u84 84),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2237,Z6798,Z2237,Z2237⟩,⟨(R u121 Z3059 121),(R Z7400 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3509,Z7607,(R u65 Z28 65)⟩,⟨Z917,Z4528,Z917,Z917⟩,⟨Z1823,Z5499,Z1823,Z1823⟩,⟨Z2432,Z6912,Z2432,Z2432⟩⟩,⟨⟨Z269,Z3715,Z7804,Z269⟩,⟨(R Z1128 u94 94),(R Z4917 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1971,Z5723,Z1971,Z1971⟩,⟨(R u116 Z2644 116),(R Z7078 u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u65 Z427 65),Z3885,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1366 u28 28),(R Z5064 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6734,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u120 Z2852 120),(R Z7249 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z677,Z4216,Z677,Z677⟩,⟨(R u1 Z1663 1),Z5248,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2253,Z6821,Z2253,Z2253⟩,⟨(R u126 Z3207 126),(R (R Z7447 u28 28) u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3550,Z7661,(R u1 Z44 1)⟩,⟨Z971,Z4567,Z971,Z971⟩,⟨Z1855,Z5542,Z1855,Z1855⟩,⟨Z2482,Z6951,Z2482,Z2482⟩⟩,⟨⟨(R u7 Z314 7),Z3776,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),Z4959,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2007 71),Z5768,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7131 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u12 Z499 12),Z4066,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1391,(R Z5108 u84 84),Z1391,Z1391⟩,⟨(R Z2183 u122 122),(R Z6754 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2937 57),Z7274,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4322,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z5271,Z1712,Z1712⟩,⟨Z2279,(R Z6845 u28 28),Z2279,Z2279⟩,⟨Z3351,(R Z7476 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3620,Z7713,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1064,Z4616,Z1064,Z1064⟩,⟨(R u109 Z1899 109),Z5653,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u121 Z2542 121),(R Z6998 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3821,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z4997,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2052,Z5812,Z2052,Z2052⟩,⟨Z2755,Z7175,Z2755,Z2755⟩⟩,⟨⟨(R u12 Z555 12),Z4115,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1485,(R Z5146 u84 84),Z1485,Z1485⟩,⟨Z2216,(R Z6780 u80 80),Z2216,Z2216⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7314,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u12 Z776 12),Z4364,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1753,Z5303,Z1753,Z1753⟩,⟨(R (R u109 Z2342 109) u125 125),Z6869,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3417,(R Z7525 u28 28),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3472,Z7584,(R u1 Z16 1)⟩,⟨Z868,Z4478,Z868,Z868⟩,⟨Z1796,Z5466,Z1796,Z1796⟩,⟨(R u126 Z2393 126),Z6895,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3679,(R Z7756 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,Z4704,Z1103,Z1103⟩,⟨Z1954,Z5698,Z1954,Z1954⟩,⟨(R u116 Z2602 116),Z7059,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R Z386 u80 80),Z3873,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5038,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2083,Z6717,Z2083,Z2083⟩,⟨(R u126 Z2807 126),Z7215,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z646,(R Z4182 u84 84),Z646,Z646⟩,⟨(R u96 Z1584 96),Z5212,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2241,Z6802,Z2241,Z2241⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7411 u80 80),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3522,Z7614,(R u65 Z32 65)⟩,⟨Z924,Z4534,Z924,Z924⟩,⟨Z1831,Z5522,Z1831,Z1831⟩,⟨(R Z2452 u127 127),Z6923,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨Z286,Z3724,Z7818,Z286⟩,⟨(R u7 Z1137 7),Z4925,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1976,Z5736,Z1976,Z1976⟩,⟨(R u116 Z2648 116),(R Z7097 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z440,Z3915,Z440,Z440⟩,⟨Z1373,(R Z5071 u84 84),Z1373,Z1373⟩,⟨Z2157,Z6740,Z2157,Z2157⟩,⟨(R Z2877 u127 127),(R Z7253 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z687,Z4228,Z687,Z687⟩,⟨(R u1 Z1674 1),Z5253,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u12 Z2257 12),(R Z6829 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7454 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3578,Z7673,(R u65 Z64 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z4576,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1859,Z5549,Z1859,Z1859⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6961 u28 28),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z3783,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),Z4968,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),Z5774,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2719,Z7146,Z2719,Z2719⟩⟩,⟨⟨Z535,Z4080,Z535,Z535⟩,⟨(R u96 Z1427 96),(R Z5128 u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2188 u122 122),Z6758,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2945 57),Z7282,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4332,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,Z5278,Z1724,Z1724⟩,⟨Z2289,Z6852,Z2289,Z2289⟩,⟨Z3372,Z7494,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3641,Z7723,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1073,Z4655,Z1073,Z1073⟩,⟨Z1920,Z5658,Z1920,Z1920⟩,⟨(R u121 Z2550 121),Z7016,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3830,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z5005,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2056 u56 56),Z5845,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2764,(R Z7189 u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u12 Z564 12),(R Z4132 u84 84),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5152 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2221,(R Z6784 u80 80),Z2221,Z2221⟩,⟨(R u57 Z3020 57),(R Z7333 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4388,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1759,Z5425,Z1759,Z1759⟩,⟨(R (R u109 Z2347 109) u125 125),Z6874,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3434,Z7533,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R Z7591 u28 28),(R u65 Z20 65)⟩,⟨(R Z885 u26 26),Z4494,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1814,Z5475,Z1814,Z1814⟩,⟨(R u63 Z2407 63),Z6900,(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3692,Z7772,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R Z4906 u84 84),Z1114,Z1114⟩,⟨Z1959,Z5710,Z1959,Z1959⟩,⟨Z2629,(R Z7070 u80 80),Z2629,Z2629⟩⟩,⟨⟨(R u1 Z398 1),Z3877,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,Z5045,Z1341,Z1341⟩,⟨(R u121 Z2112 121),Z6723,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2815 126),Z7223,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z657,Z4196,Z657,Z657⟩,⟨(R Z1605 u127 127),Z5224,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2245,Z6809,Z2245,Z2245⟩,⟨(R u116 Z3105 116),(R Z7417 u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3528,Z7623,(R u1 Z36 1)⟩,⟨Z942,Z4540,Z942,Z942⟩,⟨Z1846,Z5528,Z1846,Z1846⟩,⟨Z2463,(R Z6934 u80 80),Z2463,Z2463⟩⟩,⟨⟨Z294,Z3757,Z7823,Z294⟩,⟨(R u7 Z1145 7),Z4931,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1986 7),Z5743,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2656,Z7103,Z2656,Z2656⟩⟩,⟨⟨(R u90 Z476 90),Z3955,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1379,(R Z5092 u84 84),Z1379,Z1379⟩,⟨Z2162,Z6744,Z2162,Z2162⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7264,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4235,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1694 65),Z5259,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u12 Z2261 12),Z6834,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3321,(R Z7463 u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,(R Z7693 u28 28),(R u65 Z68 65)⟩,⟨Z1044,Z4594,Z1044,Z1044⟩,⟨(R u116 Z1863 116),Z5568,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2507,Z6976,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z322 71),Z3792,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1194,Z4974,Z1194,Z1194⟩,⟨(R u71 Z2022 71),Z5781,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2735,Z7153,Z2735,Z2735⟩⟩,⟨⟨(R Z543 u76 76),Z4098,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1461,(R Z5134 u84 84),Z1461,Z1461⟩,⟨Z2198,Z6765,Z2198,Z2198⟩,⟨(R u121 Z2955 121),(R Z7296 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4346,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1734,Z5283,Z1734,Z1734⟩,⟨(R Z2293 u76 76),Z6859,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3378,Z7503,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3647,(R Z7741 u28 28),(R u12 Z155 12)⟩,⟨Z1077,Z4666,Z1077,Z1077⟩,⟨Z1931,Z5665,Z1931,Z1931⟩,⟨Z2579,Z7024,Z2579,Z2579⟩⟩,⟨⟨(R u7 Z339 7),Z3840,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5010,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u120 Z2062 120),Z5864,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R Z2770 u125 125),(R Z7195 u80 80),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4146 u84 84),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u62 Z1510 62),(R Z5163 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2225,(R Z6788 u80 80),Z2225,Z2225⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7364,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z833,Z4400,Z833,Z833⟩,⟨Z1763,Z5445,Z1763,Z1763⟩,⟨(R u62 Z2364 62),Z6880,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3443,Z7553,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3451,Z7572,(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z4413,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,Z5454,Z1773,Z1773⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6888,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3665,(R Z7748 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1084,Z4679,Z1084,Z1084⟩,⟨Z1943,Z5674,Z1943,Z1943⟩,⟨(R Z2586 u52 52),Z7046,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 Z344 7),Z3860,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),Z5019,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2070 120),(R Z6061 u28 28),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u62 Z2781 62),Z7202,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4164 u84 84),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u63 Z1566 63),(R Z5179 u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2234,Z6794,Z2234,Z2234⟩,⟨(R u121 Z3047 121),Z7387,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3503,Z7599,(R u65 Z25 65)⟩,⟨(R u90 Z908 90),Z4516,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1819,Z5492,Z1819,Z1819⟩,⟨(R u109 Z2428 109),(R Z6907 u28 28),(R u109 Z2428 109),(R u109 Z2428 109)⟩⟩,⟨⟨Z262,Z3710,Z7798,Z262⟩,⟨(R Z1124 u94 94),(R Z4914 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1966,Z5718,Z1966,Z1966⟩,⟨(R u116 Z2640 116),(R Z7075 u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u65 Z421 65),Z3882,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R Z5061 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2123 121),Z6731,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 Z2842 63),Z7242,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z674,Z4211,Z674,Z674⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),Z5231,(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2250,Z6814,Z2250,Z2250⟩,⟨(R u62 Z3192 62),(R Z7441 u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R Z7646 u28 28),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),Z4562,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1852 116),Z5537,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2479 u64 64),Z6946,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z3763,Z7834,(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),Z4954,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),Z5756,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7123,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨Z493,Z4056,Z493,Z493⟩,⟨Z1388,(R Z5103 u84 84),Z1388,Z1388⟩,⟨Z2175,Z6751,Z2175,Z2175⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7269,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z710 7),Z4248,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),Z5266,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2273,(R Z6842 u28 28),Z2273,Z2273⟩,⟨Z3337,(R Z7470 u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3609,Z7707,Z88⟩,⟨Z1054,Z4613,Z1054,Z1054⟩,⟨Z1894,Z5577,Z1894,Z1894⟩,⟨(R u121 Z2535 121),Z6988,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3808,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1212 120),Z4993,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2041,Z5803,Z2041,Z2041⟩,⟨(R Z2745 u61 61),Z7162,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u12 Z550 12),Z4106,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1472 u61 61),(R Z5142 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2209,Z6774,Z2209,Z2209⟩,⟨(R u121 Z2963 121),Z7307,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z762,Z4356,Z762,Z762⟩,⟨Z1749,Z5298,Z1749,Z1749⟩,⟨(R u109 Z2332 109),Z6865,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3386,Z7515,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3456,(R Z7578 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z4470,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1790,Z5460,Z1790,Z1790⟩,⟨(R u126 Z2388 126),Z6892,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3674,(R Z7753 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1098,Z4695,Z1098,Z1098⟩,⟨Z1950,Z5691,Z1950,Z1950⟩,⟨Z2596,Z7050,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z366 71),Z3864,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1322 90),Z5027,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u120 Z2075 120),Z6713,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7209,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4171 u84 84),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u96 Z1580 96),Z5208,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2238,Z6799,Z2238,Z2238⟩,⟨(R u121 Z3060 121),(R (R Z7401 u28 28) u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3512,Z7608,(R u65 Z29 65)⟩,⟨Z919,Z4530,Z919,Z919⟩,⟨Z1825,Z5501,Z1825,Z1825⟩,⟨Z2434,Z6913,Z2434,Z2434⟩⟩,⟨⟨Z270,Z3716,Z7808,Z270⟩,⟨Z1129,(R Z4919 u84 84),Z1129,Z1129⟩,⟨Z1972,Z5732,Z1972,Z1972⟩,⟨(R u116 Z2645 116),(R Z7079 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u65 Z428 65),Z3886,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,(R Z5067 u84 84),Z1369,Z1369⟩,⟨Z2136,Z6735,Z2136,Z2136⟩,⟨(R u120 Z2854 120),(R Z7250 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z678,Z4218,Z678,Z678⟩,⟨(R u1 Z1666 1),Z5249,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2254,Z6823,Z2254,Z2254⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z7448 u28 28) u80 80),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,Z7663,(R u1 Z45 1)⟩,⟨Z973,Z4570,Z973,Z973⟩,⟨(R u116 Z1856 116),Z5544,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2485,Z6953,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z315 7),Z3778,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),Z4960,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2010 71),Z5769,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z2706 116),(R Z7132 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u12 Z500 12),Z4068,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1392,(R Z5109 u84 84),Z1392,Z1392⟩,⟨(R Z2185 u122 122),Z6755,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2939 57),Z7278,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4326,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1718,Z5272,Z1718,Z1718⟩,⟨Z2280,(R Z6847 u28 28),Z2280,Z2280⟩,⟨Z3353,(R Z7478 u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3632,Z7714,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1067,Z4650,Z1067,Z1067⟩,⟨(R u109 Z1902 109),Z5654,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u121 Z2544 121),Z7003,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3823,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1224 120),Z4998,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2053 u56 56),Z5838,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2757,Z7179,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z557 12),Z4116,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1487,(R Z5148 u84 84),Z1487,Z1487⟩,⟨Z2217,(R Z6781 u80 80),Z2217,Z2217⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7320,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z782 u32 32),Z4378,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1755,Z5305,Z1755,Z1755⟩,⟨(R (R u109 Z2344 109) u125 125),Z6870,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3422,(R Z7526 u28 28),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3475,(R Z7588 u28 28),(R u1 Z17 1)⟩,⟨Z876,Z4485,Z876,Z876⟩,⟨Z1799,Z5467,Z1799,Z1799⟩,⟨(R u126 Z2394 126),Z6896,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3689,(R Z7759 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,Z4715,Z1108,Z1108⟩,⟨Z1955,Z5700,Z1955,Z1955⟩,⟨(R Z2611 u122 122),Z7062,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z387,Z3874,Z387,Z387⟩,⟨(R (R u90 Z1338 90) u122 122),Z5040,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u57 Z2086 57),Z6719,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7217 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z652,(R Z4183 u84 84),Z652,Z652⟩,⟨(R u96 Z1585 96),Z5216,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2242,Z6805,Z2242,Z2242⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7412 u80 80),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3524,Z7618,(R u65 Z33 65)⟩,⟨Z926,Z4535,Z926,Z926⟩,⟨Z1833,Z5523,Z1833,Z1833⟩,⟨Z2454,Z6926,Z2454,Z2454⟩⟩,⟨⟨Z288,Z3753,Z7819,Z288⟩,⟨(R u7 Z1139 7),Z4926,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,Z5738,Z1977,Z1977⟩,⟨(R u116 Z2649 116),Z7100,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u12 Z453 12),Z3919,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1375,(R Z5088 u84 84),Z1375,Z1375⟩,⟨Z2159,Z6741,Z2159,Z2159⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7254 u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z696,Z4230,Z696,Z696⟩,⟨(R u1 Z1675 1),Z5254,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u12 Z2258 12),Z6831,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7455 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,Z7674,(R u65 Z65 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z4582,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u116 Z1860 116),Z5552,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6965,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z3784,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),Z4969,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2018 71),Z5775,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2723,Z7147,Z2723,Z2723⟩⟩,⟨⟨Z538,Z4084,Z538,Z538⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5129 u84 84),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2189,Z6759,Z2189,Z2189⟩,⟨(R u57 Z2946 57),Z7283,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4334,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,Z5279,Z1726,Z1726⟩,⟨(R Z2290 u76 76),Z6856,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3373,Z7495,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3642,Z7724,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1074,Z4658,Z1074,Z1074⟩,⟨Z1924,Z5659,Z1924,Z1924⟩,⟨(R u121 Z2551 121),Z7017,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3833,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1254 57),Z5006,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2057,Z5848,Z2057,Z2057⟩,⟨(R Z2766 u125 125),(R Z7191 u80 80),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4134 u84 84),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5155 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2222,(R Z6785 u80 80),Z2222,Z2222⟩,⟨(R u57 Z3021 57),Z7337,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4396,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,Z5429,Z1760,Z1760⟩,⟨Z2348,Z6875,Z2348,Z2348⟩,⟨Z3437,Z7542,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R Z7592 u28 28),(R u65 Z21 65)⟩,⟨Z887,Z4495,Z887,Z887⟩,⟨Z1815,Z5476,Z1815,Z1815⟩,⟨Z2408,Z6903,Z2408,Z2408⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3694,Z7776,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1115,(R Z4907 u84 84),Z1115,Z1115⟩,⟨Z1960,Z5711,Z1960,Z1960⟩,⟨Z2632,(R Z7071 u80 80),Z2632,Z2632⟩⟩,⟨⟨(R u1 Z401 1),Z3878,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1355,Z5049,Z1355,Z1355⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6724,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u126 Z2816 126),Z7227,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z660,Z4200,Z660,Z660⟩,⟨(R u96 Z1637 96),Z5225,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u12 Z2246 12),Z6810,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u116 Z3117 116),(R Z7419 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,Z7629,(R u1 Z37 1)⟩,⟨Z943,Z4546,Z943,Z943⟩,⟨(R u116 Z1847 116),Z5530,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2472,(R (R Z6936 u28 28) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z295,Z3758,Z7824,Z295⟩,⟨(R u7 Z1146 7),Z4932,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),Z5745,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2665,Z7104,Z2665,Z2665⟩⟩,⟨⟨(R u90 Z483 90),Z3967,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1381,(R Z5095 u84 84),Z1381,Z1381⟩,⟨Z2164,Z6745,Z2164,Z2164⟩,⟨(R u120 Z2914 120),Z7265,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z703 u94 94),Z4238,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),Z5261,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u12 Z2262 12),Z6835,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3326,(R Z7464 u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3594,Z7699,(R u65 Z69 65)⟩,⟨Z1046,Z4599,Z1046,Z1046⟩,⟨(R u116 Z1864 116),Z5570,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u57 Z2509 57),Z6978,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z324 71),Z3801,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1203 u32 32),Z4975,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u71 Z2023 71),Z5784,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2740 u61 61),Z7154,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R Z544 u76 76),Z4099,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1464,(R Z5136 u84 84),Z1464,Z1464⟩,⟨Z2200,Z6767,Z2200,Z2200⟩,⟨(R u121 Z2956 121),(R (R Z7297 u28 28) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4347,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1735,Z5292,Z1735,Z1735⟩,⟨(R Z2294 u76 76),Z6860,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3380,Z7506,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3649,(R Z7742 u28 28),(R u12 Z156 12)⟩,⟨Z1078,Z4667,Z1078,Z1078⟩,⟨Z1936,Z5666,Z1936,Z1936⟩,⟨(R Z2581 u52 52),(R Z7038 u80 80),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u7 Z340 7),Z3841,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5014,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u120 Z2064 120),Z5957,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R Z2771 u125 125),(R Z7196 u80 80),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z599,(R Z4148 u84 84),Z599,Z599⟩,⟨(R u62 Z1520 62),(R Z5172 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2226,(R Z6789 u80 80),Z2226,Z2226⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7377,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z840 65),Z4402,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1764,Z5447,Z1764,Z1764⟩,⟨(R u62 Z2365 62),Z6884,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3445,Z7557,Z3445,Z3445⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36486 ok36486)
