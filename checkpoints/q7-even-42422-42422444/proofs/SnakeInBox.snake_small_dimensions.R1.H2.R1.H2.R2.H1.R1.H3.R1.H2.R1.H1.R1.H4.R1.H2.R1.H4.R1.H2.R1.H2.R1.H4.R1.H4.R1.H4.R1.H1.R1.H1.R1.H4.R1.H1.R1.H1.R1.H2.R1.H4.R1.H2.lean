import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s15563 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117018059967332438) (lf 155653) (lf 155653)) (lf 828759099600830600) (lf 6107603027) (lf 3260743)) (node (node (lf 81000834017446539126980612) (lf 1103496271069052996) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12282388643) (lf 1144036915530023070) (lf 136347495383051)) (node (node (lf 117108257235077) (lf 855774096133701668) (lf 117108257235077) (lf 117108257235077)) (lf 1144019871287656622) (lf 1941677) (lf 7084360458003596869660)) (node (lf 14966579351) (lf 7046995977) (lf 17114783927) (lf 8486529193584326639668))) (node (node (node (lf 1335435) (lf 1103492968507588616) (lf 1335435) (lf 1335435)) (lf 97318390292645) (lf 6376054807) (lf 3252619)) (node (node (lf 1433739) (lf 828744803935240200) (lf 1433739) (lf 1433739)) (lf 135802505322663) (lf 1859779) (lf 1117015861950873696)) (node (node (lf 6715326495144419672198) (lf 999907981276201030) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 14161584323) (lf 140203907735783) (lf 810742494819418156)) (node (lf 864778000343957648) (lf 1679437) (lf 1720444884563640382) (lf 9372062982216054931510))) (node (node (node (lf 10000343173) (lf 1103489670777962516) (lf 10000343173) (lf 10000343173)) (lf 4228243499) (lf 991317) (lf 1008892087498440732)) (node (node (lf 14026940557) (lf 891787499989942280) (lf 14026940557) (lf 14026940557)) (lf 12416622745) (lf 127008828350631) (lf 9150395792063801491480)) (node (lf 828746454143238280) (lf 117111747289221) (lf 62129454063665) (lf 8265096202707324796972)) (node (lf 88255274414894044026257412) (lf 5436465227) (lf 3293453) (lf 1144037459110920250))) (node (node (node (lf 1630343) (lf 134701315325990) (lf 1630343) (lf 1630343)) (lf 11879702701) (lf 14832853197) (lf 864790088797028363)) (node (node (lf 14161207443) (lf 666609717644263436) (lf 14161207443) (lf 14161207443)) (lf 434221) (lf 66528037642341) (lf 954846689658306584)) (node (lf 14832345229) (lf 1035941177349128326) (lf 1859795) (lf 864790090273521716)) (node (lf 88859811120685952352403462) (lf 16040714443) (lf 3195173) (lf 1117004865827684428)))) (node (node (node (node (lf 548875) (lf 9150621013826612281444) (lf 548875) (lf 548875)) (lf 101166882275464) (lf 14295916691) (lf 3342667)) (node (node (lf 6346382602072256233604) (lf 134703462809670) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 99517816152213) (lf 15101321425) (lf 1026926277485690944)) (node (node (lf 117110136283269) (lf 936849888703545382) (lf 117110136283269) (lf 117110136283269)) (lf 1581121) (lf 15906676941) (lf 9150395794262824747036)) (node (lf 12953313433) (lf 860169) (lf 16712122612) (lf 9150620987438333214772))) (node (node (node (lf 1597603) (lf 1103463281961631756) (lf 1597603) (lf 1597603)) (lf 130303739076749) (lf 712789) (lf 3219847)) (node (node (lf 1433759) (lf 7305649318299359805448) (lf 1433759) (lf 1433759)) (lf 9076626847213796245654) (lf 1603338648727339076) (lf 6641530511643681980440)) (node (node (lf 819742003734659206) (lf 891817186803892286) (lf 819742003734659206) (lf 819742003734659206)) (lf 15235342531) (lf 140203907735727) (lf 8264952087519248678956)) (node (lf 1008911880251703440) (lf 112713566560397) (lf 140204243271870) (lf 1116998268757737530))) (node (node (node (lf 13221601413) (lf 134702523695130) (lf 13221601413) (lf 13221601413)) (lf 11879702695) (lf 794649) (lf 819749699509993516)) (node (node (lf 1450129) (lf 5682263784414951669772) (lf 1450129) (lf 1450129)) (lf 16711688377) (lf 135805189808295) (lf 819738700836945944)) (node (lf 85232590957989897410068490) (lf 954875284410613892) (lf 132507124990160) (lf 1116987273641639980)) (node (lf 125906229436579) (lf 5302214727) (lf 3260687) (lf 954868679890862144))) (node (node (node (lf 684626317392527492) (lf 1103489672254357546) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879686289) (lf 15101304989) (lf 1026919680415924276)) (node (node (lf 29139004497941) (lf 792710507210866700) (lf 29139004497941) (lf 29139004497941)) (lf 35738356244535) (lf 16040960171) (lf 1008889885857857560)) (node (lf 4228112411) (lf 4765294601) (lf 2040053) (lf 954862082821095476)) (node (lf 15503646887) (lf 7583965261) (lf 3227943) (lf 1026937269984608340)))) (node (node (node (node (lf 1106053) (lf 1103464381204840456) (lf 1106053) (lf 1106053)) (lf 11745468587) (lf 5704818709) (lf 3375461)) (node (node (lf 647199) (lf 134706147213416) (lf 647199) (lf 647199)) (lf 9002839869819446395028) (lf 6913040483) (lf 1008922873824018516)) (node (node (lf 7822230220957683957892) (lf 792726999885283370) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12953526449) (lf 69826572574823) (lf 1008892084880883740)) (node (lf 15100780697) (lf 12175256455500754599946) (lf 16712106168) (lf 1008906378532044854))) (node (node (node (lf 2483101701) (lf 134702523580428) (lf 2483101701) (lf 2483101701)) (lf 1062944631225090188) (lf 8120967255) (lf 774702708119928856)) (node (node (lf 1187857) (lf 999900281473581064) (lf 1187857) (lf 1187857)) (lf 101717107974297) (lf 1099008066820014244) (lf 774702702684110872)) (node (node (lf 1677910025) (lf 909835983359918150) (lf 1677910025) (lf 1677910025)) (lf 5704884293) (lf 17114718415) (lf 954857684640153644)) (node (lf 2885984291) (lf 121510062301325) (lf 3318163) (lf 1117009263874179130))) (node (node (node (lf 1105927) (lf 134702523777060) (lf 1105927) (lf 1105927)) (lf 12819226795) (lf 52232909840411) (lf 94567328825388)) (node (node (lf 1543675923) (lf 6493920523659648335884) (lf 1543675923) (lf 1543675923)) (lf 34638576050203) (lf 1108012517094375590) (lf 954846689523875864)) (node (lf 8043492070650799079562) (lf 1026937276964839556) (lf 132506990543024) (lf 8855473077860397006892)) (node (lf 15369412773) (lf 7449731143) (lf 3195157) (lf 1008911876090413120))) (node (node (node (lf 614411) (lf 1103496269726875696) (lf 614411) (lf 614411)) (lf 16174817457) (lf 1826911) (lf 100064886734902)) (node (node (lf 83418980732527781374738436) (lf 7674737328758622568468) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106115691372719) (lf 130857723248842) (lf 8855464059666025971736)) (node (lf 6375858207) (lf 860231) (lf 2023543) (lf 1008905279020646452)) (node (lf 11208532105) (lf 132505178579089) (lf 3195179) (lf 9150593983432754987092)))) (node (node (node (node (lf 1597573) (lf 134702523547656) (lf 1597573) (lf 1597573)) (lf 26941055131685) (lf 1098995421161226388) (lf 3342703)) (node (node (lf 1302673) (lf 7231790284410349322248) (lf 1302673) (lf 1302673)) (lf 34638307581975) (lf 15369789603) (lf 123154362794070)) (node (node (lf 84023517438318590189256710) (lf 891817192172601406) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 5033730115) (lf 16175194343) (lf 9150449837458353291292)) (node (lf 12953264273) (lf 13893198019) (lf 16376496348) (lf 954863182332723254))) (node (node (node (lf 2483200005) (lf 134699570495500) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 8120885273) (lf 1026904287253135384)) (node (node (lf 5435957257) (lf 7674728314962298044424) (lf 5435957257) (lf 5435957257)) (lf 16711622839) (lf 57731273252903) (lf 9150359763266782461976)) (node (lf 10268876937) (lf 117111747289283) (lf 1974385) (lf 8265006130714777223212)) (node (lf 12013887651) (lf 8707854109071898132620) (lf 3227913) (lf 1026943867054456890))) (node (node (node (lf 581639) (lf 134701181108260) (lf 581639) (lf 581639)) (lf 16040583343) (lf 999920078253801626) (lf 1080958477897957420)) (node (node (lf 12013707411) (lf 7305577262904345001996) (lf 12013707411) (lf 12013707411)) (lf 483357) (lf 7047274597) (lf 7822284261949826400280)) (node (lf 1286173) (lf 113263053914246) (lf 2007251) (lf 954862082686664756)) (node (lf 8412526040113556504708) (lf 14966989007) (lf 3277079) (lf 8486529200181396406336))) (node (node (node (lf 1663115) (lf 134704134553680) (lf 1663115) (lf 1663115)) (lf 3959857203) (lf 140202833862815) (lf 123154631229498)) (node (node (lf 117110136283283) (lf 891795196571336726) (lf 117110136283283) (lf 117110136283283)) (lf 140200686117023) (lf 130857051963562) (lf 774704901707366428)) (node (lf 1826975) (lf 7047094341) (lf 17114800375) (lf 8486511179185817124916)) (node (lf 12416589989) (lf 1080978823360118928) (lf 3309873) (lf 9150666041026793046100))))) (node (node (node (node (node (lf 286725) (lf 1144050653250650198) (lf 286725) (lf 286725)) (lf 101166882275492) (lf 6107619411) (lf 3293511)) (node (node (lf 112711552868493) (lf 134703328591940) (lf 112711552868493) (lf 112711552868493)) (lf 12282388627) (lf 1843297) (lf 136348770959418)) (node (node (lf 117110136316053) (lf 855785095410728998) (lf 117110136316053) (lf 117110136316053)) (lf 1144019871287656606) (lf 16175177957) (lf 7822230220953321111580)) (node (lf 14966841503) (lf 860241) (lf 16577781943) (lf 8855464075059188760628))) (node (node (node (lf 1597579) (lf 1103496267042521096) (lf 1597579) (lf 1597579)) (lf 97318390292621) (lf 5839052823) (lf 3424633)) (node (node (lf 1695883) (lf 7305586267904576503816) (lf 1695883) (lf 1695883)) (lf 7010591510958326464662) (lf 1859747) (lf 1080989264223535204)) (node (node (lf 711652314142883974) (lf 108864000032838) (lf 711652314142883974) (lf 711652314142883974)) (lf 15235326147) (lf 132507192058063) (lf 7084360466799689891884)) (node (lf 1008893188419813520) (lf 1495239061920104516) (lf 140204310388959) (lf 954868679756480570))) (node (node (node (lf 11074084997) (lf 134700107366420) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 696345) (lf 1026906486276390940)) (node (node (lf 1187977) (lf 936823496263729160) (lf 1187977) (lf 1187977)) (lf 16711622837) (lf 135805726941383) (lf 819738698957897752)) (node (lf 50031738724379) (lf 125907840311429) (lf 1657386792662138960) (lf 9150539918246993887276)) (node (lf 11611185315) (lf 5436465223) (lf 3162383) (lf 1080989262411497530))) (node (node (node (lf 1122313) (lf 1103512761730449446) (lf 1122313) (lf 1122313)) (lf 12953460911) (lf 14832853149) (lf 864790093830291508)) (node (node (lf 12013756563) (lf 8781316788803793485836) (lf 12013756563) (lf 12013756563)) (lf 434205) (lf 7584161893) (lf 8265096191712208519192)) (node (lf 990878240020267148) (lf 5436399685) (lf 1859763) (lf 8265006135112823734324)) (node (lf 12282290339) (lf 14966972615) (lf 3309861) (lf 8855464088253328293964)))) (node (node (node (node (lf 286739) (lf 9150666049822886068324) (lf 286739) (lf 286739)) (lf 101166882259080) (lf 14698569923) (lf 3457357)) (node (node (lf 7526974222789667537028) (lf 1103512763877933126) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 101716973625493) (lf 15101305041) (lf 1080969473014235200)) (node (node (lf 6641530511650192507012) (lf 101166210678822) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115691389105) (lf 15906676909) (lf 864776894657544220)) (node (lf 15100797081) (lf 1663051) (lf 136905708437688) (lf 9150666023434607001652))) (node (node (node (lf 7158066364012550996100) (lf 1103472078054785036) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 792728653582860428) (lf 8120885333) (lf 3383707)) (node (node (lf 1695903) (lf 882806691161735176) (lf 1695903) (lf 1695903)) (lf 9076653869361651826838) (lf 1099008066820260036) (lf 702645108646051864)) (node (node (lf 1253401) (lf 7674737355146901635140) (lf 1253401) (lf 1253401)) (lf 15235375299) (lf 17114718439) (lf 8412526040109193527340)) (node (lf 1008911880117485712) (lf 121510062301381) (lf 140204243140798) (lf 1008918473160097850))) (node (node (node (lf 11074183301) (lf 1103489671180615706) (lf 11074183301) (lf 11074183301)) (lf 12819243183) (lf 8120967193) (lf 94567328596012)) (node (node (lf 1712273) (lf 6051198665889813790732) (lf 1712273) (lf 1712273)) (lf 136902151184537) (lf 1108016365720846534) (lf 9150404799263056248856)) (node (lf 120407194837147) (lf 1026932878448541828) (lf 132507124990128) (lf 9150593961442522431532)) (node (lf 12148121765) (lf 6375989323) (lf 3293455) (lf 8265096213702441074752))) (node (node (node (lf 106507) (lf 1103490771766001706) (lf 106507) (lf 106507)) (lf 16174686381) (lf 14832804045) (lf 1080962875944468532)) (node (node (lf 46731190542357) (lf 855760901994168332) (lf 46731190542357) (lf 46731190542357)) (lf 69823350956091) (lf 16040878283) (lf 1116976278525362200)) (node (lf 6375596059) (lf 663623) (lf 2007269) (lf 8265096207105371308084)) (node (lf 8486322024707295297670) (lf 132505178595533) (lf 3260711) (lf 1117009263874195540)))) (node (node (node (node (lf 1138821) (lf 1103472077786349576) (lf 1138821) (lf 1138821)) (lf 11611234467) (lf 121510330671253) (lf 3457381)) (node (node (lf 81605370723245044590002182) (lf 5460866824533992112136) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1098977826827436180) (lf 15504023779) (lf 1026937272601968724)) (node (node (lf 7822230220957885309060) (lf 855777394668585002) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106115624272048) (lf 13503521126143398363182) (lf 1116978477548388380)) (node (lf 12953297041) (lf 13893214411) (lf 2007277) (lf 1116992771199549494))) (node (node (node (lf 4630585349) (lf 1103489670241091596) (lf 4630585349) (lf 4630585349)) (lf 1062946280693858444) (lf 6510272537) (lf 83572212318232)) (node (node (lf 1140957193) (lf 101164197412872) (lf 1140957193) (lf 1140957193)) (lf 12953526455) (lf 1892455) (lf 7822194189957278826520)) (node (node (lf 10268893333) (lf 936857581124190278) (lf 10268893333) (lf 10268893333)) (lf 6778626117) (lf 17114718383) (lf 1008900880973905964)) (node (lf 2886000675) (lf 121509793800333) (lf 3482023) (lf 1144030862041055290))) (node (node (node (lf 73735) (lf 1103489671851704356) (lf 73735) (lf 73735)) (lf 16040452267) (lf 122610245001371) (lf 981879286095626284)) (node (node (lf 1812111379) (lf 828743704692031500) (lf 1812111379) (lf 1812111379)) (lf 532539) (lf 1108016365720617126) (lf 83568655548440)) (node (lf 981871590655615114) (lf 6912925767) (lf 1666396739890462770) (lf 9150620983040286703660)) (node (lf 15369281669) (lf 7449862223) (lf 3162391) (lf 1026926274868330560))) (node (node (node (lf 1155211) (lf 134701986414640) (lf 1155211) (lf 1155211)) (lf 16174686353) (lf 105785658223678075989245982) (lf 105557411708939)) (node (node (lf 99516071190675) (lf 891794097059708948) (lf 99516071190675) (lf 99516071190675)) (lf 106115691372703) (lf 130857723248810) (lf 9150611964845915668504)) (node (lf 1302683) (lf 581641) (lf 8523817079) (lf 1026919677798563892)) (node (lf 12416589991) (lf 132506252353681) (lf 3178801) (lf 8486529211176512684116)))) (node (node (node (node (lf 1204359) (lf 1103486371437723656) (lf 1204359) (lf 1204359)) (lf 26941055131661) (lf 9003002017000365523092) (lf 3457393)) (node (node (lf 1433745) (lf 7305577260705321746440) (lf 1433745) (lf 1433745)) (lf 105015777091751) (lf 1892579) (lf 136348502523990)) (node (node (lf 84023517546408279781031942) (lf 104465953521726) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 5033746499) (lf 17114734831) (lf 9150539909450900865052)) (node (lf 15100747921) (lf 14698537163) (lf 2089087) (lf 9150539923744552026166))) (node (node (node (lf 4630683653) (lf 1103472078591655956) (lf 4630683653) (lf 4630683653)) (lf 4228259887) (lf 794709) (lf 1080947482781679640)) (node (node (lf 5436219409) (lf 882780300735184904) (lf 5436219409) (lf 5436219409)) (lf 12953526453) (lf 61029808136231) (lf 9371720692151699734552)) (node (lf 12416393365) (lf 125907840311491) (lf 62129856913489) (lf 9150449846254446313516)) (node (lf 15235113123) (lf 8707854107422429315212) (lf 3293449) (lf 1035951066443415610))) (node (node (node (lf 1122439) (lf 1103489671985922086) (lf 1122439) (lf 1122439)) (lf 11215908654132681342992) (lf 990912328639266970) (lf 1116987274916986924)) (node (node (lf 14161191059) (lf 7453151215494289850380) (lf 14161191059) (lf 14161191059)) (lf 532533) (lf 66528037642343) (lf 864774697110732824)) (node (lf 15944730714125) (lf 1035941177349128326) (lf 2023651) (lf 1008905279020417076)) (node (lf 10846928735012479320070) (lf 16040730831) (lf 3293463) (lf 9372062987713613070400))) (node (node (node (lf 1155085) (lf 16443179112) (lf 1155085) (lf 1155085)) (lf 12282405043) (lf 140202699612319) (lf 125353654517818)) (node (node (lf 99516339658901) (lf 936831192845123606) (lf 99516339658901) (lf 99516339658901)) (lf 140200551833775) (lf 1974509) (lf 7084324429206577840156)) (node (lf 12819095707) (lf 5436383241) (lf 16712130791) (lf 8855446060660679245876)) (node (lf 11879620745) (lf 1080987069898670224) (lf 3350935) (lf 1117012562409111638))))) (node (node (node (node (node (lf 155659) (lf 8486529217773582450784) (lf 155659) (lf 155659)) (lf 96768164659336) (lf 14698586323) (lf 3342663)) (node (node (lf 112710479093893) (lf 1103496271203270726) (lf 112710479093893) (lf 112710479093893)) (lf 1482805) (lf 6510338129) (lf 139647305891898)) (node (node (lf 99516339626117) (lf 882806693175001126) (lf 99516339626117) (lf 99516339626117)) (lf 1144019871287591070) (lf 16175177933) (lf 8264952078723155656732)) (node (lf 10671595673) (lf 663561) (lf 2039929) (lf 9150611980239078457396))) (node (node (node (lf 1335443) (lf 134699302060040) (lf 1335443) (lf 1335443)) (lf 97318390243469) (lf 52232641372183) (lf 3449251)) (node (node (lf 1302663) (lf 675614717875765256) (lf 1302663) (lf 1302663)) (lf 9076653869361651925158) (lf 1876069) (lf 1080990363735162982)) (node (node (lf 819738705199775878) (lf 114361558171728) (lf 819738705199775878) (lf 819738705199775878)) (lf 13624729795) (lf 132507192058031) (lf 7822230229749414133804)) (node (lf 1008911880251736216) (lf 114912724082885) (lf 140203773386943) (lf 105558888153146))) (node (node (node (lf 13221568645) (lf 1103490770423824406) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 8120868889) (lf 1035913685531148316)) (node (node (lf 11879456905) (lf 999873891047030792) (lf 11879456905) (lf 11879456905)) (lf 136901614280857) (lf 135805726941351) (lf 7084369463003828371480)) (node (lf 50031738740763) (lf 125908377182341) (lf 132507191877809) (lf 9371900847131911159852)) (node (lf 12148056227) (lf 6376005711) (lf 3211535) (lf 1117019159478976570))) (node (node (node (lf 9739988966106397196292) (lf 1103478677137915946) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16174686383) (lf 15101305045) (lf 98965106901044)) (node (node (lf 14161240211) (lf 738667311682322444) (lf 14161240211) (lf 14161240211)) (lf 368669) (lf 8121032805) (lf 9150539907251877609496)) (node (lf 1302559) (lf 581701) (lf 1728691) (lf 9150449850652492824628)) (node (lf 12282355879) (lf 16040714439) (lf 3162407) (lf 9150611993433217990732)))) (node (node (node (node (lf 548899) (lf 9150666050922397696102) (lf 548899) (lf 548899)) (lf 10994466657705893576714) (lf 14698569875) (lf 3277151)) (node (node (lf 7527046280383705464964) (lf 134704133898320) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1098979476296319140) (lf 123709958095056) (lf 1116998270033264704)) (node (node (lf 7822122132367603810436) (lf 855775195645329446) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12953575609) (lf 15906480301) (lf 954848888547131420)) (node (lf 10537345169) (lf 12175202411205714526218) (lf 136905708437688) (lf 954863182198292534))) (node (node (node (lf 872488965) (lf 1103475376589717516) (lf 872488965) (lf 872488965)) (lf 1062946280693907620) (lf 5839167513) (lf 3441023)) (node (node (lf 1695919) (lf 891813890416492552) (lf 1695919) (lf 1695919)) (lf 106115288719541) (lf 1099008066820260004) (lf 7084252369413516525592)) (node (node (lf 13745439023113) (lf 891820485338775620) (lf 13745439023113) (lf 13745439023113)) (lf 8338874188302428700867) (lf 16040911055) (lf 9150395803058917769260)) (node (lf 1335331) (lf 130306155323589) (lf 140203706269886) (lf 116554004594746))) (node (node (node (lf 13221666949) (lf 1103475378200330276) (lf 13221666949) (lf 13221666949)) (lf 16040468655) (lf 991257) (lf 864785695783780396)) (node (node (lf 14027202705) (lf 6124985642184786214924) (lf 14027202705) (lf 14027202705)) (lf 16711622809) (lf 1108016365720846502) (lf 9371765728147973521432)) (node (lf 120407060603027) (lf 1026937276495052932) (lf 1085498367919390896) (lf 8486529189186280128556)) (node (lf 15369347237) (lf 7449731147) (lf 3326223) (lf 9150539929242110165056))) (node (node (node (lf 221195) (lf 134701583761450) (lf 221195) (lf 221195)) (lf 132504104607917) (lf 14832803997) (lf 1116991671687872523)) (node (node (lf 46732801155093) (lf 891789699013197836) (lf 46732801155093) (lf 46732801155093)) (lf 69823350956087) (lf 16040878251) (lf 1143997876692238360)) (node (lf 4228112407) (lf 7047094343) (lf 2007253) (lf 8412670159695316156468)) (node (lf 11879637157) (lf 132506252353743) (lf 3309863) (lf 1144030862041071700)))) (node (node (node (node (lf 1204357) (lf 1103475376321282056) (lf 1204357) (lf 1204357)) (lf 783720904639398026) (lf 1098999269653364932) (lf 3285391)) (node (node (lf 1187979) (lf 7305541231908302716936) (lf 1187979) (lf 1187979)) (lf 1098979476296204436) (lf 1876195) (lf 1080980468130512980)) (node (node (lf 47832447000599) (lf 855780693203468336) (lf 47832447000599) (lf 47832447000599)) (lf 1597507) (lf 110621361578709332299202606) (lf 7822284264148849655836)) (node (lf 15100780689) (lf 13758980291) (lf 2007261) (lf 7822284278442500816950))) (node (node (node (lf 1409392645) (lf 1103490769752735756) (lf 1409392645) (lf 1409392645)) (lf 1433647) (lf 991319) (lf 83571944112152)) (node (node (lf 3288473613) (lf 855758702970912776) (lf 3288473613) (lf 3288473613)) (lf 106115288719513) (lf 61029942616135) (lf 774702704563159064)) (node (node (lf 12416393367) (lf 999907975907491910) (lf 12416393367) (lf 12416393367)) (lf 6778691653) (lf 140203773452495) (lf 1116987273641410604)) (node (lf 11476967587) (lf 130305886822541) (lf 3178761) (lf 123151745466426))) (node (node (node (lf 188423) (lf 1103490771363348516) (lf 188423) (lf 188423)) (lf 12819226791) (lf 999920078253867210) (lf 1008900883859898412)) (node (node (lf 1812127763) (lf 7010429357724455305228) (lf 1812127763) (lf 1812127763)) (lf 483381) (lf 62129454243941) (lf 1008889885857628184)) (node (lf 981870491076804746) (lf 98531217821735768159698950) (lf 2023669) (lf 9150666019036560490540)) (node (lf 125906229502117) (lf 14027448523) (lf 3211543) (lf 1116998268757917760))) (node (node (node (lf 1269899) (lf 134703329247300) (lf 1269899) (lf 1269899)) (lf 8855301943827497320592) (lf 140202833862875) (lf 105562444922938)) (node (node (lf 99516339626131) (lf 828747003898052630) (lf 99516339626131) (lf 99516339626131)) (lf 140200686117047) (lf 130857723052202) (lf 9150666008041444212760)) (node (lf 1302679) (lf 7047012361) (lf 8523800679) (lf 1116991671688151092)) (node (lf 11879637129) (lf 1080987069898670284) (lf 3211569) (lf 8855464092651374805076)))) (node (node (node (node (lf 1597575) (lf 1103489669972656136) (lf 1597575) (lf 1597575)) (lf 24741897609229) (lf 1098999269653250196) (lf 3482023)) (node (node (lf 1695889) (lf 7674512142180183867400) (lf 1695889) (lf 1695889)) (lf 105015777091735) (lf 15504007363) (lf 1026943869671735392)) (node (node (lf 100615582834835) (lf 891820490707484740) (lf 100615582834835) (lf 100615582834835)) (lf 13356277955) (lf 16175194319) (lf 1116978477548617756)) (node (lf 15101075609) (lf 14698504387) (lf 69826438225983) (lf 9371900852629469298742))) (node (node (node (lf 4630814725) (lf 1103478675661520916) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 8120967253) (lf 774704907143184412)) (node (node (lf 9731940489) (lf 7674737322161552801800) (lf 9731940489) (lf 9731940489)) (lf 106115288703129) (lf 131407143526599) (lf 810731499703140376)) (node (lf 101715094446217) (lf 125908377182403) (lf 62129856913457) (lf 7822338316140471222316)) (node (lf 55528894341157) (lf 8707854109071898083468) (lf 3195149) (lf 1080987063388209210))) (node (node (node (lf 1237127) (lf 1103490771497566246) (lf 1237127) (lf 1237127)) (lf 11216124826914795126800) (lf 15101305051) (lf 98959939239947)) (node (node (lf 10403111059) (lf 7674512144379207122956) (lf 10403111059) (lf 10403111059)) (lf 532525) (lf 7584161895) (lf 9150449835259330035736)) (node (lf 10537361549) (lf 126457193447558) (lf 2023635) (lf 1116991671687921716)) (node (lf 10847144907794593103878) (lf 13893198023) (lf 3195163) (lf 8855392030659290234956))) (node (node (node (lf 80999653353768227677749252) (lf 134702925938750) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12148170915) (lf 9371954918371161129118) (lf 126453166161978)) (node (node (lf 117108525703317) (lf 765702103586127908) (lf 117108525703317) (lf 117108525703317)) (lf 140200551833759) (lf 1941733) (lf 8412490002516081475612)) (node (lf 14966579355) (lf 860229) (lf 16712130743) (lf 9150593965840568942644)) (node (lf 12416491657) (lf 1080987069898653840) (lf 3211591) (lf 1117015860944044118))))) (node (node (node (node (node (lf 286731) (lf 8855473108646722584676) (lf 286731) (lf 286731)) (lf 101166211170440) (lf 14295916739) (lf 3195211)) (node (node (lf 112711552966797) (lf 1103503967784779846) (lf 112711552966797) (lf 112711552966797)) (lf 101716973740181) (lf 123710025212113) (lf 105562176667712)) (node (node (lf 117110136348821) (lf 891813892429758502) (lf 117110136348821) (lf 117110136348821)) (lf 1144019320927797406) (lf 16175177901) (lf 8412526031313100505116)) (node (lf 15100797085) (lf 7047094281) (lf 206716307161192) (lf 8855473082258443518004))) (node (node (node (lf 1597587) (lf 1103512759717183496) (lf 1597587) (lf 1597587)) (lf 130304007577741) (lf 6510272597) (lf 3187075)) (node (node (lf 1695879) (lf 7305604282303086018568) (lf 1695879) (lf 1695879)) (lf 9076653869361651925142) (lf 57731139018789) (lf 1117024657037197319)) (node (node (lf 819742003801809030) (lf 882809987549134910) (lf 819742003801809030) (lf 819742003801809030)) (lf 14161600707) (lf 140203907735759) (lf 810742496698466348)) (node (lf 1008911880251736208) (lf 114912724082829) (lf 140204243271902) (lf 1008911876090232890))) (node (node (node (lf 11074117765) (lf 134700241584150) (lf 11074117765) (lf 11074117765)) (lf 11879702699) (lf 991329) (lf 810742500255236140)) (node (node (lf 14026940553) (lf 5534689831825006821388) (lf 14026940553) (lf 14026940553)) (lf 12953526425) (lf 131407143297191) (lf 7822239225953552613400)) (node (lf 85231410240267290920763402) (lf 1026937276964839618) (lf 132507057660081) (lf 1008900880974135340)) (node (lf 15369281699) (lf 7449747535) (lf 3244303) (lf 1144050653250650170))) (node (node (node (lf 10268844169) (lf 134702523826218) (lf 10268844169) (lf 10268844169)) (lf 12953460909) (lf 15101305037) (lf 1008905281637974068)) (node (node (lf 1220629) (lf 765688909446594572) (lf 1220629) (lf 1220629)) (lf 1564735) (lf 8121098345) (lf 9371900836136794882072)) (node (lf 2080595991) (lf 7047012421) (lf 1108019663920054450) (lf 8265060178308352278580)) (node (lf 15503581351) (lf 16040845519) (lf 3211559) (lf 1008922871206690900)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1103458883646619656) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 10994520702000933650442) (lf 1744981) (lf 3318163)) (node (node (lf 253969) (lf 1103512764549021776) (lf 253969) (lf 253969)) (lf 1098979476296319124) (lf 1859683) (lf 116557292945492)) (node (node (lf 7822230218758660702340) (lf 891803992664358950) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953575601) (lf 1957999) (lf 85767678803996)) (node (lf 12953297049) (lf 12175256455500821782538) (lf 136905708437688) (lf 100061329965110))) (node (node (node (lf 1409359877) (lf 1103478675124649996) (lf 1409359877) (lf 1409359877)) (lf 1062946280693907596) (lf 794711) (lf 3473791)) (node (node (lf 7600842271574581133446) (lf 936849886690279432) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 12416639157) (lf 9003074083391570215076) (lf 9150287705672744402968)) (node (node (lf 1677910037) (lf 936856481612562500) (lf 1677910037) (lf 1677910037)) (lf 1613893) (lf 16040911023) (lf 864785690750566444)) (node (lf 2617548835) (lf 114912724033677) (lf 3195139) (lf 1008922871206674490))) (node (node (node (lf 13221798021) (lf 1103478676735262756) (lf 13221798021) (lf 13221798021)) (lf 11745452199) (lf 1794139) (lf 954857688331354156)) (node (node (lf 1204243) (lf 6272559594774731063308) (lf 1204243) (lf 1204243)) (lf 9150449853405433594008) (lf 1071983720075411622) (lf 864774695634288664)) (node (lf 711654513434574986) (lf 8412670172895966150788) (lf 132507124760752) (lf 9150611975841031946284)) (node (lf 12148056197) (lf 6375989319) (lf 3178773) (lf 9371900858127027437632))) (node (node (node (lf 352267) (lf 1103490772168654896) (lf 352267) (lf 352267)) (lf 12953460881) (lf 14832738461) (lf 1116991672963498036)) (node (node (lf 46732801187861) (lf 7305793440084505690132) (lf 46732801187861) (lf 46732801187861)) (lf 69823216705591) (lf 16040681643) (lf 9150593950447406153752)) (node (lf 6375596055) (lf 5436399625) (lf 2007221) (lf 9150539922645040398388)) (node (lf 12416508069) (lf 132506252353741) (lf 3326247) (lf 9150566961834990714964)))) (node (node (node (node (lf 1335429) (lf 1103478674856214536) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 1098999269653364884) (lf 3309935)) (node (node (lf 1187975) (lf 5534689829625983565832) (lf 1187975) (lf 1187975)) (lf 1499191) (lf 15369789635) (lf 1117009264881107028)) (node (node (lf 84022336846697872777953286) (lf 891809490222497840) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4765294659) (lf 13503584176538181550126) (lf 864776896133988380)) (node (lf 15101075613) (lf 14698520779) (lf 1941725) (lf 9150449851752004452406))) (node (node (node (lf 2483134469) (lf 1103496267310956556) (lf 2483134469) (lf 2483134469)) (lf 3288719403) (lf 712729) (lf 1008889888475185176)) (node (node (lf 3288473609) (lf 7305793433487435923464) (lf 3288473609) (lf 3288473609)) (lf 12416639129) (lf 61029942616103) (lf 8264916047727113371672)) (node (lf 101715094462601) (lf 55531042086981) (lf 9372026984762097385646) (lf 7822284272944942678060)) (node (lf 11476983971) (lf 8707854109071898132676) (lf 3211529) (lf 136347495612474))) (node (node (node (lf 319495) (lf 1103496268921569316) (lf 319495) (lf 319495)) (lf 16040452263) (lf 999920078253867162) (lf 1026915282369413164)) (node (node (lf 10134659219) (lf 7231790286609372577804) (lf 10134659219) (lf 10134659219)) (lf 483373) (lf 66527500755045) (lf 1143997876692008984)) (node (lf 981871590588432522) (lf 127007486173379) (lf 2007267) (lf 864790088797077556)) (node (lf 125906229436549) (lf 14027448519) (lf 3227927) (lf 9150593972437638709312))) (node (node (node (lf 1400971) (lf 134703463465030) (lf 1400971) (lf 1400971)) (lf 3691421747) (lf 140202833862863) (lf 116557561364538)) (node (node (lf 117108525670547) (lf 882787997316579350) (lf 117108525670547) (lf 117108525670547)) (lf 140200686117039) (lf 129757540335786) (lf 6641602571436743295004)) (node (lf 1564831) (lf 663621) (lf 8523800631) (lf 8412724202890844700724)) (node (lf 12416508041) (lf 1008921229322190992) (lf 3244337) (lf 9150611997831264501844)))) (node (node (node (node (lf 1204363) (lf 1103490769484300296) (lf 1204363) (lf 1204363)) (lf 26941055082509) (lf 6376054855) (lf 3359091)) (node (node (lf 1302667) (lf 8191020976244990836744) (lf 1302667) (lf 1302667)) (lf 101717107859607) (lf 15504007331) (lf 1080987065200279648)) (node (node (lf 100615985504407) (lf 936857586492899398) (lf 100615985504407) (lf 100615985504407)) (lf 13624713411) (lf 16175194287) (lf 8855464061865049227292)) (node (lf 15101075601) (lf 8043708269824413548682) (lf 1720444884563640414) (lf 1116992771199778870))) (node (node (node (lf 9463472261) (lf 134702523645972) (lf 9463472261) (lf 9463472261)) (lf 3154468903) (lf 6510256153) (lf 85771235573788)) (node (node (lf 1187981) (lf 8191246156226359771144) (lf 1187981) (lf 1187981)) (lf 136902151184565) (lf 131407143526567) (lf 7084360455804573614104)) (node (lf 12416393353) (lf 125908377247941) (lf 62129856716849) (lf 954857684774584364)) (node (lf 10773132750418740527108) (lf 1695823) (lf 3244301) (lf 1117015860944044090))) (node (node (node (lf 1368199) (lf 1103496269055787046) (lf 1368199) (lf 1368199)) (lf 11216124835161333678096) (lf 14832853205) (lf 98965375107124)) (node (node (lf 12013723795) (lf 8191020978444014092300) (lf 12013723795) (lf 12013723795)) (lf 532509) (lf 8121032807) (lf 9371810764144247308312)) (node (lf 14832345237) (lf 126457663250566) (lf 2023603) (lf 7822284277342989189172)) (node (lf 10847144912193109417990) (lf 14966972619) (lf 3244315) (lf 9150539935839179931724))) (node (node (node (lf 81000833945388945089052676) (lf 1103490773510832196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 12148170899) (lf 1144037465621381278) (lf 131950724382778)) (node (node (lf 99516071190661) (lf 792723701350400036) (lf 99516071190661) (lf 99516071190661)) (lf 864796144030826654) (lf 1941709) (lf 810733698726395932)) (node (lf 12819095703) (lf 565257) (lf 17114783975) (lf 9371954894725486215220)) (node (lf 12416589961) (lf 5839167571) (lf 3227975) (lf 1035953265466703958))))))
set_option maxRecDepth 524288 in
private def p15563 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x27de18f834893eb117c202841693e715ac2cc49f1857a0a524f7c2710a9527b62b7859893d7125427849e9893200aa4f3c56f13cb14042cc49e38932125c01545298a5202ba4f0c195030e02ba4efc107052527760e8828c8c07099c18945ff80ae180c2ff89730b8e001c0ee49bf8092022a4c6c0cb137d25860bc80cb1319184e02a84250c26258408d49db893613c24ecc03f011526b628683ba822f05b414c8116841b13f44d641b1843206c410649d782fe048a4eac54507f5267e251899e897b12f4261856693a711ac2b6859893a311b42cc424186520c9c2b3414780de09040a345c580de090416885c482c305842cc49cf8a4e169a4e6c27b0519272e18e893e939304d40d049c789fe13da185c30b05fd271624a84aa9387146c27a407f874201fa2a3c5470b312706059802d00c926fe24481a6937b14142cc498f8a0e08c20c1c24b0306263a4acc18312b1031606280688227043408980d9051926ee29b89b9893613da4dbc51d015d26d601383588b4b0f9c2d249b387c60d824d8c239096e14f4289495984b225624d7c3e306bd26b624a84f693570c744c8c3e306b116962d28990935304d409349a7863a0d624d2c31d0691268e2b485988b9f04642e985ce9343109408d499184b214da4bdc0f5038a00aa313c62705fd259627b8495094607624a1c46b0b3118ae1f289428c53010c034462784b2169a30fc3d706c117d612c823787ca02ba106c2370bea083230ec4ff0b31186606083af0119185e18e834c876b119c0d3422986460c842b34047808e08a41da808c8557032c1fb42a38546157c15545bb80ae16ea049c05701251856020806883bf01c40ef447387a611ca309c3cb12f51776030899080d701ac2ee438d870a2592032c05300c9076e02b81da810301ac040420d80de08320a4c06d02910d56038838c80b301641aa41e180ae078208dc0550235046602a8118822f015408b438f80e20e3a03fc06b00fd083e037820e872301c41c845c38c4e170a305c61d0c15183e30e86128aa718ac2a945fb8bf61862306c60f0c2d178e30785e28bc31854306400f8c52003a2d7c6290bc1154e30f8552801f16bc00743fd80ee0ff22c7c5690b1d24fe030893e92a3032c4a8439f80f20e7a046c073011912b62b584ac852315bc14842938ade0a4a0f5c05f03d5085603b8214836f01dc0db44178ada105a090c05d024104a602e8128811701cc045408980e60222091c05d024512ae2b584aa896315ac25844af8ad612ba20ec56d083910662b68418882b15b420a441b8ada106a147c56f051d0a562b78294851b15bc146415180ea05420a7c075029d055603a815486bb01841ae435f80c20d7a4adc32512b524de02f8936933f1284015412580ba04924c2c0b71309267627d8550933705d4093c05d024d0c0e01f805b06050d6e00d802706b50d8603083609333140411746098bf6182203ec06b016a087c01b807c932f009c00a834c8b8b171410741dd80ae07724cac2d70e15264e061806980b601a24c8c0cd07ae02ba4c7c0cd131b0f64057498b84ca02ba4bbc06f130d25c615b82a483bf0c6c1c8409383be024a2fec5fd0c0f18a4303460580ee091c05745f9819202ba239c59d08e5175e04985d70231096e02f8249015d06fe0df82db04b5000614c80008bdb0a644c345dd805a02022e6c5cd0125170e2e180928b7725c40ee400180a6000430785ed03b6002c00189768003014c2dd85db0001077e2fc81de8b7f17ec302414785a2024c2ee81468b7316e42df462584960c122c3c5730b0d188e31286228b97172c049498983da0a92310c3ef0a9917c61ed80ae8b8b024c2e285f08bd318842f445b98c4216e24c2c0571309261e02a80930bae046a2fac5f10bea09724c2c02f00c916f631485bc8be717cc12e49758aa625d430849838c5217c22fcc5f90bd125f602b897c930302d410f825c92ff00fc02081628b8f171c04945ff8c4217fa4bec1b303b925ee18d842506a9258e020896280030194000811692f316f42fac6290be9257e03c83d5015d17262e480928baf175c2fcc6210b8d17262e4895f022d16c62d885f88ba7189c2e9496f80ca024c4b785b48bbb17742e2c6290b8917ae187830482a701d40a945d98bb218542f54977822e01942e986270b69174631485d092eb18ac30f49738b6217b24b8c5ed012616c42e545f3812617cc4b7c6270b85186e0bb83068b6716cc30d4303817a01a20abc07502ad0c0618180a9060125b629085a892d715bc13d828e8b1715a42c545898ad216222c6c569059216321fec25104290fd61fa809d07f92536192894c92d325944618371117917962f286270be5259e04e80ab034525961c1836b11810d66030835892c7016c061813900d12586300895f8c2a17624aec0a3014e00aa4adc06107ba0d624acc3e7015d255e23383b88b1f15ec2c741ab812e02940d341a5835602640d249558a1a16622c8c5690b21254e2b485790b19254624483d907f5253e1268536929b01e41ee839e9297122c2cc4949890e16624a3c56f03a212c24a0c079063e25024a2c3d71287018418e835a88fb05e424483d908f925061d283d5073d24fe1eb83588393075c0e4802a927b11bc2cc41b7836e085249dc4670b3124e62038409005524de0db824f03d51f4621a84470fa1) (q (ReplayFast.packedGroup 6 0x1a8201cc641007100ee01a840f003a0044030805b082222dc1a4864108de00e602d8061058900d602d806100ba228c09780e7014a006c0d58035112a00e4453815d02a100e602d806100ba228c09780e7035600d444a881f012e004401c808b011214342cc806100b60ec41d988bd06ee22da01cc05b00c20174451812f01a2059c08c85d50ba200d444a815901e200ec01c88b71152025c023805b00c2207c0b0403580b6018402e88a301a20e3445381670b9e00d21c6c0a50036055a0d5c9f50d1d056e02d806103560e3445e4035806a056c078448388ce26f20d5c1ab00b6018402e88a30912108445f42c5903e16620d5c05b00c201744518421085e10d449086a08103087c040413b852e024a098c0a7012e00740088131027606ac16283ab069211941fb42c580c2016c16288ad06fe2472162c3730c6d06ae098801d002206ac233846908ca0d2400d80110906044408682c50d2e1a3c220869a8907018402d848311360dfc477448386e60d9444c41ab827604c4053809707ee11ac2378a5109060b2c0d5448394a61a5c347413b8262225c44e8483014a025c0af813b0345120e00d801108d2119409d810c8263120c0988687127a018402d847100ba22f445184850842123434c468786e62522098c8c506e62314030805d026219961c488f882632314098848314c21084163c635058e0b0434382db0cc9295e52b8a5c94c3297c462c8c514ae23143488598913f0dc41be88b6913b018444e8373113d2276030805b113a226a52fc0610b3d225e030889706e60e1448f493d86e624f252ec37f071224b252dc3730ccf0dfc43f44838cce0dcc241497d836616ea241c66700c2120c4784487847e25f2241c66707120dfc2418a5b090e018449688890b32295e0538097075a295c1fc4697886a10a434b4a5b80c20e2449a494980c223c2333c667127b018402d8968912f018402d88ad06d622ba333c4830cce029c04b806100b6225c1fc893d06e20df440f8949116d24f649e8691012e029c1fc894994ae252249ec06100b623064608365117523ce2f481dc912f225c462c06100b6231445b837d1181231602d836506e222ea455c371103d225e2418667075a2524348c01d002215b42b5834c8ccf016c03088bf06e22312320c01d00220d3428483488c6f22cc1b388aa8907120c49086a10c6e11043484637890624843508897089a18dc07e81030c820b8c33348f1870a0e24499489f91e20e1c4794897912e016c030889b071223ca44bc373112d22761b5889c912f016c44f805d112e120c1b58423113a122434c44838906296a269c56f1279133e269855b099d167e1c483731245151e2a382088ae715cc2cf4a5b9242111c217869a94b3143404383bc948f06bc5234a57803a00442828503069529362bf8a4c94ab018402d88ad06da22ca15cc2b90af9294e21d84290d312946528843708921a62528c637085e18d2490c921059224840528097059a06a2490c05b14a222c4528806106e62482528c0a7014a162c2bc847e949f07842ec811a8afb15f42c549438a0a250a526c06100be14842694a4b8af20b342c54a4989261342523c2390b7529160d78a43848a0772520c3e506c128fe24d84f8947b14b424d84ca87530ea418f839e947316042d440d582ce035408d41338266048a4fbc23f03c125562b78954938714844dcc57f0b4d2666158896a92db0e5c1dd48f5895a12ac02789f68cf309fc07c82928cab01e403b89b88ca718fc09441d580e601dc28581d5046118fe039807704ce072c11541bb83960a52094c12903761a0c32582e50c7e065c2238678837706ec3284129837604a4328c58b0c9f028c050807900ee156c2bd8579028504a60948a368c9315fc4b6454387d2150a094c2d7025118f627d89c28c63140c2cc445f88de0ee20a1c4f709f213ec29b41298252193c0a1845e88b3117422c4143832e10f432a41298c9206ec0948999147a101432980750c6228e431e814311ea04543284a3980e601d40b18107147128f64cc807300ea0b6431e80fd02c52666236845f85b218f20ddc45f0376266415d8a3985aa191a4ccc26700e601dc4cc4a2f839a08aa0ddc2c9145e28e40dd863e947701cc03b826d045d06ee15d81ba9473065c33c844b058e18ca22fc2d705760b8432f445980f201d423a8458880b01e403a845f080928be5178682946f0b5c32d4a2f857628ba202c40508b508be283822e938701e403b89c2946b072c1184a3387f60ee2518c2d30d1928be16a866e8253007c04f812883770b8c32f41b9837206ec2b345fd87920c6c02c85fd072128b61e6831b097601622e1c0710796170a515c24302e2171a2d0c0ff052915d62ba85a081930324514c177015d289e0648179015d28961f2835e8443091c11081b50429288e3ec82dd0e99288649b8204943f04c44634a1d819602fc46e4a1b8a7e06c250cc04b021d263626381ea80ff193416d8646805b02cc016898d09120fdc0ac807e942f01dc12880ae942b038c0ab45d780aa175a509c04f005527f61ee89fc942305ec12882fe941f1c3416f87a2941b0b242c84a0b81f60a3a504c1cb0519281e08182bd051d281623285989407119420a4a018ac212aa4ffc4fb0b3127f6192836086a3140c2a84347868e00641a849fb87520d424fcc0c10119) (ReplayFast.packedGroup 6 0x25262c184d0927b09c40c9c19311891e5616d87948fb711b435f80fd0e011e860b981568f2f1e843ed41d783ae1e5a450c2d30e411d2e22088a0886710cc3a5451d867a101c20d432b8c6e147419581b5023112be31b84ae924301e4490489d81f606a20a6c14d113924d61238214926305ec0ab4921863e00aa48ec44708821eba257c4af06191fbe17082d50e6512be281849511e2005c01484ae823302b410a40d181a2046228ec4950a0613cc27b851d06570cac1cf47c78552275c15247a18f8e0ba43d04637892a140c18684f7036a23c2200c4010c6e1fba462c551118a152a3cbc1c9117e247206dc0db0f2d247607a828e922f0c7445f46fd888e1bf2182c09b01320c12456c36d070e22b2487c4ad0ac60a32478c4f70a3e0852477c0f5005522fe13e827f00550a0614088be8c33012430c48ed8e9610ec3a148c587b60fda45fc28300551e5e3d482ef0f2d1b7636c86dc8faf11b449c802b01ee105a22fc08708bd1f3607d82948f1f0bac176878e8f2b1c5c3e6843b0fad1c5e22087168daf0ba436b475988761d623c9c7a305de1e5206dc2ed05d61e4a06cc0d901b6159a0c6c09d015606a20c2c18d030922c623789ac84f309e413b879088c306cc230489d881a115a2bac1cd046115ce2ba8572913714043e4c4690b311b7636e87cc8db31b6421586d9088a1b6a36cc7c908721b623eac89d0886226a36ec7d5085a1b72454c4410dc3113437048a7886a113435a410f803e043a451c8a30856111435a48a38e7e10e435948a1886a1f2244ec7eb086e1b9244dc4290dd51d263a18749085a1ae244cc4d709c21e1a44bc31d06b9225610486290405203626c880c90131f64146410f8026043c35f44038eaa06f43c544018802100c3f547fb889a1ada045c49d01151fc615986668fb307140e7802a8f9714844e1854b030615223b1c1cf05251d8605d853f047a17ca11bc061046d0e8e1f483a28ebf15fc2d446e98852110c3744759885e112437047478092058a393c55f0b151c9628184b0817f058c05f808c8c83005c014834883a7074c25846358c6a19043af4717888e1f2a38ac70d0efa10ec3b7470d888e11043b5470b80e601e404a80a314651c1e385843b088e1c1a028c70b0876111c37280510fd51c2e38684410e151c363f384350fe11c2e21487fc8e0f10bc3f5470582460a8a381c72705ba1d82219c6b908661d22380c095013e06a237ec44d086a1ba235fc07500e6058a318c56b0c611a8626884cd0d370f941ac43bd85b61f62042c46b010a0d041de469987060df41b8892a893312640e384ac8657140c195464185ba1c9231bc3ff0ff5188e31182db05c61902316c2e30c59188e31186368d2f0b843a346918aaa155c265468f85ca1c1a343c4b1095a0d0c4f4466784e20c4a332c2731315190617086fa8c6f1bdc16e87008c470b7c311463585b60b8439b462d85c21bf2311c2e50e4512be1a484ae8c2b0b8c38d46138416025c11945cf85aa173a2e2c75b05a61d8a2c3c58705aa17120c2c185015d0cae195831f095515d62ba862c8ba3013c1a645cf85b61ea22e2c2db0f45161e3ac82d30ebd15d631185868a2314442ba449f82e602ba242c49f0909170e2bc85aa8b7b0b5435545b784d208ca2cfc58d05c60b54388458d8eb60b64382457b85aa0b8c38645478e060b643ac449f85b60b8c16a870a890b1214245c2df05a61bfa242c70105b21d5a239c1cf12f5051e0b4814688c305a42e2441180ae28aa207c16f0c250ed60638614810300dc040400f80ae003a1d9c37314b90ec6230896c8193092c06443ab8792077a1c6c17108e505d62378a58826705d4099431184ae2632035c0b300d50c3627e89ea859703ec4cc41b7849e06da163c3e7058b094c05741ab85b60b5433941a78af616320b0c56309a1057624a84fd0959056e2b282a882a306cc4fb413185aa0b4c35f412f941e0b4c16c8714825b0b4c16c8716822f119420b40a789c613742738808814b25a41b988f0812f02f44ec408b893e00aa044c4ff09420e542784051885a10cc21c87f0803b12ec5214011802200741b9805d00b60dc4452404788d6106a01dc5e703b900d627f8956805b13f41a5401d826204bc0088423058e04c400e812f0022017402d83731141007602d8a5f003a2954457401d80b6297c008863700b6297c02f8819014e025c01683ab003a151c1fd401d94be004409880e700ba016c00e402d94be004409880e7014e025c02e805b07ee007624481411162107c31a4011806a01842cf80350262018401d80110712245a008c0890d2204c401a801100c2029c04b804711e2022c4a583f680230544068812d016e039c05380a5012e018402f805111e205740088389121e24c411c89850b6a16dc2e985bd022e24a4186802d02b624d2008c01d00220e944a089f5069105761c488ec82b705bc2e1415180c2017433240f1861a0bfa044c03500c2297201dc08b00760222045c06114ae23c2044c06101ce029c04b801d002202244788a5d07ee0d241a5848b082e15840fc84ac81130c442cc80a5012e11bc1da404791e20ebc52e403b80c21a443334039870221fa01ac06100b604c4456815b0069003e03781b3001d00d602d8061014a025c00e8011006a103c21d8411088222dc1a4803b0072119c0d381a30596))) (q (q (ReplayFast.packedGroup 6 0x4a617584e502510686083822a825304a433481a105b61a220d0c1290cd2057c51d82e10cad04a633d815f02520b5c32b415f82be0682117c1e90411057e0af850b09ae1962115c46d0d7d083607d86be83ab09ac44341a9855e25aa094c07300ee141c51a409f80e601dc51a407f85d6027c03f812902be06a426f86a50926283c1708658835301fc0d0c15f05d61394351415f89ce0baa094c2eb09ce19aa086c10d0c8e0b5c32f410d85aa0b84325407f821a027c094820d02be01fc0398077131d057e00980210c9d04a6106809f00260084094822f03b104a6086809f00e601dc115807f80fe0b8416e8662821b28ec09482710026027c10680211476076404a80690566082a04fc09f012a04340d081a908d21afc08381d502be0c3c16b85890c990756086809f012a06a40d084690d7e041c0af81d505a60bac34484e10d15075604f8095021a06840d484690d7e041c0ea815f11320c3e086809f012a06a40d084690d7e041c169815f85d619dc2228632821b043427d865312da027c04a815f0346041c18782eb0c72138431d869f087e1a52086c65312da04344f646398c721a7421f8692861f2614329415f8ca618fc4b482ad061e26140af430f813e007c18781ed0e09057e0cb8095112a07a40af864305ca195a321c4e505d5135e16b867e82bf0bac32284d70c85043604f8095003e004c0af81a308ca0432338c8a305ba1b62328c55913c9193e13581d885d70bac051802306b115d6280865485d70bac15c864e85d719c42ba80a1013e00840f5865305fe194434186750cfa0b0c4a9868505d6240a328c5750ca60b4c34682c30ca119c62ba864f0b1f0b0c2c7466f80f201dc51f44cb8abe158c265464f8aea1a0c327863f1461193e51b86828aeb15d433782d50d051626135822f80e601dc11742eb85d60bb433845758c9e1622284c5090e15142e285807300ee15d244cc2d70c99221e0398077145d05862af8160908b0b342c84803812a004c034445b88fe117422d41438146028403c807702851fae0f484d10ac60a923c7c57f0936289a343c5090d0d187e4fe861f07711d2e28484aa8e2b072c3e646e18a1627ca106c07700f208322dcc1cb0459136e41284db111901ae2dc806a8ba7030c31440d186de0dec06845b5947604a2068c0d11111136e1b78888865f22643c084db0f05039e05c80b710e100be073802f065e03b422085690dd50cbe2208a4281cf00bc2b4856d0dc21faa068c883009e2942017c02f027e2952017c74b14aa00bc51980b386fe220a032c23903b900be073802f02560cbc059813512a2272c03285b506e6174c42280d1110d02ce1c28a33111901962b5856d00ca0e141b980b3110a21fc38a88348e9728cc4124715875e0d1a017ca33005e2092231c3af137d039e3ca819d0f2a15a42b780e70eea064452940e791ea1e5438a80e70b2a15542b6856f0e9600443c788030b5616a423c85270d7e118a3c7c8f50f1e0adc52aca3310f51e3e2b6874b14661e3c43e454b8b26152a401c5690ada200c22087ec91eb28cc47a82b710f523d63ca818b14aa004447a4a5581420bfa47ac7150b2629544ac85490b2623d252ac7950e2a16542aa848d07da02bc12c85a70601294e2b4856d0fd603bc38e47958ad215b43834715833615bc2b4856d0e2a06643ca4a518ad615b430b47f98ad615a42b687f709c61fe2521c5690ade110c360471b8e3603b43844a338ad215b42b78a330eea1fac07680ef0dd61c742b4856d03221c1a519c4410ad615b427287e89457140424d84f28c070b2430149d18ada274206cc0d90055289e29584ca941f073428584ac93ef11ac19f841493d70f9c1ef89da927315fc29584cc8b5f11b449c40bd807e02f20dfc5e70bd216bc2fb81be93d3142425849cd88da106a48cc2af1399146628c89da9207246425c890293b30f5c1af45e3856607a410145c18bc617024ebc56d140926f6011834a837306e410a49ad819a0fe211fc09901560fe2016c027002a13fc01641818302049a007c23f001d0026004800d0b75268e28189ee80770f4c28b400f801e00ea100c3030401115e22e847508ad268608182948a47148c26647278e4e0a324ccc2c1133103ce45f802b01e60a3a4ccc50303a212644a384ad05220c8c02680f300551ade083896a8d67266435b843d0d65266622584450e811d264518748931b13fc4d1498b866612a2257c4ab11e20e942574939927210524c2c1d112d125ee1ce845492db0ab44b54969855a27322f5c04f124110860bb85ea81a305bc21080d092af05bc4d0438b871613c2458c50704da152a245c0871161074e28181d288c70b6c2454081816a02021d8c4ff07610536231814c8267035c09945c980aa172247ac1830a951f6e02683488a53032c2f842f7833e0bda293c5270a511f5e17b85a90b560c4c1268a2685ef0be417b80ae8c6f0044015434580e601e41dd4193868a064a202c11d05510d1623786308327140c0c981cd04cb125425641c78b0607a435040bd817a02320c9c1930a0615ac3e441938a0612bc13281930fb6140c24a84ab095a0cf41a281c7065700443eb4193832e064a132c26504e612bc2818495095612b41a281c7065618dc1cd8011080a11b449080af02f20532262c4c50acd1b0e17586c2895f140c24a88f5095d) (ReplayFast.packedGroup 6 0x233c46680e10bce051c2598486828f03842f3803b0016234412488cd048e233c0d98639007602b41ad40e181ba232401d800b11a2092c46a8247119e0b4412488cd036603241ef400b8016236407088cd007602b401381e706c1002e07088cd0b8e224c02980dd119200ec12a88d5049e233c05b800b013601b406480cf01560f442e581470b6205640b283091392234a0b2c0b70cd2238209bc0b70976291c32740e1804e131405b800b01ba232403680c9007602b401380ab06b2236425d8093052e18fa005c03b015a026c06e88c90036007c048816b02d2237c46a89590b8e238c449800b06e62362005c0ab0016238201dc027007603841ac88d881c3007c00d80ab048a00ee01d80b911ba0f5c06fc8d900af171c31d403b8076235402b88d3053a059202bc05707ba0f5433e88d880af0374464806d01920efc21088cd00ae173430480df11b6238c1df806d0192015c2e686090b96183418680e108a2237c1f183d911b2237425d831b0a260fa41aa40e1877e009c00a8391071e0c641d0834b11ad037e1df83e507ce0f8446c88df01c2236a01dc421119a015c06e88c900da03240b4803b024e037c1df83e507ce0f842e688d911be236c30480e188a2077a06fc03b024e037446481690842233403680e101be03240558829026e12cc25e88d9083e233c1c684ef11be236c1e784510cc5107e06481b305a2121c1f9c5e707bf260c107438d89da13bc295856708b6107a09bc01f003602ac057803b024e03744648421119a038406f8027026e0e341ef88da871b009c01d83f31482236409380dd119201b406481690842233402b80df01c2007c00d80ab015e04dc2e686090636015c05588290722113c20f856709da0e3220fc5a309010fce01d812701ba232403680c902d210844668057004e037c070801f003602ac05781370b9a182446f83f311b611441c8831b03010fce46483df80ae13bc1c6c461119d04de09b88df079e060652088d8826f02ac4148a4111b20f0c46e81370792236a09bc13707e6146c23f413b943a02ba09bc53709d6168c2b341278036007c05580b1017202bc1ed88dc807703744648421119a006c00f80ab11c600ec05880b9015e23741eb83d907aa236446f88db08a2107c51685e1071900ee471812701ba232403680c902d21084466805707be172c3068027026e237c01d84bb06ba236201dc59d019200ea09bc3df004e26cc46c88d3027604dc0c0413b8842233425d80dd119201b4064816902750f7e1e883cd0d09049e4718421119a015c06e8027015617942ad857f0b06049c26284b311c623240b4806d019200942e5860d0a2e167446f85f507be27ac27c8501042917d600d801f015602bc0cd847e8bcb038406f88290936159a262c3c707a2237449f88d8884319ac07080df004a20a40f5842111b2130626084c90acd12fe1b788dc8843179431d42458cee02ba11ac3751125032600f8235003602ac12288e3004a032425f81eb0a5a02bc470842111b20db450e44bf81921a34468823b0c0110860648421048a238a210c0270be90916064823d0d25090e25f84c48193233411c88d1003e091412188d500360322122c8cd0472234412188d5046a1084122853111c51a7e0b88165053a23522f8c24d0be11a764b981508d130dec344468b803201a205cc0b90d1502ae055868a8d2b0dd446c40b7816e1a2e2e388928cd308f434540ab91c202ac1c088d706ea269c46c46018cd223522f0c5e10c0119fe1e883cd0cfd1a4e468868d83e6234a345c53d04bd1a264d388d68017018403f80af142e08d412a824b119e233446881b3001607742f785fb136119d61eb8657870e23722fac4c7148117960fb88d28b8f171c33a80451325171e470837d11ad07861c08361063a235a005c07f097212dc46c85f511c500160b68055053200142e389870bd2002c0f04005800a001c527425d8a7e02ec11a825504a2233446786571196121c2f2825c81ab08d4124824b119a23540d9829903c2176406a468591b627f446c46838616234a327c64f119504d609a88d28cff191c46c42298452284a33ec64511b919ee25c88e08cef191450e4675827e234a12ec21904b919ae14f88d28cd30a6c469466380ae17342dd8609001a0e4232fc06f12f9196650888c88caf0dbc32b43fd80fe23820d6c23900ae16ec2f981ad0366085c1fe88ce8caf224c327c1fd11a519364ad88d88c9705e41f1806111c201fc3258961015e237406183871125192e26388cd047212cc1298525119e01bc0d985bb12a223741e0864792b6236a000c8c7143e0002322c36d11c1190e0f788d28c7f049c4698137826e18ee1b9889282cb05944d44639803a236229dc07f0a7614f446e88d10496177218bc4bb062e0f4402c46338882113422386e28b6b1cec16987348b13141c13585b88a17124c16b82dd0ead13860af86d70dbd057e0af86cc81b7036c3cb44d785a61cc225ac4c71449124e16d82e105aa1cba098c1310d9e0b6c35e443f88ee273a187c891111212ec43042eb809215ac2b689fa85d30ba425b84b911150ba643184b510b908ae0248a5083ab136c1b68387103d057e36186c482531e743d982e90f9d01fe094815f0a0601fc0ea81d10582243a0eac12902be064c11581d50c4508ae0af85b50252057c51d89850219)) (q (ReplayFast.packedGroup 6 0x5a2036c05711b2017e25989d8800700040038055119a08e42e38893016e014c00280ab0b76024c0018297053225bc04788c680b323541eb80ab02e2237c4d789510912192423f401580ae1932000c05711b2000447183cd0c8d0006000805911bd00060038055119a08e405b85c71126005400088d500ae236403080ab078a0f4c1e588dd11c6236c12c895e80b3024402b88d9000e02dc3258a2480ab015412788cf04ae238c00380b711c214f432181b11195015606f805511ba017c05583d707fa02ba006c00d11a501562e38146801b1a7c0b788c6800f234447080dd000e01fc05584b70972238c46c824d046d001e2e38893000e018434a4007800e238c03f85c70156016403688cd099e015430280af119e0034125806f090e23542f485c711260e0446b89ab0cfe104446f406d8b8e224c0368694811f04ac090406d8b8e224c124807f0156177432b40598b8e224c02a86950b8e078444940558b8e224c1ba867511b1001e03f85c7112602ac003824d11ba02bc1f2801c8003231c0b680008077251446b400d91261a540068892802b04d400280ab0245003605c88dd0702272c46b400b8a0208ca004c1571191001e06685f0800b20a400388d9001a232407180e5000a0f441e783c90786238c46f88db11ba114c27585670b4611f2002c00711b2002446f80050036007c2e38961097e224a002c055002a233400388d90016231c064803b00da016447184bb000a2354125825111a2233c12e848711ba17bc2df8a2d062e236c4a088d680db02b402a8015119a002446f800711b2002c46380cf011e02e405b88dd11a2059412682470236238c46785db09761a7202cc055002a233400588c70192033c12c825311aa233c0b6829912ed00ee02a8015119a002446f800d1192002c46380c9019e114c46d807100760164471825911aa05b42f64059801a232400488df08a6236c2278055002a233400388d9097617f201dc0ad00aa002446f800b118e033c04780b9016e2374468816502361754303803a80ab001c46c800b0846231a01dc00d1192001c46c844f08a60eac46d40158016231c00388d90846171c44980150492234405b800b118e095446a816d049e233c03780c9019e287c2eb4015800e23643228014803b0dbc46c40158012237c00d801f12c22372004c009002a2332004c03b11a2001c46c805511c612ec02c800b118e02ac004801d0161016600388d90016231c06782470496233c46a829901c2255a02ac03b11a2002c463816f000e236421280c9019e02ac126812700aa261c00ec297003901560378071119e13bc46d403b816e002600588c702de001c46c8425019219ec2ff800900b1003601d800d11c6006c00f80ab049a17e400688e3000e23641ed867c8077234400588c7002a233402a88d30532235414b803b015603c202ac8d10076001c46c801b003e02ac09d88d1016e054201dc0b7001a238c00a88cd0016231c0b3800711b2032406780ab015a096412988d5119e0a64168803b02a205241e7844f11be14cc240400d802a233400588c702ce001c46c80c909760f44006805511a202dc0c182990302235202ac00d000e236400a88cd0976002c4638247119e108c06a400d800e236400a88cd0976002c46380ab02d6003405b80b111a2007614c868311a9003600388d907a2005446684bb0016231c0b3806d00aa03242e585cd12e616fc0c181db11a204dc00e8893001a000c02c811512dd076e00588c7002a2334469800711b20f440b380c900da01542e58973097607e452288ca8307001c46c83d10016231c0b380c900da005446684bb012505ae00388d907a2005446684bb0016231c0b3806d01920a5c04980b1800e236400588c7019e006c00f80ab016202e405788dd07b20f5446f840f11b5005600a88e082a3001c46c800b118e01b40b380cf0192108c4c3413b877e0f0c09d4015800e236446981f70469001e00588c700aa0324414801502a212cc0b58007119a131c47188e103062324036816703ba172c2d8860d03b6235434688d10a7a19a4176851483b7002c463805502d620a40a88007119a060c4648167019201b447084c711c6079c26484b3002a0a5c00d801f015614ec0ed41dd82a2001c46681e70036007c05580b1017202bc1eb88dc83b70c1c2cd85a70a2a0f8c2fd80af016217320c1c0e301ca1302003c00b118e009c003816f1322237a003c00b118e005414c88d501920544259816b03020a5c05588d3000e0c2c4684007800e0f944da4007819202dc0b581510966197c467800b118e005414c88d5052e060c0d6800700da0c2432c418391c6009c29f893f11b9001e05b81ad04be001c47985f68303092c12888d1119e02dc32f416b804e0efc1ac416991aa285c46741658016231c00d801f0156060c06688d504b60a644664151804e0d7200ac9b507c6237c00588c7077e05bc1eb88dd0172033c06483dd11b601c42e4812b013a0054034814791260e1c47040e18bb2054206ec68d119900ee2ef85e903660a640ed400b804e002c47180e1030200ec00588e304ae233412988cf0366032406e867b03b9037601d800b11c6095c46680dd1192096446a8253119e0b440d980c907e5038601d800b11c6095c4668253119e096446a80dd119212cc20f400b8076002c46882470492) (ReplayFast.packedGroup 6 0x10c16d843502fd022e15b81e90b060a0c03f808e80cf049c21584390dcd010e15982710bc608bc2e982b304e208bc2f1804303d2160c03f828302020624033808b05e2148c057430583d2160c29089c3099a133c24e8990823f047c37e411784f60abc08b411f823e017c151843109ca1dda151c4e50ee50906272876c82ff13943e9411f85b61f4208bc2a505520c140bf86251129040615b81e90b0601fc4b887eb054606b41f2811f0a4a02bc19e8067045d017e15b81e90b060a0c03f856f04f6017c0458240811f023c08b8a030202022c0e3831d1291006e272801a878f161404943c581f218da00dc4e70f86006c1e2423588ba08d2141c2830809006e2c2809309ce0f1c2c182cb04f601fc00d82af03d21f1a1e3c3c70f0509064a48241038d017e0e7805e878f0b543e143c585b21c7a0d8c1b1082d0e3e0a08087071d0f0e2338954877f065c38343ab8a5a14bc0574035868e0d3418f8034875314b451e83dd13b50e461308269015d0e3e23689f5082e10241a0438d858a13e21adc93102ae0d5623c85aa86831e840b1414188da27d420b841d0812101c3d081410695089e0bb85aa818b081c0628202811f158404741df8606089c10240118022077a03ac01100e906c600881b0827b004409e400d80220032038c01100e1012e008804a867b004433240b7802202da045c011011501be008806e866f00444af4229802208a218dc01113c50bde00882f686330044294431780222662079c01101e50c360088526830b00440c2430b802224820ebc01103ad0c2600888be85030044140430780221a1a17ac011142d0bbe00889e085a300444b041c980220722057c011015d0b1e237898c80ab160402a42458a1a021c11841378f1e059c4a68136836700443eb826f036500ae008824512f600aa162c011133d08d6008847508b208d4158c4750b4d0ab60088808853314ac4dc40e58672039214bc011020a23ba136c4ff08ce27b2132c10713be159420b425f8a0213ca12ec50513d906a608381a880af021c02b4251820e27342b2828e828301343a3405d8c5a1a3c395405b82060af4128805b00ba0502128c103140e159420c841704a215b415e89f10aca157c13f85970bd6158c0dd81b989e213dc12981b884ab09c40cc88c484a309f450341a988da107200dc027003606a4239891880eb01d424f424f8b2a1232122c40d081600aa11bc5a9090108d62d5800d0919083e16c82d50e1107e628084a3042613ca0f0c93709e5077e03b82c681bf23b422080de81b3016c02080d883bb0fdc2a641db83b60774365842b0d91077621684450f3d076e363879908721e6a0dfc7530eaa13543a740df81be1d020d9c2f7062506c62b2840708121f644ef41ad8abe158c2664183830612444ba418389b212444c54081810225e44c040ef8a56276a075c013137903060e6826b0e4a0d44060823281d303bc38d80eb01d21dba077c6e50d5e03bc3604181892a283a0b8c56d128505be0dc84f8826f126c09b400d819600320a8c50304c904ee0a88648819b033409d416b842e142a002c0cd000905a6160871482cf126c49c416589fa27120afc4fb0a310306060846282b713ec4784155878e1d820a8ca4d0f95046e08d87d482930c74193841a828f256c4e583b8827b13c427b83e50589042e09e83b48097012c015810b1432076419e85ae828b15740ad4135826a0dcc1b58365117104d609a837f06ee22f209ac92b070a22da038c8b1026a01c2006c3db001904ee1ed89d4816b06bc10f80b5006e06fa09bc52b13b613e428081b6826b0f6c33380cb0019049e3f684450dd9048627b84f104a614da08dc435115103c63ac86e90dc610dc3f340e588d61052071c25503d5003e0d9800e80ab0bd402a40e189fa12c206fc43b085e1cfa06ec33506661f7206ac9ff0b49033e2bf84770a6a169a064c0c90df60b4c37c40c985ba2652030c061122d02e60a7815502fa115205bc02500521904343834c8163189c2d540ab89ee08c41f083a8814f13ec28082748127029c04984e509be201a049c0a710161294053880c812300a410a82530111023e20381c680e3141c136855080df147c4db406d866e12a2023c341008d017e13d82b101fe0a4202cc1cb1231015e286823280ab09ec4b482ad13120c4a003c00711d2239410c88e6807715542cc401d85ae1d6a00ac50d08bd003612c8a288013057c27082ed05de1b3a003c0071222087447f4007843e086c47e4005849a151413a40038a6e0f8427b4001800202742e38893143a0dec46b89a70039000602b88d90002000c1f1800d11bd000e00288dd00ae23642e386891125000600288dd0b8e224c000837b11ad000602b88d9063a015c46c8359000a2374000805711b2001c02a88cd016e0f941ee88e311b614fc038835d0966000c0d688d4800b000402b88d900c2001c02a88cd0472171c44980b701560f5c00288e100fe02bc12988cf0012197c259838100750026002805711b201841eb80ab11c201fc057825900b1001602b88d900be005446d88e300ae23641eb80ab00c201b402c8a17119e015446681b30002001c11c8005090e179c2f789830c0e17ec10785130a720fe41d0838f089e0514004406d802a236c038805711b20f5c0008061000e01544668239016e02ac036865f0006)))) (q (q (ReplayFast.packedGroup 6 0x64c045825d068d022e02a82bb031e0a04128811a80c30154234846f0b2e24f202ac2bb00a9017e203804f02e20d2a02dc8fb06f623da02ac28300b60154061829a80ab0a0c02d805509f605c413889d712ce0aac2a84055850603cc08481b300aa19e44b4828d0416194c13e8061061224d4131826f0672022c052405582120a0c0e881c500aa194c075896d04da13fc02f4055850604240e280f900aa08240d9805b05220c7409982a3023a1e3c30d83128267009c2b7827b033e08a207cc1b300f20c7c148405585060424131826f00aa194c0e281b305220c7419c802704420504045c23f0595015613181ed038a074408481b30506016c4b68055011603e444b8221056e13fc07582c509f214dc1ed80a4821303cc141813312d20a3414a820b040e194c2b2827d0212098c137829103d605bc4ad82a882670a0c2b781cf038a04cc1048135054625b413d814501f201e40c64145841208bc0118073012a028c1ae82f3028908be4b680f904f615bc0c6c18d058a159c0cfc2a1062504d60998209038a073c079828300b608bc08e8653031a0a440b7895b07320e540cf813482df126c2b7832d099212d40b74133838a073c141826f026601e44ad829105530e641ca814587f204d2099c1ed038a073c07982830266194c0c68291094205142cb8414828b24d427b413380b625b402a808b044204cc13d82a9028a156c0a182bf065a0a42179c4ff05c903ce0e580f2857f256c15f42f18dea138c379429186120a4202fc41306721c2c02f40b58dfa02d2172c46b0775067e1fa819f07f10a0e141828102350b461a3830b138d0a0e141819d0e0d0b2e1fc83db066e028c1c642bf944a13e2001c00309e50af61298214856f0ad44a780030942257215ac4f309ea01e416242b392c60a52156c04d069901c651d8070854f0d241fa82a5863a0292045c27b0b060a94179827b0b06022a151c20901c60c4a14ec3b311810a6e314806902120a520a0c1410535011e19c8046816b02d4224842f0dd502d637784370ff901960d780b500c90a6e459892506de248a148c05f051d0a0e15e859085030afc2c842358b0208d2118c2570b51071e03b8073046105fe0bf843d01af071c16980d6849311041244267888e10d43b84265886a1eb212ac0d3001d092621a876881fb03f41c741c7838e1ce2023c047051d08e623681b0840305d4185801483cb09ac28381a283af09240f541a3845a08cc49b8200808f159402340178042005a05bc0b7060d052e0d0814a818311b413240b7892e030205ac239016902ae05584f2802f005c05b40d1870e0342096c1d70345045e096811703c905fe0bf82dd09ad07a60f482df05a61aaa120c107071d07a635682d90d9d079609687a4839311340e441e38dba0b4c0f1842b088a1b4a0f1c6d108721eb20e9c50713ad020e28680830b6d072621a86da825304a43c982ed05a61e320d9c1cf009a0a520d8c1a10361011e13e805f008e0c22012c2c1061200920c6c2bb0aca102420382ac81e7099c105402581e60094156407582c6063403a40cf8afe033c0d94097812e28820d8c1070361071e16b87a68333068c0e781c50331068e1468295020a0c220ccc29706120a3a0c4c49302d62284391417f8e6e0b5c3d141658a0e16240e5826b126e08cc102820305820c0a0a8c2bb0191052e23681070a3a099420b84090391050645688af06ea247a058c35b029611d40584127824e0b5c16c82d50ded049e093872105c61be2093c2e505c21bfa091c43508821fa208fc3310fc5047604d81e7112903de16885aa81830cec3a5405d84160a6c102401b89ce006c0ae81d100ba047407b80c0823b139c00d8495141e017407b82e109be1d4207bc01b02ca12542c181e914920c740e340c189be1e1a02ec01b0326140c060801b0a0601740c9811d01ee188c03f827113461fc40068350823b15ac24140f7893201fc157827b03a2251c2568291092e017c3ed405d8036064c07b805d034a140c13889a30aa20f6c15540f78036017407b8193023a0604311411d80fe09ec18b40f78a06095202ec01b0326140c02e80f7034a140c24c807f056609c44d1807106a2125425740f7867e28044fb405d8036047c0e6811d06860cec03f819305020c5c311850304e2268c2a880f700b9047e0a8801a823b006c281807f13d212ac2b1855b03a60adc18d8283023a07940f682a702ee15441f883eb015d03562c082fd06a9012e02c80c880870b2c064401b89be1394021801b077a1e0402c8a228037006c021807f0096047c17882f304e2067c05783ed011e15442a7859701aa1232025c01b00fe012c08f8271001a267207bc2f1031201fc1ed8199015d017613882b50625012e00d8585023e0bcc138854f0196012c4b6805d0346041c1df405d8096161402d87068097006c159811f05e609c42a7807f13de032c28288b10086017444a81a303c6048c0a0896301ee012c105412389ca137c3ff8805084e1fca02ec01b1162063c02e411f8566199c00d408b81160aa202ec4e500b9045e16f870e82030bec05740c981920b7c17282d90e5d035e16e8732811f164c2a8408b84f60a7409180d7051d017e08483c48087006c1828043011e017c04584350545022e0f48583022d017e047801b0086047c02f82a30856022c120408f8036) (q (ReplayFast.packedGroup 6 0xb4c16c8718806b1c4c16f87a880170b4c16f8712801301cc050846902b2001c161809101260b040238285015a0c0c0ff81fd03ee002c01a81630526061c0ca8301142a01a402281a9076200244808927122a2434475821f035e02dc01b4035860604140858069013a0414083803506be06c2056c0070586024402382c1015a0c04004889702b502fe28085b8814f13fc4e940a587ae26b2048c073000e02440fe81f7014a11a44b182930d7e061c0ca83ab035902960238007058202440ff81fd0606002c064409181220284039846913cd02460508239015a0d1c0528073014211a424d8091017e1d8c1a640a5800e0284083856f020a0a1c14580ad055a0c8430b8347008e02240528243014d02fe13f827d0ac61afc0d98397009102b605081a90159028603980ad008e11942b780a0815b001c054c2c30582046a053c205000a133a04cc4670c3901ce0398239013101260338049068102862cc8501019102660238007011b0b040d24073800e0b0c160805080c3029c2da401f944a27642a44007803e0514234856f13fe16440a28007051e041c505811a800f007c0a28191028a001c2b181430332007c2348019011a01cc1ce81cb025a074413e811900c2076a046c145000e158c0a181990032015613e805480e70a240e5806784fe0d0409680bf011a02640ab40558382031409980ea800f011c2c781450602001c5048a0b051e041c02a819900ee01cc04a80a100fe09d403380db031a196a033c07f0602019c48d40a785ae0b743d44055893a0514003828d141615bc053832700aa052a053c49d028a001c147810701ea282414689dd1416073c0e280a703e2133c297821505a20ed40d840a7893a0514003828f020e03d414681cf038a27745048047014e06dc168807c814f08240eb822105a206c2003c01f028a064413e801f0b1e05142348047015206640d086bf0512001c05080950cde15d418882750405001e03f80a30142025403c807300ee132c4dd8575014e001c3a440a9803e163c0a28469015a02a40a4811a815b0064011801f028a0a240548357018a079c17740a982c2051400f84cb04ae008c29682ee81170374060401f828a011c054819900ee004c00f808b01be165c15a40a98152022c27d84a1015a13c4504820702c902b600c80270052022427d8193056a0e6410a893501360772054c08b011202a40568329028a098c014808b01c102a60568329028a098c045804706ae02a2070c4f10a020462054c019004e008c01484f101e6165c2808215013602a407c40ad8032009c01180290116051402384a101c213c407985970a02085404d80a9015a03e6046825d08fe00aa070c31f07ea06c2045c047028a04d4131808b08de037c0cc831d01f1022e0a2813504c6011c045819901be01dc05083e50b2e26ec0af836081bf0834380408b828a04d413180290652022c0af811f039605a40f2408b826a022c1f2858f06bd022e09a831d01160744070408b828a022c00c81690ade04d41318329064e011c1808a0b0abe06e4274831d04a20f940c28093045e253c04680df025206320c2c02307ca14bc0c2408b828a04d418e825100520c4400c83e500aa022a131c079064a0662100c029004e0c8c0d981cb0402033402b40f989fe11bc1a2848b03321284048c09101f104d60a2813508de15bc30e425d913a0d02117c09b013a14da0edc5650ac6097209ac1db028a04d450581690ac609f408f822e84bb0cb40a18198826b051409a822e8327128408f41358472064c1a3807d026a06c2117c14504720fd40d88347045307440ae41a38a02068a0edc14500f2066418f83e103620fdc063807c83af133c00282088117022c4d6820883631a640d8892f06d624b20d8c37706ca24ca0a2c11d1412157c2c5811d03b60f0c0a2811d039606ec0ed8a0904fa075c280809f004a06c409cc139038106c628086130a0206c44ed8207864a132a0d8c26903160eaa0cfc19f03621fda0edc145023a072c4d087068253036c220812883af073c2d041c18416075c10341b389fe271c15e84f083630cc419a87e4833f0ccc19a87de82e305c43a140678dba076c1768066831b244c48a821b11d505be0b782f0828b051408e81cb0e4e046a004c009089a036a0b8c2d70f6105be27384e50de1051608e814508ca279a0adc093116a0dcc494414b8ace0c9426184c109f208841044145808e069209ac0c701d504ce04d81ea825b0c240488108823f13ec0ad84f0823b011c064411986be046415f41098ac60c2407cc395138d03ce25084f881d718a4034804105290296052805e8183047c3fa40b786660cd439e40a5854a0d32045c0a5134a017e02f838906fa0e0c45c407d8766227c14e405b80b6229202fc05f06fe0ddc461405f91760e1449740558ba60aca023c05f0576011c02a8295031e174a02fc963008f0a0402f8055011601f423782bb032e011c19d85090259011e04580b7009e015403e82bb01d606840838046816f015403e846f00be0aec0cb829501ea030428480b68183022c15d81b300aa030403e80eb869a0c7405283ad09a501f6045805500c2052c02f82bb032e06cc153406180c206c41a34037806e087c03e85c10381022e02a81a9077d0186236846f068d017e045805500c2064c07581070182017c20b40eb80aa) (ReplayFast.packedGroup 6 0x14603385c5003a014431782c90c060b9c28889530efd014602880678b8a002c3be405180a20b1c2c64051803a01440c0877680a31d9c00e850100ce16cc305860f13160ccc247805080cf129429c85c50142069c3bc405b80b6001c3ad815d039a1fba02dc05b01821ee202dc0070eb61ee43d580790f7e02c43e080b70f2215dc05f8279034e1eec02d818300ce0ffc3da40b780f20ae43df40b180f21efc15c80790f7e292c36a80b700b602c203cc0070189016e42286d500f2031c02d4079819201e43dc87bb09b2016e3da87bb0f220d4c02d40c9908a1b52063c7bb09ba1ef2062c75b001602fa060c0c1141a1e9c00382db0eb5030600a87be817f0b6c3d340b7800e1d6c16d81a70f4d01e6003875b05c61c442368630801311d414c8008809b209444483691105002611a8008804b1ae439680ed0e85002622c8475009a16ac2d6855d08ae05cc012804d08ea16ac2ae845d08aa27f42e180070012066c06580c3059e0502026c1770012013412c82fe809b0024158855d0ab6115c508825f0096002600481970099002623a845d00f2065c00484550736117423a845913ca155417b85aa8013157420680090b5501e622e865108ad01de01082e10d61008601086c1141a04c2010c00b0261004e0108077002601e40ec850109ed02d6014801903b10186197806080cf001c033876a816304ac07840ad815a24141be890a815b02c405689068163272c4848383121502b61b8890a8157210c2cc40a985ea004411b40a78f8a0b540038788812319541d5400384ae24dc001405b822a04ac0538091112e0d744ec8027024a016a053c12b133623e2050c77b09aa1dda030c0610f09027e2c2801b00160b3a038c2c900e1025e4ad89d9112e0eda048c35f06ba0274345408d935e28942d3406b80d6173c3ae408787b60482042c30b077101ae16982d50ec901863c584d50f110156107875d05c61c4a01bc95b028e0eea01ac013006d005603084ff009200d400a800704920b5402a4035814e002c00384410c6900562b6806b129605d400a808500f20e5c19581c3094600d2041c1d9036a2592030c00700c2002c226813080c30124252808301fa0182041c267086a111c34b400b800e002c02480830092063c0cb86328017021c02481970b0a0b840c7800a810f01240cb8266810714044e840618e1a0b5448e4049800e0124242405981aa160401285a7147211dc080405780c20162024c0070092013402b819d000e020c2bd844500c1020e02c84450a8d01d606383f8803b1fbc00e406b880e0392033c2d50f5d018617185bc80af15b402b40598d520b6435e40578a02281202ac44104c901462a183a30a1e0e2a026c007024d012e0038188803b00743944049888e167a023c06b1381010e0038484806b084c055400b801610ca012c5330a6202ba005c7fb089610c435a400985f2053a003c0070b1e00240128047006a05a4030400980160024028400b847200d2004c00b008e001c0048043005714ac51582990ebe084402b400b80b2010a003c00b004a011c003800b0056012c4a987068057002c01280470056001e00380590afa0182015c04908d215bc025800b00561f24280804d01f6254c08d404d851e0a540e7804c809708e4024c00b008e012402580068093002c4a980348017012400581070151012616182c1016a002c02481cb052609fc13e855f055e002416080470ade11a43e4805500ce077c1a0405588ea05342b2855f00a9002e0a882c105860094023856f016a1404502800b0db9019e0f580e30461015e23c82fe806b0094023803480ab02c422b404d8d7e019a021c0470085012602382c300870094030404189e613d4250839e805b054c0bd817d0b5500962b7802d00b2072c0048501013e0094295857f093603bc09d81f900860a340dd8041010624ec04483930612036402683fb00bd010601681cb008601642808009004a03bc2bf852b013e059c3c783a9026e098c309826904b611ec4dc4025805a01640e58049051a06ec13e8139005a072c024828d04fa158c2af81bb004a0164280809f0ade015402b81c1008203640848113072a0ce411182e480af00b40e5804900b2068a024c0250582012402ac56f005a011c280893b0396020c04f808700ae0914130821300aa041414b8089072a0804245405588de01d2024c0470ade00b4280802512760232012c02d00b200940e58043051a06ec08287cd00a900960168047008606ec012804902061c5c039c2d31239012601680590396010c0248269051a09f407581c0804b00b402481cb00860a342b181bb00b2140404f800900e603fc012809103160e42039c56f005a011c2808a050b0a078a021c585005a15bc28080730f920b04021805081230e6429884f0808700b4021824080e7011c16081e90872045a024c02d00b214040e58233012e02fa021c02d0396057201bc023069a0d12016c02d00e600dc02180470ce1010e0168047008500de35b811c805b002401b804700e615bc08e84690b3206440158671020e06a40d0828f005a0122015c46908ea11640a6819900520064015407380e608e408e4073808e0b043384009801201cc0238007058202840e98091025e110c0f440a1808e0024064809188d215bc4ff4037823a011c11c817e801308a40044035806a))) (q (q (ReplayFast.packedGroup 6 0x2072007c005016e20bc415821910590036004882510b20214002856b0ad215b42c9837f06e621fc4378347075e0e841198835043e011c0958748801315ac2ab85550ad2164c2b78009002e013c528800f03de134400c80a7003e0f6c009808309ee048410880f70012005c0f785550aae013c52884d1003215a4053801f0ade15ac009800c803f0ba418740198012005c0f785550aae013c52884d1001e15b400a85570b26021c2784017802e00cc412401786fa00cc40e400f8ad615b418f83a5069d0026004881910ea013c43d8a5100e1002640c838110f5001600780050062005c00f83e5134e0df440e4005803e005c34d83150032009c1f289a7144a12cc4ad8023049a16542aa856d0b2615bc0fd81ff006a00142a280cd00ea122c01b8111044626ec004802d10ea02b443388511092015c01e8254806b07fc43c801f002e07fc1f289a700da00c200bc0230062007c007856b0aae15542b484d1012609ac2a28035103e22140fd8067002d00d600f856b0ad200c40498545001e0db402f88228047003c0114031801e01fa00fc00f003e008e0fa81f31031007e018856b0ad2164c01a81ff0046007c049887a804700c4011856b0ad200e404982e904d6029c272874c807301e401ac00f0aae164c2788825001e256c40f856b0ada0db401f8059104500c601c86908057256c278400f86fe00ac2c9895b0b2a00d401b822b076e24fc0138559009a122c11180b9044a00c42b680190ade044418a8097096600ec43488411096131c069800f10b50136015859312b6165401a803704560edc03d8094807700ac01cc59312b6155c27840358ad615b41a3802b00c600e40528035070e026444040398056256c2c9815f003d00d601d888c80570e241b98888804715ac2ab85550ada15bc10b8023016a07ec2e881ed0d420d7401c4023842e00ac01a8023009a272c04a809b903a0df44124095809a02164e58033871202ca018c0330062214a026c0230052186401cc04d007e00e440f403f86ce0dd440e4029907220d41ba880e804707d40ff8005004620c401f80c4804715542ab84d10ad615a42c9887b01261514278400583fe07d401185570aaa164c49f895b07ae276401484cd049a151400280cd019e24d44dd4035810a00d402fc1ff10f100d6042802b006a017c411808d910a0dd44464085805600d410b806703aa017e115805e80cf16542c980bd00ce256c11583b680cf07fc43b81ff06da21ea01ac5950ad615b42c98837006a20cc1a38037077220d418f836f069a0114407403586f220e2015c03500f6085c2ca856b0ada164c042808d00ce005c01b8347012a0264015881c81330e041bc8822812b15ac2b685950b2601ec10b8035010a02340338017006e0d1c0ff837d10e9005e2ca856b0ada164c4428379070e21fc00b881e80cf0254033837d10fd0236042807b011a222404ac247004616542c9803712b617744ec815f047d0236042807b0b2a15ac2b68593111a222401b834706ee220a042c08506ea0da40338882810b0dc403fc82500f307fc43d40778b2a15ac2b68593111a20941b18883002f0d1c4cb8017008a0212033c56d002e24d201ac07b0b2a15ac2ab856d0b2600d41a3803700ee01e41ba801700fe0114033407f902a08744094035806a155c2c9836500ee256c27b407990b20874436407790aa08744354023804615bc086403590a6087443440238146008c1ac856d0ad6164c2ca803500fe025413581c707f207ec26d407186ea21da036c37910e901661d2834680a315b405086b2809715ac2b480928083223441284db0c5600ee1bd888280570e1c44040158182001c00a843d00a10056024800700e201640038049009601c4036803b0a62002c03680490082012c03b846913ca00ac370808d111200541a3888303620da403a8824802b0054091403b8b4e11e401d407788d2002c01586e1078d01c62348191021d016604d805880830124036843f0012146c31e84fb00e2169c0208479032a02a2038c4ff0a360fbc03c807704e601c2036c0070aaa02fc04c800b00da226c242406d8132002c0368007018e10ac38140998af201b400380c708521dd2036c06d017e155404c889b00910266036804b8016012a036c06d017e15e427e80c70aaa1f2417184290e3901b60368429018d01b62bc80bf001210042bf80a7018e16042b885550f3e200413b84910aa61844064806d01321f82064c4d91001031e0638579018205c2063c0070af202fc060876f0aaa226c30a40c1801602ba05fc5790e0d02c60588154813b02c42f9403b8a0211a400487c90076026c2ab85a704be11dc054409b8136027417740b7816e087410f8864816f213410d884e8043001c01040b1816e001c05f80b0816f0b6c058c0b7001602c406040c5874e27e2060c0070356198405fc2d30cb902de33982d5000e1982058ca0d000e19b416a868080e70124039856d08da2794005844701ad01ce039800b0e2d02be00385868143002c003816a80f314143104057907e1662010c02105aa015a028c051003901de23c822680e30c3405785a90496153202bc00700e2016c098819700ad01c603b80710a02274421d86d080ef001c02b4071800e01da033c99705a1014616a805a803b019c2e280510ef601c400e40518b8a01443bc81a700cd) (ReplayFast.packedGroup 5 0x2244439888d11060edc29f808a80030044004800300c600142ca856b0aae15a42b685930ade030c09f81fd12c601a44018303008a08cc000802501d2003c4bf825309de05cc09e83bb00de024418c819f012601dc43f40018b26001411985950ad615a4055883b107a210400084a7043e1d3a008c0110012000c09f85950b26004c3ca824f0216005c05540138ade027a008c009000607f409f80c30a1e00142b585690b2611c40bc8011045a004c2b98051091215440488092802700142c98009000607f40618179002208b409f856d0ade027c00980150d7611143a24017886a00ba004c00310f6002443a804514a20dc443b400986fa21ea001c0090f2a005c1b98385000600641f788848013005c00180850011005e04d8017000615ac2b4856d068e0fbc38340198ad615b41a38a5a802f000c004c005011d000e0018005040a15ac2b680170032207400488230ba20c7440f836d10490066004801710460de441240178012006400b88810132223200bc009003202342b5856d068e0024001885f002e16542c9831d0456174430f883710ae12cc032401981a2000c0028204801b15b42b583470b2a164c0064017801200144388817070e21ca006c22b006d000e004800d0ad615a400180931119000e00680170006085c0db804b002700144398859043221b2001c019002e0014009800d000624dc02e829f070e0014004805310e621f4423816d016201044484003802e0014004801301ce00342c9822d000621cc42c886d0082286c44840038ad615a400181be8033005c002820a802f0344009c01303de2062009c00d104a000c2b4856b000a205c00488230a82202c353856f00c202ec2c9820b1026004c20181bd046608b417589371042017414f83c11036204411d816d0139003600b800d0012006400d84c7111a224400f885903de21ea00fc53f047a15ac2b6837b11060d1c11583a1010220e200dc009001a136a00cc00d1049005e006800510e50036002800d102e00241c38870801b002400b800d0a7a150444784c700120dd4442400d802e00242b5856d01320dd41c388851102185c26383470456013c44783a1106e003442b4017801215ac2b688230a8202641b6881d103e0d1c1158617098e0e84407804f104e204c006c23d0101000e2ab856d0b26005400d800303c100260068009000a15ac2ab85690b26024c10280190256007c1d0837d00460e941d784f1098e00a400b88aa80470e2440e401f801a002400285690ad6081404985570ada164c1a3807d098e00aa00cc00d0ad215ac0b7844d001a110c3fc4017800a0dd4023886f043e2152009c813094e)) (q (ReplayFast.packedGroup 3 0xe0068005000e000c16a805b085e0022002c197141a001c00540038016000c0cb801d085e0012006c0070007000c035400b80060152004c0030f6d00160018774800300044f2400380e601240c88001000601cc024889b05ba229a001c0730092064400581c880030004001856b0ada003c0028045068e02241a6400580120004001856b0aae15542b480050022024a002c0090006001400085570aaa220c1b2888900222762002c0090002000c2ab8555000a0034008c1f70999001600080050b2615342b585690d22024c444836b1119003e00080050a9500360068001000a164c2a685950ad615a42b6809313fa) (ReplayFast.packedGroup 1 0x300420004221800a8003001c004846d00020032001c003000900260048042801b00240c44003859a000a005c0af0013283400140058b22)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15563 : (runProg 6 (evenMask 217) (s15563,get4 s15563 0) p15563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h64 h80 h84 h93 h100 h107 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u108 := (R u44 Z2242 44)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s15563 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5805 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z1017 84),(R u57 Z2089 57),Z3647⟩,⟨⟨Z270,Z6610,Z270,Z270⟩,(R u121 Z1276 121),(R Z2453 u107 107),(R Z4415 u93 93)⟩,⟨⟨Z481,(R Z7537 u116 116),Z481,Z481⟩,(R Z1601 u93 93),(R u126 (R u117 Z2807 117) 126),Z4939⟩,⟨(R u71 Z749 71),(R u36 Z1834 36),(R u121 Z3057 121),Z5403⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6006,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1103,(R u44 Z2196 44),Z3854⟩,⟨⟨(R u71 Z325 71),(R Z6754 u28 28),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1385,(R u121 (R u117 Z2550 117) 121),Z4666⟩,⟨⟨Z540,(R Z7751 u28 28),Z540,Z540⟩,(R u65 Z1694 65),Z2856,(R Z5194 u93 93)⟩,⟨(R u80 Z805 80),Z1924,(R (R Z3233 u61 61) u64 64),Z5508⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6138,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1143 7),(R u44 (R u36 Z2256 36) 44),Z4094⟩,⟨⟨(R u71 Z364 71),(R Z6867 u116 116),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u84 Z1434 84),Z2655,Z4797⟩,⟨(R Z596 u108 108),Z1756,Z2897,Z5270⟩,⟨Z889,(R u7 Z1981 7),Z3378,(R Z5571 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6442 u116 116),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1209 84),(R u126 Z2382 126),Z4263⟩,⟨⟨(R u65 Z428 65),(R Z6899 u116 116),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u62 (R u30 Z1518 30) 62),Z2677,(R Z4859 u107 107)⟩,⟨(R u80 Z693 80),(R Z1817 u107 107),(R u121 Z2961 121),(R Z5343 u107 107)⟩,⟨Z943,(R u71 Z2019 71),Z3489,(R Z5723 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5855,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R u84 Z1021 84) u116 116),(R u121 Z2119 121),Z3670⟩,⟨⟨Z294,(R Z6646 u116 116),Z294,Z294⟩,Z1322,(R u80 Z2489 80),Z4448⟩,⟨⟨Z486,(R Z7592 u28 28),Z486,Z486⟩,Z1606,(R u126 Z2815 126),Z4950⟩,⟨(R u80 Z790 80),(R u44 (R u36 Z1838 36) 44),(R (R (R Z3118 u108 108) u116 116) u128 128),Z5410⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6030,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1121,(R u44 (R u36 Z2244 36) 44),Z3868⟩,⟨⟨(R u71 Z330 71),Z6799,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1391,(R (R Z2581 u54 54) u58 58),Z4735⟩,⟨⟨(R Z545 u107 107),(R Z7780 u116 116),(R Z545 u107 107),(R Z545 u107 107)⟩,(R u65 Z1701 65),Z2860,Z5201⟩,⟨(R u80 Z809 80),Z1957,(R (R Z3259 u125 125) u128 128),(R Z5519 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6254 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1161 71),(R u44 (R u36 Z2260 36) 44),Z4196⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z6885,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,(R u84 Z1438 84),Z2659,(R Z4804 u107 107)⟩,⟨Z625,(R Z1760 u100 100),(R (R Z2925 u116 116) u128 128),(R Z5283 u107 107)⟩,⟨Z899,(R u7 Z1990 7),Z3386,(R Z5608 u107 107)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z6462,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u84 Z1220 84),(R u126 Z2390 126),Z4292⟩,⟨⟨Z452,(R Z6990 u116 116),Z452,Z452⟩,Z1554,(R u117 Z2749 117),(R Z4869 u107 107)⟩,⟨(R u7 Z719 7),(R u36 Z1822 36),(R u126 (R u121 Z2992 121) 126),(R Z5373 u107 107)⟩,⟨(R u84 Z952 84),(R u36 Z2042 36),Z3501,(R Z5755 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5962,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u117 Z1053 117),(R u44 Z2151 44),Z3775⟩,⟨⟨(R u7 Z315 7),(R Z6710 u116 116),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1338,(R u57 Z2509 57),Z4562⟩,⟨⟨Z491,(R Z7641 u116 116),Z491,Z491⟩,(R u80 Z1649 80),Z2830,(R Z4972 u93 93)⟩,⟨(R u80 Z797 80),(R Z1897 u53 53),(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z5424 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6062 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1127 u94 94),(R u44 Z2248 44),Z3984⟩,⟨⟨Z334,(R Z6845 u28 28),Z334,Z334⟩,Z1423,(R Z2612 u116 116),(R Z4770 u93 93)⟩,⟨⟨(R u44 Z555 44),(R Z7821 u116 116),(R u44 Z555 44),(R u44 Z555 44)⟩,(R u36 Z1723 36),(R u117 Z2865 117),(R Z5225 u93 93)⟩,⟨(R u1 Z817 1),Z1965,Z3326,(R Z5549 u93 93)⟩⟩,⟨⟨⟨Z88,(R Z6362 u28 28),Z88,Z88⟩,(R u71 Z1169 71),Z2310,(R Z4220 u107 107)⟩,⟨⟨(R u1 Z389 1),Z6890,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1461,(R Z2663 u116 116),(R Z4816 u93 93)⟩,⟨Z647,(R Z1764 u100 100),(R (R Z2930 u116 116) u128 128),Z5304⟩,⟨(R u84 Z905 84),(R u7 Z1996 7),Z3413,(R Z5618 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6514,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u84 Z1226 84),Z2401,(R Z4316 u93 93)⟩,⟨⟨Z462,Z7153,Z462,Z462⟩,Z1584,(R (R u117 Z2766 117) u125 125),Z4891⟩,⟨(R u7 Z725 7),(R u44 (R u36 Z1826 36) 44),Z3018,(R Z5383 u107 107)⟩,⟨(R u84 Z999 84),Z2072,Z3519,Z5772⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5990 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1077,(R Z2186 u108 108),Z3825⟩,⟨⟨(R u71 Z320 71),Z6740,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1358,(R u121 Z2542 121),(R Z4594 u107 107)⟩,⟨⟨Z515,(R Z7734 u28 28),Z515,Z515⟩,(R u1 Z1666 1),(R u117 Z2852 117),Z4989⟩,⟨(R u80 Z801 80),(R u117 Z1909 117),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z5464 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6094 u116 116),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1135 7),(R u44 Z2252 44),Z4028⟩,⟨⟨(R u7 Z341 7),Z6858,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1429 84),Z2623,Z4782⟩,⟨(R u80 Z583 80),Z1743,Z2878,Z5240⟩,⟨(R u65 Z854 65),Z1974,Z3353,(R Z5566 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6394 u116 116),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1175 71),(R Z2345 u125 125),Z4244⟩,⟨⟨(R u65 Z421 65),Z6894,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u62 (R u30 Z1510 30) 62),(R u36 Z2669 36),Z4828⟩,⟨Z652,(R (R Z1813 u100 100) u107 107),(R u121 Z2952 121),(R Z5330 u93 93)⟩,⟨Z915,(R u71 Z2012 71),Z3427,Z5638⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6550 u28 28),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u57 Z1242 57),Z2437,(R Z4396 u93 93)⟩,⟨⟨Z476,(R Z7276 u116 116),Z476,Z476⟩,Z1589,(R (R u117 Z2771 117) u125 125),(R Z4923 u93 93)⟩,⟨(R u80 (R u71 Z740 71) 80),(R u36 Z1830 36),(R u121 Z3045 121),Z5398⟩,⟨(R u84 Z1007 84),(R Z2079 u100 100),Z3550,Z5786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5816 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R u84 Z1018 84) u116 116),(R u57 Z2095 57),Z3649⟩,⟨⟨Z289,(R Z6622 u116 116),Z289,Z289⟩,(R u121 Z1277 121),Z2454,(R Z4416 u93 93)⟩,⟨⟨Z482,(R Z7588 u28 28),Z482,Z482⟩,(R Z1602 u93 93),(R u126 Z2809 126),Z4942⟩,⟨(R u71 Z751 71),(R u44 (R u36 Z1835 36) 44),(R u121 Z3059 121),Z5405⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6010,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1105,(R u44 Z2198 44),Z3860⟩,⟨⟨(R u71 Z326 71),Z6757,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1388,(R u121 (R u117 Z2551 117) 121),Z4684⟩,⟨⟨(R Z541 u107 107),(R (R Z7752 u28 28) u116 116),(R Z541 u107 107),(R Z541 u107 107)⟩,(R u65 Z1695 65),Z2857,Z5195⟩,⟨(R u80 Z806 80),(R (R Z1945 u46 46) u54 54),Z3254,(R Z5511 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6162 u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1146 7),(R u44 (R u36 Z2257 36) 44),Z4100⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z6876 u116 116),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R u84 Z1435 84),Z2656,(R Z4799 u93 93)⟩,⟨Z609,Z1757,(R (R Z2899 u54 54) u64 64),Z5275⟩,⟨(R u84 Z891 84),(R u7 Z1984 7),Z3382,(R Z5574 u93 93)⟩⟩,⟨⟨⟨Z141,Z6446,Z141,Z141⟩,(R u84 Z1213 84),(R u126 Z2384 126),Z4264⟩,⟨⟨(R u65 Z430 65),Z6900,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u62 (R u30 Z1519 30) 62),(R u36 Z2678 36),Z4861⟩,⟨(R Z703 u94 94),(R u36 Z1819 36),(R u121 Z2962 121),Z5345⟩,⟨(R u84 Z945 84),(R u71 Z2021 71),Z3495,Z5740⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5860,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R u84 Z1022 84) u116 116),(R u121 Z2126 121),Z3675⟩,⟨⟨Z295,Z6650,Z295,Z295⟩,Z1328,(R u80 Z2495 80),Z4460⟩,⟨⟨Z487,(R (R Z7595 u28 28) u116 116),Z487,Z487⟩,Z1637,(R u126 Z2816 126),(R Z4966 u93 93)⟩,⟨(R u80 Z791 80),Z1871,(R (R Z3119 u116 116) u128 128),Z5415⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6046,(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1123 u94 94),(R u44 Z2245 44),Z3881⟩,⟨⟨(R u71 Z331 71),(R Z6840 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1392,(R Z2607 u116 116),(R Z4737 u93 93)⟩,⟨⟨Z546,Z7798,Z546,Z546⟩,(R u65 Z1704 65),(R u117 Z2862 117),Z5202⟩,⟨(R u80 Z810 80),Z1961,(R (R Z3260 u125 125) u128 128),(R Z5535 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6262,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1163 71),(R u44 Z2261 44),(R Z4200 u93 93)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z6887,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,Z1439,(R Z2660 u116 116),Z4811⟩,⟨Z629,(R Z1761 u100 100),(R (R Z2926 u116 116) u128 128),Z5296⟩,⟨(R u84 Z901 84),(R u7 Z1992 7),Z3388,Z5610⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6466,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u84 Z1221 84),(R u126 Z2391 126),Z4304⟩,⟨⟨Z453,(R Z7007 u116 116),Z453,Z453⟩,Z1557,(R u117 Z2757 117),(R Z4874 u107 107)⟩,⟨(R u7 Z720 7),(R u44 (R u36 Z1823 36) 44),(R u126 (R u121 Z2996 121) 126),Z5375⟩,⟨Z969,Z2059,Z3503,(R Z5759 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5974,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u117 Z1056 117),Z2180,Z3780⟩,⟨⟨(R u7 Z317 7),Z6713,(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1339 u94 94),(R u121 Z2535 121),Z4568⟩,⟨⟨Z492,(R Z7658 u116 116),Z492,Z492⟩,(R (R Z1654 u94 94) u128 128),(R Z2848 u53 53),(R Z4977 u93 93)⟩,⟨(R u80 Z798 80),(R u117 Z1900 117),(R u126 Z3204 126),(R Z5429 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6070,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1128 u94 94),(R u44 Z2249 44),(R Z3996 u93 93)⟩,⟨⟨(R u7 Z335 7),(R (R Z6846 u28 28) u116 116),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z1425 84),Z2613,Z4774⟩,⟨⟨(R u80 Z573 80),(R Z7825 u116 116),(R u80 Z573 80),(R u80 Z573 80)⟩,(R u36 Z1724 36),(R u117 Z2866 117),(R Z5228 u93 93)⟩,⟨(R u1 Z823 1),Z1968,Z3335,(R Z5550 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6370,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1171 71),Z2336,Z4224⟩,⟨⟨(R u1 Z392 1),(R Z6891 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u62 (R u30 Z1504 30) 62),(R Z2664 u116 116),(R (R Z4817 u93 93) u107 107)⟩,⟨(R Z649 u93 93),(R u36 Z1773 36),(R (R (R u57 Z2948 57) u58 58) u61 61),Z5305⟩,⟨(R u84 Z906 84),(R u7 Z1997 7),Z3422,(R Z5619 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6526 u116 116),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u84 Z1227 84),Z2427,(R Z4371 u93 93)⟩,⟨⟨Z469,(R Z7156 u116 116),Z469,Z469⟩,Z1585,(R (R u117 Z2767 117) u125 125),Z4892⟩,⟨(R u80 (R u71 Z733 71) 80),(R u44 (R u36 Z1827 36) 44),(R u57 Z3019 57),(R Z5384 u107 107)⟩,⟨(R u84 Z1001 84),Z2076,Z3545,Z5774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5994,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1079,Z2187,Z3829⟩,⟨⟨(R u71 Z321 71),Z6741,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1372,(R u121 (R u117 Z2544 117) 121),(R Z4614 u107 107)⟩,⟨⟨Z519,(R (R Z7739 u28 28) u116 116),Z519,Z519⟩,(R u1 Z1672 1),(R u117 Z2853 117),Z5019⟩,⟨(R u80 Z802 80),(R u117 Z1911 117),Z3211,Z5471⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6114,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1137 7),(R u44 (R u36 Z2253 36) 44),Z4040⟩,⟨⟨(R u7 Z344 7),(R Z6861 u116 116),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1431 84),Z2632,Z4783⟩,⟨(R u80 Z584 80),Z1744,Z2884,Z5245⟩,⟨(R u65 Z856 65),Z1975,Z3357,(R Z5567 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6418,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1203 u20 20),(R Z2346 u125 125),Z4248⟩,⟨⟨(R u65 Z422 65),Z6895,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u62 (R u30 Z1513 30) 62),Z2671,(R Z4829 u107 107)⟩,⟨Z657,(R Z1814 u100 100),(R u121 Z2955 121),(R Z5333 u93 93)⟩,⟨(R Z938 u20 20),(R u71 Z2013 71),Z3428,Z5652⟩⟩,⟨⟨⟨Z247,(R (R Z6562 u28 28) u116 116),Z247,Z247⟩,(R u121 Z1265 121),Z2443,(R Z4400 u93 93)⟩,⟨⟨Z478,(R Z7285 u116 116),Z478,Z478⟩,Z1597,(R u126 (R u117 Z2800 117) 126),Z4924⟩,⟨(R u71 Z745 71),(R u36 Z1831 36),(R u121 Z3046 121),Z5400⟩,⟨(R u84 Z1008 84),(R Z2081 u100 100),Z3613,(R Z5794 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5838,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R u84 Z1019 84) u116 116),(R u121 Z2115 121),Z3651⟩,⟨⟨Z291,Z6634,Z291,Z291⟩,Z1288,(R u44 Z2459 44),(R Z4420 u93 93)⟩,⟨⟨Z483,(R Z7589 u28 28),Z483,Z483⟩,(R Z1603 u93 93),(R u126 Z2812 126),Z4945⟩,⟨(R u80 Z785 80),(R u44 (R u36 Z1836 36) 44),Z3071,Z5406⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6022 u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1114,Z2207,Z3861⟩,⟨⟨(R u71 Z327 71),(R Z6762 u116 116),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1389,Z2560,Z4700⟩,⟨⟨(R Z543 u107 107),(R (R Z7761 u28 28) u116 116),(R Z543 u107 107),(R Z543 u107 107)⟩,(R u65 Z1698 65),Z2858,Z5198⟩,⟨(R u80 Z807 80),Z1951,Z3257,(R (R Z5512 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6206,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1148 7),(R u44 Z2258 44),Z4104⟩,⟨⟨(R u71 Z366 71),(R Z6881 u116 116),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1436,Z2657,Z4800⟩,⟨Z615,Z1758,Z2914,Z5276⟩,⟨(R u84 Z892 84),(R u7 Z1986 7),Z3384,(R Z5579 u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z6450,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1215 84),(R u126 Z2386 126),(R Z4278 u107 107)⟩,⟨⟨(R u65 Z431 65),(R Z6957 u116 116),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u62 (R u30 Z1520 30) 62),(R u36 Z2680 36),Z4866⟩,⟨Z705,(R u44 (R u36 Z1820 36) 44),(R u121 Z2963 121),Z5350⟩,⟨(R u84 Z948 84),(R u71 Z2022 71),Z3498,Z5741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5866,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1046 u53 53),(R u121 Z2128 121),Z3754⟩,⟨⟨Z296,(R Z6682 u116 116),Z296,Z296⟩,(R Z1336 u94 94),(R (R Z2501 u108 108) u128 128),Z4464⟩,⟨⟨Z488,(R Z7603 u116 116),Z488,Z488⟩,(R u80 Z1638 80),(R u126 Z2818 126),(R Z4969 u93 93)⟩,⟨(R u80 Z795 80),(R Z1894 u53 53),(R (R Z3120 u108 108) u128 128),(R Z5421 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6054,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1124 u94 94),(R u44 Z2246 44),Z3883⟩,⟨⟨(R u71 Z332 71),(R Z6841 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1421,(R Z2608 u116 116),Z4738⟩,⟨⟨Z548,(R Z7801 u116 116),Z548,Z548⟩,Z1706,(R u117 Z2863 117),Z5206⟩,⟨Z811,Z1962,(R (R Z3261 u125 125) u128 128),(R (R Z5542 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6354,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1165 71),(R u44 (R u36 Z2262 36) 44),Z4204⟩,⟨⟨(R u71 Z370 71),Z6888,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1440 84),(R Z2661 u116 116),Z4812⟩,⟨Z632,(R Z1762 u100 100),(R Z2928 u128 128),Z5298⟩,⟨(R u84 Z903 84),(R u7 Z1993 7),Z3390,Z5615⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6486 u116 116),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1223,(R u126 Z2393 126),Z4307⟩,⟨⟨Z456,(R Z7020 u116 116),Z456,Z456⟩,Z1560,(R u117 Z2758 117),(R Z4875 u107 107)⟩,⟨(R u7 Z722 7),(R u36 Z1824 36),(R u126 (R u121 Z2997 121) 126),Z5376⟩,⟨(R u84 Z997 84),Z2064,Z3505,(R Z5760 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5982,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1070 u93 93),(R Z2183 u108 108),Z3823⟩,⟨⟨(R u71 Z318 71),Z6724,(R u71 Z318 71),(R u71 Z318 71)⟩,(R Z1340 u94 94),(R u121 (R u117 Z2538 117) 121),Z4580⟩,⟨⟨Z503,(R Z7703 u116 116),Z503,Z503⟩,Z1659,Z2850,Z4981⟩,⟨(R u80 Z799 80),(R u117 Z1903 117),(R u126 Z3205 126),Z5433⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6074,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1129,(R u44 (R u36 Z2250 36) 44),(R Z4014 u107 107)⟩,⟨⟨(R u7 Z337 7),(R Z6854 u116 116),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1426,Z2619,(R Z4775 u107 107)⟩,⟨⟨(R u80 Z578 80),(R Z7830 u116 116),(R u80 Z578 80),(R u80 Z578 80)⟩,(R u36 Z1726 36),Z2868,(R Z5233 u93 93)⟩,⟨(R u65 Z843 65),Z1969,Z3351,(R (R Z5552 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6374,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1172 71),(R Z2342 u125 125),Z4228⟩,⟨⟨(R u1 Z398 1),Z6892,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u62 (R u30 Z1507 30) 62),Z2667,(R Z4819 u93 93)⟩,⟨(R Z650 u93 93),Z1791,(R u121 Z2949 121),Z5310⟩,⟨Z908,(R u71 Z2007 71),Z3424,(R Z5623 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6538 u28 28),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1232,Z2430,(R Z4372 u93 93)⟩,⟨⟨Z472,(R Z7178 u28 28),Z472,Z472⟩,Z1586,(R (R u117 Z2769 117) u125 125),Z4901⟩,⟨(R u80 (R u71 Z736 71) 80),(R u36 Z1828 36),(R u57 Z3029 57),(R Z5388 u107 107)⟩,⟨(R u84 Z1002 84),(R Z2077 u100 100),Z3546,Z5776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5998,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1082,(R Z2188 u108 108),Z3830⟩,⟨⟨(R u71 Z322 71),Z6743,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1373,(R u121 Z2547 121),Z4652⟩,⟨⟨Z522,(R Z7741 u28 28),Z522,Z522⟩,(R u65 Z1689 65),(R u117 Z2854 117),(R Z5027 u107 107)⟩,⟨(R u80 Z803 80),(R u117 Z1914 117),Z3231,Z5472⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6126,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1139 7),(R u44 Z2254 44),Z4056⟩,⟨⟨(R u71 Z361 71),Z6864,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1432,Z2651,(R Z4785 u93 93)⟩,⟨Z586,Z1746,Z2885,Z5258⟩,⟨Z882,Z1976,Z3373,(R Z5569 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6422,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1205 u20 20),(R u126 Z2377 126),(R Z4259 u93 93)⟩,⟨⟨(R u65 Z424 65),Z6896,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u62 (R u30 Z1515 30) 62),(R u36 Z2672 36),Z4836⟩,⟨(R u80 Z680 80),(R (R Z1815 u100 100) u107 107),(R u121 Z2956 121),(R Z5338 u93 93)⟩,⟨(R Z940 u20 20),(R u71 Z2016 71),Z3443,Z5714⟩⟩,⟨⟨⟨Z268,(R Z6594 u116 116),Z268,Z268⟩,(R u121 Z1270 121),Z2451,(R Z4404 u93 93)⟩,⟨⟨Z479,(R Z7510 u116 116),Z479,Z479⟩,Z1598,(R u126 (R u117 Z2803 117) 126),Z4931⟩,⟨(R u71 Z746 71),(R u44 (R u36 Z1832 36) 44),(R u121 Z3048 121),Z5401⟩,⟨(R u84 Z1010 84),(R Z2082 u100 100),Z3644,(R Z5800 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5854,(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R u84 Z1020 84) u116 116),(R u121 Z2117 121),Z3663⟩,⟨⟨Z293,Z6642,Z293,Z293⟩,Z1317,Z2482,(R Z4434 u107 107)⟩,⟨⟨Z485,(R Z7590 u28 28),Z485,Z485⟩,(R Z1605 u93 93),(R u126 Z2813 126),Z4946⟩,⟨(R u80 Z788 80),(R u36 Z1837 36),(R (R (R Z3093 u28 28) u58 58) u64 64),Z5409⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6026,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1118,(R u44 Z2243 44),Z3866⟩,⟨⟨(R u71 Z329 71),Z6772,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1390,Z2576,Z4721⟩,⟨⟨(R Z544 u107 107),(R Z7774 u116 116),(R Z544 u107 107),(R Z544 u107 107)⟩,(R u65 Z1700 65),Z2859,(R Z5199 u107 107)⟩,⟨(R u80 Z808 80),Z1954,(R (R Z3258 u125 125) u128 128),(R Z5514 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6226 u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1158 71),(R u44 (R u36 Z2259 36) 44),Z4192⟩,⟨⟨(R u71 Z367 71),Z6884,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1437 84),Z2658,Z4803⟩,⟨Z620,(R Z1759 u100 100),Z2920,(R Z5278 u107 107)⟩,⟨(R u84 Z894 84),(R u7 Z1987 7),Z3385,(R Z5586 u93 93)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z6454 u28 28),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1219 84),(R u126 Z2388 126),Z4286⟩,⟨⟨Z440,(R Z6980 u116 116),Z440,Z440⟩,Z1553,(R u36 Z2683 36),Z4867⟩,⟨(R u7 Z716 7),(R u36 Z1821 36),(R (R u121 Z2964 121) u125 125),Z5366⟩,⟨(R u84 Z950 84),(R u71 Z2023 71),Z3500,(R Z5754 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5954,(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1049 u53 53),Z2136,Z3756⟩,⟨⟨(R u7 Z304 7),Z6686,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1337 u94 94),Z2507,(R Z4554 u107 107)⟩,⟨⟨Z490,(R Z7616 u116 116),Z490,Z490⟩,(R u80 Z1640 80),Z2825,(R (R Z4970 u93 93) u107 107)⟩,⟨(R u80 Z796 80),(R Z1895 u53 53),(R (R Z3121 u108 108) u116 116),(R (R Z5422 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6058,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1126 u94 94),(R u44 (R u36 Z2247 36) 44),Z3884⟩,⟨⟨(R u71 Z333 71),(R Z6843 u28 28),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u84 Z1422 84),Z2611,Z4749⟩,⟨⟨(R u44 Z550 44),(R Z7810 u116 116),(R u44 Z550 44),(R u44 Z550 44)⟩,Z1712,(R u117 Z2864 117),(R Z5222 u93 93)⟩,⟨(R u1 Z814 1),Z1963,Z3319,(R Z5544 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6358,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1167 71),Z2295,Z4216⟩,⟨⟨Z387,Z6889,Z387,Z387⟩,Z1443,(R Z2662 u116 116),(R Z4813 u93 93)⟩,⟨(R Z646 u93 93),Z1763,(R (R Z2929 u116 116) u128 128),Z5301⟩,⟨(R u84 Z904 84),(R u7 Z1995 7),Z3412,Z5616⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6506,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u84 Z1225 84),(R u126 Z2394 126),Z4308⟩,⟨⟨Z459,Z7145,Z459,Z459⟩,Z1566,(R u117 Z2761 117),Z4887⟩,⟨(R u7 Z723 7),(R u36 Z1825 36),(R u126 (R u121 Z2998 121) 126),Z5380⟩,⟨(R u84 Z998 84),Z2070,Z3506,Z5766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5986,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1076,(R Z2185 u108 108),Z3824⟩,⟨⟨(R u71 Z319 71),Z6731,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1341,(R u121 Z2541 121),Z4582⟩,⟨⟨Z514,(R Z7716 u116 116),Z514,Z514⟩,(R u1 Z1663 1),(R Z2851 u53 53),(R Z4982 u107 107)⟩,⟨(R u80 Z800 80),(R u117 Z1905 117),(R u126 Z3207 126),Z5441⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6082,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u7 Z1132 7),(R u44 (R u36 Z2251 36) 44),Z4022⟩,⟨⟨(R u7 Z340 7),Z6856,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1428 84),Z2620,Z4777⟩,⟨Z580,Z1729,Z2876,Z5237⟩,⟨(R u65 Z849 65),Z1971,Z3352,(R (R Z5557 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6382,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1174 71),(R Z2344 u125 125),Z4232⟩,⟨⟨(R u65 Z415 65),Z6893,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u62 (R u30 Z1509 30) 62),Z2668,(R Z4825 u93 93)⟩,⟨(R Z651 u93 93),Z1803,(R u121 Z2951 121),(R Z5327 u93 93)⟩,⟨Z910,(R u71 Z2010 71),Z3425,Z5636⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6542 u28 28),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u57 Z1239 57),Z2435,(R Z4384 u93 93)⟩,⟨⟨Z473,(R Z7270 u116 116),Z473,Z473⟩,Z1588,(R (R u117 Z2770 117) u125 125),Z4921⟩,⟨(R u80 (R u71 Z739 71) 80),(R u44 (R u36 Z1829 36) 44),(R u57 Z3031 57),Z5397⟩,⟨(R u84 Z1004 84),(R Z2078 u100 100),Z3547,Z5777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6002,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1088,(R u44 Z2194 44),Z3833⟩,⟨⟨(R u71 Z324 71),Z6745,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1375,(R u121 Z2548 121),Z4664⟩,⟨⟨Z525,(R Z7749 u28 28),Z525,Z525⟩,(R u65 Z1692 65),(R u117 Z2855 117),Z5044⟩,⟨(R u80 Z804 80),Z1919,(R (R Z3232 u61 61) u64 64),(R Z5479 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6130 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u7 Z1141 7),(R u44 Z2255 44),(R Z4068 u93 93)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z6866,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,Z1433,Z2652,Z4786⟩,⟨(R u80 Z589 80),Z1755,Z2888,(R Z5268 u107 107)⟩,⟨(R Z885 u20 20),Z1977,Z3375,(R Z5570 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6430,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1207 u20 20),(R u126 Z2380 126),(R Z4260 u93 93)⟩,⟨⟨(R u65 Z427 65),Z6898,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u62 (R u30 Z1516 30) 62),(R u36 Z2674 36),Z4837⟩,⟨(R u80 Z691 80),(R (R Z1816 u100 100) u107 107),(R u121 Z2957 121),Z5342⟩,⟨(R Z942 u20 20),(R u71 Z2018 71),Z3445,Z5715⟩⟩,⟨⟨⟨Z269,Z6602,Z269,Z269⟩,(R u121 Z1271 121),(R Z2452 u107 107),(R Z4412 u93 93)⟩,⟨⟨Z480,(R Z7520 u116 116),Z480,Z480⟩,(R Z1600 u93 93),(R u126 (R u117 Z2806 117) 126),(R Z4938 u93 93)⟩,⟨(R u71 Z748 71),(R u44 (R u36 Z1833 36) 44),(R u121 Z3055 121),Z5402⟩,⟨(R u84 Z1013 84),(R u57 Z2086 57),Z3645,(R Z5802 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15563 ok15563)
