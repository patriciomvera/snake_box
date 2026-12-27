import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s38860 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 891813892429758502) (lf 57349)) (node (lf 15100813471) (lf 963853888912785432) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821735768159698950) (lf 117654858416180) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941383) (lf 1130507970409906202) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1253513) (lf 3506547) (lf 1253513) (lf 1253513)) (node (lf 102815948431523) (lf 918828887084204060) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695947) (lf 9150593969139103825978) (lf 1695947) (lf 1695947)) (node (lf 17181843692) (lf 1130514568553513002) (lf 17181843692) (lf 17181843692))) (node (node (lf 12013756563) (lf 139646432673803) (lf 12013756563) (lf 12013756563)) (node (lf 30239992635415) (lf 981902372551442460) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 1035947768177016922) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056413) (lf 134704670638160) (lf 2056413) (lf 2056413))) (node (node (lf 119309428007063) (lf 1116994971229945914) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819292335) (lf 8265105209906579554348) (lf 12819292335) (lf 12819292335)) (node (lf 14698602703) (lf 1130484879725854732) (lf 14698602703) (lf 14698602703)) (node (lf 3375385) (lf 675621311187435540) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335429) (lf 3490135) (lf 12348882992) (lf 1335429)) (node (lf 15235080355) (lf 7896125281440327368728) (lf 15235080355) (lf 15235080355)) (node (lf 14497120392) (lf 1144037459110920244) (lf 14497120392) (lf 14497120392)) (node (lf 61030076604459) (lf 1130514567882424352) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 918828891648401540) (lf 3473791) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11068262641749675245580) (lf 119852807651356) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5839167571) (lf 9150593979034708475980) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 16442327088) (lf 2023603) (lf 2023603))) (node (node (lf 83572884127876) (lf 100059182432267) (lf 83572884127876) (lf 83572884127876)) (node (lf 7010591510958326464662) (lf 1080987063388209180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210438565912) (lf 9371981942711529554020) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 17249067257) (lf 7969660047360073564168) (lf 17249067257) (lf 17249067257))) (node (node (lf 1269787) (lf 1008923970718318603) (lf 1269787) (lf 1269787)) (node (lf 17181425824) (lf 1080958476085968940) (lf 17181425824) (lf 17181425824)) (node (lf 1585320401054597152) (lf 1103500665357533196) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227941) (lf 972858889278455828) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3375461) (lf 130854232637520) (lf 4630618117)) (node (lf 125905692565637) (lf 9371900836136794882072) (lf 125905692565637) (lf 125905692565637)) (node (lf 119860459299010) (lf 8043618185729653817398) (lf 119860459299010) (lf 119860459299010)) (node (lf 69826572574823) (lf 1130512369127571492) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433735) (lf 1026904284635267083) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 1080963973643681820) (lf 7449468971) (lf 7449468971)) (node (lf 8043744303020015894674) (lf 9371954912317672259668) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800679) (lf 16443179112) (lf 8523800679) (lf 8523800679))) (node (node (lf 118207768879251) (lf 9060565044) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228341787) (lf 1144046255204073500) (lf 4228341787) (lf 4228341787)) (node (lf 16711950553) (lf 1103458883646619656) (lf 16711950553) (lf 16711950553)) (node (lf 3318163) (lf 7969849198544423469064) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 1080990361923141643) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 954865381221548084) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 134700107366420) (lf 15369789635) (lf 15369789635)) (node (lf 3260721) (lf 8781623037976501747732) (lf 3260721) (lf 3260721)))) (node (node (node (lf 319495) (lf 3457387) (lf 319495) (lf 319495)) (node (lf 12416508041) (lf 8486529178191163850776) (lf 12416508041) (lf 12416508041)) (node (lf 121509793800333) (lf 1144014369366818870) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144046262788145326) (lf 1103490771497566246) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 5436219409) (lf 119852807454731) (lf 5436219409) (lf 5436219409)) (node (lf 1369155862660481040) (lf 1008918473160097820) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 9003002018649834406036) (lf 8855446079352376918102) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372063017957162926262) (lf 134703328591940) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 48929945346057) (lf 1008906378532012043) (lf 48929945346057) (lf 48929945346057)) (node (lf 483357) (lf 819749697295401004) (lf 483357) (lf 483357)) (node (lf 15101305051) (lf 138001058430984) (lf 15101305051) (lf 15101305051)) (node (lf 3326221) (lf 666609717644263436) (lf 3326221) (lf 3326221))) (node (node (lf 1319071) (lf 1116976278524887064) (lf 1319071) (lf 1319071)) (node (lf 14295867589) (lf 1080976068271767604) (lf 14295867589) (lf 14295867589)) (node (lf 1099004218327990436) (lf 1103490770423824406) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178821) (lf 828753601236353050) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548869) (lf 3211601) (lf 101166210678822) (lf 548869)) (node (lf 15100813457) (lf 83569997676568) (lf 15100813457) (lf 15100813457)) (node (lf 15503843527) (lf 1008926169741606964) (lf 15503843527) (lf 15503843527)) (node (lf 1108016365720846534) (lf 137999044706330) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 614411) (lf 3424633) (lf 614411) (lf 614411)) (node (lf 102266125508770) (lf 1008900880973791260) (lf 102266125508770) (lf 102266125508770)) (node (lf 1958095) (lf 8855473085556978401338) (lf 1958095) (lf 1958095)) (node (lf 811091) (lf 1130522265135022122) (lf 811091) (lf 811091))) (node (node (lf 46731190509587) (lf 837764092583575563) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512780695877238806) (lf 1080981565829988380) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076770979996205891734) (lf 1144034160576118874) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007277) (lf 134706147213392) (lf 2007277) (lf 2007277))) (node (node (lf 101715094446217) (lf 1026932871938015243) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325151) (lf 8486484153190006341676) (lf 17114325151) (lf 17114325151)) (node (lf 17114521759) (lf 1130494775330652172) (lf 17114521759) (lf 17114521759)) (node (lf 3162395) (lf 7969687075554907602964) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597575) (lf 3359067) (lf 130849266532400) (lf 1597575)) (node (lf 1351717) (lf 918817893981454360) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 1117018059967332404) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545428901930) (lf 137999447556128) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 253969) (lf 116557292929035) (lf 253969) (lf 253969)) (node (lf 130303739076749) (lf 7113965596) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151171) (lf 8043744303011894837332) (lf 5839151171) (lf 5839151171)) (node (lf 1859795) (lf 16442523696) (lf 1859795) (lf 1859795))) (node (node (lf 116558232961156) (lf 116553870114827) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651826838) (lf 125351439925276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384981) (lf 9150666049822886068324) (lf 14564384981) (lf 14564384981)) (node (lf 17249018097) (lf 828744803935240200) (lf 17249018097) (lf 17249018097))) (node (node (lf 85232590831888008332066826) (lf 1080981567373705302) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033730115) (lf 837769590141796404) (lf 5033730115) (lf 5033730115)) (node (lf 17248821409) (lf 1103472078591655956) (lf 17248821409) (lf 17248821409)) (node (lf 3260711) (lf 101165002719252) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3506533) (lf 909835983359918150) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 8486466127796380549144) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921869) (lf 963870382929657910) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324303) (lf 1103500666968145956) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695919) (lf 1143997877296545816) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 954865381221548060) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 9371972926716181774420) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 1130512370872401982) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782145171) (lf 131948911951883) (lf 118209782145171) (lf 118209782145171)) (node (lf 11584834533905444192282) (lf 918828887084269612) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1794139) (lf 1130485978969063432) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 5903624713299868942348) (lf 3547567) (lf 3547567))) (node (node (lf 1946329101) (lf 774702701744455704) (lf 1946329101) (lf 1946329101)) (node (lf 55530505150469) (lf 1026922976333217844) (lf 55530505150469) (lf 55530505150469)) (node (lf 1035953273856082082) (lf 1130491477466808342) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391797) (lf 7305658333195195957270) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (node (lf 11141415048) (lf 9371972893730832941080) (lf 11141415048) (lf 11141415048)) (node (lf 1062962225558880396) (lf 918836585679126586) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856913489) (lf 137999850012710) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 87970662154376) (lf 125353386082332) (lf 87970662154376) (lf 87970662154376)) (node (lf 3557187619) (lf 1080976068271767580) (lf 3557187619) (lf 3557187619)) (node (lf 1761367) (lf 8855464093750886432854) (lf 1761367) (lf 1761367)) (node (lf 206716307161176) (lf 138001997496390) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48930482233353) (lf 100062672109579) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564735) (lf 8043618180232095678508) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 1103490769484300296) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 7969714092754625363980) (lf 3260687) (lf 3260687))) (node (node (lf 12819095703) (lf 7822194189957278826520) (lf 12819095703) (lf 12819095703)) (node (lf 14295801989) (lf 981901273039798324) (lf 14295801989) (lf 14295801989)) (node (lf 61029942616135) (lf 137998776270870) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342661) (lf 747685504442744864) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286731) (lf 3342673) (lf 909818391173873702) (lf 286731)) (node (lf 2885984291) (lf 819738702179123224) (lf 2885984291) (lf 2885984291)) (node (lf 13356277897) (lf 1080983764853276724) (lf 13356277897) (lf 13356277897)) (node (lf 1108016365720617126) (lf 1103472079396962336) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81000833945388945089052676) (lf 3539321) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288703019) (lf 1080958476085461020) (lf 3288703019) (lf 3288703019)) (node (lf 62127843418129) (lf 1144016568390074426) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023669) (lf 16443179056) (lf 2023669) (lf 2023669))) (node (node (lf 29138736029701) (lf 981879282806915083) (lf 29138736029701) (lf 29138736029701)) (node (lf 105015777091735) (lf 1035947767908483100) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603545) (lf 8855464099248444571744) (lf 48934106603545) (lf 48934106603545)) (node (lf 2089087) (lf 1130534362850115672) (lf 2089087) (lf 2089087))) (node (node (lf 119307817394313) (lf 1144026463994478603) (lf 119307817394313) (lf 119307817394313)) (node (lf 9371806279240076607646) (lf 9150593961442522431532) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1144037465285836958) (lf 137998104920076) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3293467) (lf 720657311219318804) (lf 3293467) (lf 3293467)))) (node (node (node (lf 873787397950718084) (lf 3490139) (lf 107764488208452) (lf 873787397950718084)) (node (lf 10773132750418740527108) (lf 7896161310237346398232) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291233317385788735498) (lf 1117019159478976564) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177901) (lf 1103475378200330276) (lf 16175177901) (lf 16175177901))) (node (node (lf 647199) (lf 774702701744422923) (lf 647199) (lf 647199)) (node (lf 129753983254668) (lf 837769590141796380) (lf 129753983254668) (lf 129753983254668)) (node (lf 14698586323) (lf 963886875604074580) (lf 14698586323) (lf 14698586323)) (node (lf 2040053) (lf 138001461477438) (lf 2040053) (lf 2040053))) (node (node (lf 47832447000599) (lf 119852807651339) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622839) (lf 126450951569436) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 1117019159479009382) (lf 16711885015) (lf 16711885015)) (node (lf 2105585) (lf 675614717875765256) (lf 2105585) (lf 2105585))) (node (node (lf 120409073868947) (lf 1026940568519524363) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161584323) (lf 1008906378532012084) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 138001058529300) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 882786896194338836) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074117765) (lf 3457383) (lf 1071967769371410506) (lf 11074117765)) (node (lf 15503515811) (lf 9371909843336049639448) (lf 15503515811) (lf 15503515811)) (node (lf 1495239061920104460) (lf 981884781439172662) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192058063) (lf 1130534359360454692) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2214731789) (lf 3489890311) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 1026922976333217820) (lf 16040452263) (lf 16040452263)) (node (lf 1531270608053633044) (lf 9371981933915436531796) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130775) (lf 134702925938750) (lf 16712130775) (lf 16712130775))) (node (node (lf 7896026205551489900678) (lf 139646432870411) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 102816351084699) (lf 1008900880973856812) (lf 102816351084699) (lf 102816351084699)) (node (lf 190221619118106) (lf 1130493675550572552) (lf 190221619118106) (lf 190221619118106)) (node (lf 3227913) (lf 666609713886167052) (lf 3227913) (lf 3227913))) (node (node (lf 2214846487) (lf 918817891967795224) (lf 2214846487) (lf 2214846487)) (node (lf 11953940565910645915652) (lf 1116994970222805044) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1603338648727339076) (lf 1130494776001740822) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3424567) (lf 101165136936982) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9739988966106397196292) (lf 3408241) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 9371981900930087698456) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 8412670162993851039802) (lf 1695823) (lf 1695823)) (node (lf 1657386792662138960) (lf 1103512761730449446) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1812127763) (lf 7113768967) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 981901273039798300) (lf 12282388627) (lf 12282388627)) (node (lf 103367511405016791359471638) (lf 9150621006130030886998) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9445854497302812229816) (lf 1103512763877933126) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 88520954929301) (lf 1144014369366392843) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823216672799) (lf 9150422824656682041388) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101288655) (lf 134699301863432) (lf 15101288655) (lf 15101288655)) (node (lf 3195157) (lf 76972793659404) (lf 3195157) (lf 3195157))) (node (node (lf 53328528793625) (lf 8486276976612030644248) (lf 53328528793625) (lf 53328528793625)) (node (lf 125907840311429) (lf 116555346772020) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808365607) (lf 1103512760656707606) (lf 61029808365607) (lf 61029808365607)) (node (lf 3260743) (lf 765702103586127908) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3490133) (lf 909820590197129258) (lf 548899)) (node (lf 12013838499) (lf 837753100688637976) (lf 12013838499) (lf 12013838499)) (node (lf 118760544960648) (lf 1035951066443415604) (lf 118760544960648) (lf 118760544960648)) (node (lf 66528037642343) (lf 134702523744288) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288703013) (lf 102258474123292) (lf 3288703013) (lf 3288703013)) (node (lf 101553901350691461298487312) (lf 8412679180088710447180) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007219) (lf 134703462531120) (lf 2007219) (lf 2007219))) (node (node (lf 83417800140907063963435012) (lf 1080958476085461003) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015642841255) (lf 1144034160575987740) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769429) (lf 9371981940512506298464) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114783983) (lf 5903624711100845686792) (lf 17114783983) (lf 17114783983))) (node (node (lf 7969714099905612644488) (lf 1008922871206674443) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17248493729) (lf 1035922479409578028) (lf 17248493729) (lf 17248493729)) (node (lf 53332287299617) (lf 1130512367516958732) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244321) (lf 747678908983590932) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 111063023091786) (lf 2483101701)) (node (lf 125905692565667) (lf 8486457120597125791768) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982156300482) (lf 139646433312820) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1080994217999302828) (lf 134702523777060) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1302673) (lf 954846692946640920) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 1008906378532012060) (lf 4228259887) (lf 4228259887)) (node (lf 14430134467) (lf 8412724220483030745172) (lf 14430134467) (lf 14430134467)) (node (lf 8523817079) (lf 138002266783818) (lf 8523817079) (lf 8523817079))) (node (node (lf 84023517546404981246148614) (lf 125351036878859) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16711622809) (lf 131948912394268) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930389) (lf 9372063008604333998182) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195139) (lf 828753600028393480) (lf 3195139) (lf 3195139))) (node (node (lf 981886983952621714) (lf 1117015860944044043) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 15235342531) (lf 1080963973643681844) (lf 15235342531) (lf 15235342531)) (node (lf 6913024035) (lf 1130512368053829652) (lf 6913024035) (lf 6913024035)) (node (lf 3506477) (lf 972858889278717972) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221798021) (lf 3342697) (lf 13221798021) (lf 13221798021)) (node (lf 127005875364007) (lf 1008889886529028120) (lf 127005875364007) (lf 127005875364007)) (node (lf 130305886871749) (lf 8855473083357955145782) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773452463) (lf 134702523793446) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288473609) (lf 112155286536203) (lf 3288473609) (lf 3288473609)) (node (lf 1369155862660497452) (lf 1116994970222805020) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 121510599237781) (lf 9372026969911710318676) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114783927) (lf 1130512371275055172) (lf 17114783927) (lf 17114783927))) (node (node (lf 13745439023113) (lf 954863185621057590) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126002723126591642) (lf 1080958476085526572) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14698569931) (lf 1130496974085505032) (lf 14698569931) (lf 14698569931)) (node (lf 3178765) (lf 7305577262904345001996) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 1026904284635299864) (lf 4228112407) (lf 4228112407)) (node (lf 15369543875) (lf 1008918473160097844) (lf 15369543875) (lf 15369543875)) (node (lf 125909316706469) (lf 134702523662358) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277119) (lf 7969903249436533407766) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10268778629) (lf 3506545) (lf 10268778629) (lf 10268778629)) (node (lf 90068884478223274941366282) (lf 9372062965723380514840) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 8412697184591615311930) (lf 5302214727) (lf 5302214727)) (node (lf 140753663541484) (lf 138001058709546) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161191059) (lf 131948911755275) (lf 14161191059) (lf 14161191059)) (node (lf 3557187621) (lf 116555346771996) (lf 3557187621) (lf 3557187621)) (node (lf 14564384919) (lf 9372026971011221946454) (lf 14564384919) (lf 14564384919)) (node (lf 2056411) (lf 1130522267282505802) (lf 2056411) (lf 2056411))) (node (node (lf 101715631349911) (lf 981886979388424203) (lf 101715631349911) (lf 101715631349911)) (node (lf 12819325111) (lf 8265096202707324796972) (lf 12819325111) (lf 12819325111)) (node (lf 17114603735) (lf 134699302060040) (lf 17114603735) (lf 17114603735)) (node (lf 3227927) (lf 101164465848332) (lf 3227927) (lf 3227927))) (node (node (lf 10625473221738958618640) (lf 819738698689445912) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12027664488512300269574) (lf 981902372551442484) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 108203214782563847118798886) (lf 1130494776270176282) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195211) (lf 828755801064947750) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 909828290939273254) (lf 90117)) (node (lf 10805780625) (lf 1008889885857579032) (lf 10805780625) (lf 10805780625)) (node (lf 14430036163) (lf 1080981565829988404) (lf 14430036163) (lf 14430036163)) (node (lf 135805726941351) (lf 1130511268944838682) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 106507) (lf 3252619) (lf 106507) (lf 106507)) (node (lf 837765199746654370) (lf 954857684640038940) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16040714443) (lf 1026922976736215098) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 134701583564842) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 94561490010123) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 1008923970718318620) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577650887) (lf 8855473103149164445786) (lf 16577650887) (lf 16577650887)) (node (lf 2105589) (lf 138003205521488) (lf 2105589) (lf 2105589))) (node (node (lf 88520954912905) (lf 1144016568389681163) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819292319) (lf 8486466138791496826924) (lf 12819292319) (lf 12819292319)) (node (lf 17114554583) (lf 1130485979237498892) (lf 17114554583) (lf 17114554583)) (node (lf 3408153) (lf 828744804740546580) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597573) (lf 3178841) (lf 130854232637488) (lf 1597573)) (node (lf 12013887651) (lf 8265060162915189489688) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 1035953265466703924) (lf 1663051) (lf 1663051)) (node (lf 58830516477995) (lf 134700912476192) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112161729937549) (lf 3506559) (lf 112161729937549) (lf 112161729937549)) (node (lf 95119232770189) (lf 123151745187868) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 8855464088253328293964) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 16844980272) (lf 2056419) (lf 2056419))) (node (node (lf 954846693886673028) (lf 102258474123275) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651925158) (lf 1117015860944044060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900403601495457816) (lf 1080989262411546724) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 17249067249) (lf 666607518621007880) (lf 17249067249) (lf 17249067249))) (node (node (lf 50031738724379) (lf 1026938371845161046) (lf 50031738724379) (lf 50031738724379)) (node (lf 17181376672) (lf 1144008871808679980) (lf 17181376672) (lf 17181376672)) (node (lf 15101304993) (lf 1130534357749841932) (lf 15101304993) (lf 15101304993)) (node (lf 3162407) (lf 81370840170516) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3391845) (lf 118759604682840) (lf 4630683653)) (node (lf 1026915284114751620) (lf 8043744270026546003992) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119860593516738) (lf 837769593363054646) (lf 119860593516738) (lf 119860593516738)) (node (lf 69826572574799) (lf 1130514568150859812) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1695879) (lf 1035911486239457304) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 1116992771199516700) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 8486529211176512684116) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 16845832296) (lf 8523800663) (lf 8523800663))) (node (node (lf 118208171548823) (lf 7113965579) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959775259) (lf 1144050653250650140) (lf 3959775259) (lf 3959775259)) (node (lf 15101272217) (lf 1130480481410842632) (lf 15101272217) (lf 15101272217)) (node (lf 3350935) (lf 972852293282758664) (lf 3350935) (lf 3350935))) (node (node (lf 1946378261) (lf 1117019160485757030) (lf 1946378261) (lf 1946378261)) (node (lf 55530505150531) (lf 963872580610506804) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789603) (lf 137998642249748) (lf 15369789603) (lf 15369789603)) (node (lf 3309873) (lf 828750302432985110) (lf 3309873) (lf 3309873)))) (node (node (node (lf 581639) (lf 3506539) (lf 581639) (lf 581639)) (node (lf 12416491657) (lf 1026904285038542872) (lf 12416491657) (lf 12416491657)) (node (lf 130305886822541) (lf 9150666024534118629430) (lf 130305886822541) (lf 130305886822541)) (node (lf 9372026984762097385646) (lf 1130512369261789222) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 9731940489) (lf 123154362794012) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 1026932871938015260) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 9150593984532266614870) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2039929) (lf 1130534361507938372) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 1026920779659116598) (lf 18143619751945) (lf 18143619751945)) (node (lf 434221) (lf 9371765739143089799212) (lf 434221) (lf 434221)) (node (lf 14832853205) (lf 1103486371437723656) (lf 14832853205) (lf 14832853205)) (node (lf 3162383) (lf 8781316788803793485836) (lf 3162383) (lf 3162383))) (node (node (lf 10671579287) (lf 1143997876691763224) (lf 10671579287) (lf 10671579287)) (node (lf 15369609413) (lf 1117004865827602484) (lf 15369609413) (lf 15369609413)) (node (lf 9003074083391570215076) (lf 1130512368188047382) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195205) (lf 101165405372442) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155655) (lf 3244369) (lf 1071957877524906022) (lf 155655)) (node (lf 1008894837821472912) (lf 1080947480969248792) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15503909063) (lf 1026940568519524404) (lf 15503909063) (lf 15503909063)) (node (lf 1108016365720846502) (lf 1130522264061280282) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 102266259726498) (lf 1026915279751708700) (lf 102266259726498) (lf 102266259726498)) (node (lf 62128917192783) (lf 9371981919621785370682) (lf 62128917192783) (lf 62128917192783)) (node (lf 811059) (lf 134701583761450) (lf 811059) (lf 811059))) (node (node (lf 46732801122323) (lf 918828887084204043) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107957927) (lf 1117010363385823260) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 9150666044325327929434) (lf 1777753) (lf 1777753)) (node (lf 2007261) (lf 138004682096720) (lf 2007261) (lf 2007261))) (node (node (lf 119307280490633) (lf 112157300195339) (lf 119307280490633) (lf 119307280490633)) (node (lf 140200551866551) (lf 8855419034664868462636) (lf 140200551866551) (lf 140200551866551)) (node (lf 1144037465285902542) (lf 1103475376589717516) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3195163) (lf 720657307461222420) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3391835) (lf 891817192172601406) (lf 1335443)) (node (lf 55528894275619) (lf 8855355973274968883224) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979607107) (lf 1144039658134208564) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630361895557480490) (lf 1103512761327796256) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647185) (lf 119855827861515) (lf 647185) (lf 647185)) (node (lf 95119165653132) (lf 131948911951900) (lf 95119165653132) (lf 95119165653132)) (node (lf 5839151123) (lf 8265105231896812109908) (lf 5839151123) (lf 5839151123)) (node (lf 1859763) (lf 16845176880) (lf 1859763) (lf 1859763))) (node (node (lf 116558434312324) (lf 117656804573236) (lf 116558434312324) (lf 116558434312324)) (node (lf 9076653868811560468630) (lf 1080989262411497500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043093) (lf 9372026978707803340900) (lf 136903762043093) (lf 136903762043093)) (node (lf 17249018081) (lf 7010438362724686807048) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590957989897410068490) (lf 1117010364392734806) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 918834384642424884) (lf 5033746499) (lf 5033746499)) (node (lf 123709890961569) (lf 1103473178103300116) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309863) (lf 1071957876316946452) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3359079) (lf 8781560015069509140550) (lf 11074084997)) (node (lf 10847144912193109417990) (lf 963853890255241240) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 42336231399437) (lf 8855401025763917086774) (lf 42336231399437) (lf 42336231399437)) (node (lf 110620845065368920025317422) (lf 134701181108260) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 927837191354318982) (lf 94560953008135) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819226795) (lf 963872580610506780) (lf 12819226795) (lf 12819226795)) (node (lf 48933972254741) (lf 1035944469642133588) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 1130514569895690302) (lf 7986667575) (lf 7986667575))) (node (node (lf 6715326495144419672198) (lf 136348502523956) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911276715) (lf 954857684640104492) (lf 105015911276715) (lf 105015911276715)) (node (lf 50033349713947) (lf 1130488177992351752) (lf 50033349713947) (lf 50033349713947)) (node (lf 3383707) (lf 6051198665889813790732) (lf 3383707) (lf 3383707))) (node (node (lf 10477894764999764770828) (lf 83566373601304) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 55531042021381) (lf 1035930175722176564) (lf 55531042021381) (lf 55531042021381)) (node (lf 1876069) (lf 1103472078725873686) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 101165136478230) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1630343) (lf 3309935) (lf 1630343) (lf 1630343)) (node (lf 101166211170440) (lf 1035911484293300248) (lf 101166211170440) (lf 101166211170440)) (node (lf 1062970472097464460) (lf 8855355991966666555450) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856913457) (lf 1130522264866586662) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 125351036682251) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 1117004865827602460) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 9150611998930776129622) (lf 48934106488855) (lf 48934106488855)) (node (lf 206716307046488) (lf 1103500669249847366) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10330573015638421454868) (lf 1080963975187660854) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 69823216705591) (lf 8264979109117012951084) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832804045) (lf 1130512367248523272) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 738667311682322444) (lf 3293455) (lf 3293455))) (node (node (lf 1302679) (lf 7895981166252251250712) (lf 1302679) (lf 1302679)) (node (lf 15369543813) (lf 1008922871206674484) (lf 15369543813) (lf 15369543813)) (node (lf 61029942616103) (lf 1103500666028621846) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162439) (lf 101165808025632) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3375445) (lf 8781559997477323096102) (lf 548875)) (node (lf 2886000675) (lf 7822257240352062128152) (lf 2886000675) (lf 2886000675)) (node (lf 14564253833) (lf 1117012562409111604) (lf 14564253833) (lf 14564253833)) (node (lf 9076870067985174806694) (lf 1130494776672829472) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 1116987273641295900) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192721) (lf 9150666026733141884986) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056437) (lf 16845832240) (lf 2056437) (lf 2056437))) (node (node (lf 46732801155093) (lf 1008900880973791243) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107859607) (lf 119853881704476) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769431) (lf 9150612004428334268512) (lf 66526963769431) (lf 66526963769431)) (node (lf 210015244697710) (lf 134706147213416) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 119309428072601) (lf 963886877550231636) (lf 119309428072601) (lf 119309428072601)) (node (lf 12819308705) (lf 9371954890327439704108) (lf 12819308705) (lf 12819308705)) (node (lf 1144037465017401502) (lf 134702523580428) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 3440925) (lf 738671709728833556) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3318163) (lf 107764488405060) (lf 1089541)) (node (lf 10773348923200854310916) (lf 8043735262827291246616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410416455883) (lf 1144040757645852724) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676941) (lf 1130496975964553252) (lf 15906676941) (lf 15906676941))) (node (node (lf 647215) (lf 83571943833624) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 918834384642424860) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 8855401042256591503444) (lf 14295916739) (lf 14295916739)) (node (lf 2007269) (lf 134703329247300) (lf 2007269) (lf 2007269))) (node (node (lf 47832447049751) (lf 123154362794036) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639129) (lf 1080990361923141660) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 1144040757645885542) (lf 14564384921) (lf 14564384921)) (node (lf 2105569) (lf 828750301493461000) (lf 2105569) (lf 2105569))) (node (node (lf 102265185853586) (lf 1117012562409111563) (lf 102265185853586) (lf 102265185853586)) (node (lf 15235326147) (lf 1026920777309929524) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 1103486372243030036) (lf 7181475939) (lf 7181475939)) (node (lf 3244331) (lf 891794097059708948) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3178857) (lf 13221601413) (lf 13221601413)) (node (lf 12282355879) (lf 9371927857734559154200) (lf 12282355879) (lf 12282355879)) (node (lf 1495237412451287052) (lf 8486529194683838267446) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192058031) (lf 1130496976098770982) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288473613) (lf 3489890315) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 1035930175722176540) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522401300) (lf 1080980466318524500) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130743) (lf 138001460822078) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026205551422750854) (lf 837769590141796363) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1126004372998078634) (lf 1026915279751774252) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1558295504352788506) (lf 1103473177297993736) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260681) (lf 828743704692031500) (lf 3260681) (lf 3260681))) (node (node (lf 4228128799) (lf 954846689523630104) (lf 4228128799) (lf 4228128799)) (node (lf 11953940565911115702276) (lf 1144016568389681204) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1603338648727339044) (lf 1130496975025029142) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3522871) (lf 1071957876451164182) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1188959098322862084) (lf 3441009) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 58827831877675) (lf 1143997876692402200) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 8486457139288823463994) (lf 5436465227) (lf 5436465227)) (node (lf 1657386792662138928) (lf 1130534359494672422) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10134659219) (lf 7113768971) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 1008922871206674460) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713690646) (lf 9371981935014948159574) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1121531563521802424) (lf 1130534361642156102) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84122774184073) (lf 918836583665713163) (lf 84122774184073) (lf 84122774184073)) (node (lf 11732412989545260630046) (lf 9371783753541599313964) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 17114603739) (lf 137997836746760) (lf 17114603739) (lf 17114603739)) (node (lf 3227925) (lf 882806691430170636) (lf 3227925) (lf 3227925))) (node (node (lf 53328528777241) (lf 774702705905336344) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377182341) (lf 1080980466318344244) (lf 125908377182341) (lf 125908377182341)) (node (lf 65428391780391) (lf 1130534358420930582) (lf 65428391780391) (lf 65428391780391)) (node (lf 3293511) (lf 90166933192740) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 972870984980430890) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 8855274908481676066840) (lf 15235063971) (lf 15235063971)) (node (lf 13289160840) (lf 123152416636980) (lf 13289160840) (lf 13289160840)) (node (lf 66528037642341) (lf 1130507970812559392) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 112155286732828) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078771728) (lf 8855401037858544992332) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2056439) (lf 138001997414448) (lf 2056439) (lf 2056439))) (node (node (lf 83418980732527781374738436) (lf 1116987273641295883) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015642841239) (lf 1026943867054456860) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332377) (lf 9150666047623862812768) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114783935) (lf 666607514862911496) (lf 17114783935) (lf 17114783935))) (node (node (lf 7969822186296669536392) (lf 1035944471588290644) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12752191648) (lf 8855473077860397006892) (lf 12752191648) (lf 12752191648)) (node (lf 193520556769360) (lf 1130514566540247052) (lf 193520556769360) (lf 193520556769360)) (node (lf 3277089) (lf 8781397857995132813332) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630585349) (lf 3473761) (lf 111063023288394) (lf 4630585349)) (node (lf 11611185285) (lf 954846691000483864) (lf 11611185285) (lf 11611185285)) (node (lf 981897982156300482) (lf 1117024657037197364) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1957999) (lf 138001058660388) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 954846689523597323) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 1026920777309929500) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 8486511196778003169364) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 16443179088) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546408279848181766) (lf 126452897726516) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16711622809) (lf 136347495776284) (lf 16711622809) (lf 16711622809)) (node (lf 123709622493337) (lf 1117024657037197418) (lf 123709622493337) (lf 123709622493337)) (node (lf 3219847) (lf 7305658325498614562824) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236565) (lf 1144037459110920203) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 1116992771199516724) (lf 14161633475) (lf 14161633475)) (node (lf 7181459523) (lf 134700107169812) (lf 7181459523) (lf 7181459523)) (node (lf 3178801) (lf 81370840432660) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1105927) (lf 3359083) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 8855446045267516456984) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 9371981917422762115126) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144046262788341966) (lf 138001058676774) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 5435957257) (lf 116553869918219) (lf 5435957257) (lf 5435957257)) (node (lf 11216124826914795126800) (lf 1144016568389681180) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307415701) (lf 9372062998708729348180) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 1130514570298343492) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945346069) (lf 954863182198259723) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227823600260169882) (lf 1116987273641361452) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14698569883) (lf 134699301601288) (lf 14698569883) (lf 14698569883)) (node (lf 3195149) (lf 7453151215494289850380) (lf 3195149) (lf 3195149))) (node (node (lf 10805829787) (lf 1035911484024258584) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289283) (lf 1026932871938015284) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307497435301) (lf 138001058545686) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309887) (lf 82470352060438) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122437) (lf 3359091) (lf 1122437) (lf 1122437)) (node (lf 90068884532267570048622602) (lf 94561490010140) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 981886980462428218) (lf 7449731147) (lf 7449731147)) (node (lf 16175186156) (lf 1130507971483648042) (lf 16175186156) (lf 16175186156))) (node (node (lf 10403111059) (lf 136348502523932) (lf 10403111059) (lf 10403111059)) (node (lf 3557072917) (lf 1080980466318344220) (lf 3557072917) (lf 3557072917)) (node (lf 119311441649815) (lf 9372062999808240975958) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056379) (lf 134703731245130) (lf 2056379) (lf 2056379))) (node (node (lf 119307817394327) (lf 1026922976333217803) (lf 119307817394327) (lf 119307817394327)) (node (lf 12819325103) (lf 8486457131592242069548) (lf 12819325103) (lf 12819325103)) (node (lf 15101255839) (lf 1103512759717183496) (lf 15101255839) (lf 15101255839)) (node (lf 3277079) (lf 909804097522712588) (lf 3277079) (lf 3277079))) (node (node (lf 87046200935750735069642768) (lf 837753097467363352) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12027736546106338197510) (lf 1008923970718318644) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526599) (lf 1130496975293464602) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244363) (lf 101166210220070) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 101166210482214) (lf 155653)) (node (lf 123705863905425) (lf 1026904284635496472) (lf 123705863905425) (lf 123705863905425)) (node (lf 15503777987) (lf 1117010363385823284) (lf 15503777987) (lf 15503777987)) (node (lf 131407143297191) (lf 1130512368456482842) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 221195) (lf 3375481) (lf 221195) (lf 221195)) (node (lf 95669055742114) (lf 963864884028997660) (lf 95669055742114) (lf 95669055742114)) (node (lf 1695943) (lf 9371972912422530613306) (lf 1695943) (lf 1695943)) (node (lf 974931) (lf 138000118448170) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 819749699241558060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 1026938369496236060) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430036119) (lf 9371981937213971415130) (lf 14430036119) (lf 14430036119)) (node (lf 2105581) (lf 16442523728) (lf 2105581) (lf 2105581))) (node (node (lf 101715631349909) (lf 954875276826345483) (lf 101715631349909) (lf 101715631349909)) (node (lf 17114325175) (lf 9150548925446248644652) (lf 17114325175) (lf 17114325175)) (node (lf 14698602655) (lf 1130488178260787212) (lf 14698602655) (lf 14698602655)) (node (lf 3490073) (lf 7010438369321756573716) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1204359) (lf 3227993) (lf 108858631045168) (lf 1204359)) (node (lf 15235113123) (lf 8412634115505134338072) (lf 15235113123) (lf 15235113123)) (node (lf 58829040083011) (lf 125351439925300) (lf 58829040083011) (lf 58829040083011)) (node (lf 1630363545429098570) (lf 1103500666699710496) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112161729912964) (lf 9060122635) (lf 112161729912964) (lf 112161729912964)) (node (lf 130303739125925) (lf 125351036878876) (lf 130303739125925) (lf 130303739125925)) (node (lf 5704933395) (lf 9150611993433217990732) (lf 5704933395) (lf 5704933395)) (node (lf 2056403) (lf 134704670638128) (lf 2056403) (lf 2056403))) (node (node (lf 116558434312338) (lf 112155286732811) (lf 116558434312338) (lf 116558434312338)) (node (lf 9076653869361651925142) (lf 1144037459110920220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900407449987481624) (lf 1117018059967381604) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 17249067233) (lf 5903633718300100444168) (lf 17249067233) (lf 17249067233))) (node (node (lf 50031738740763) (lf 1026938369496236043) (lf 50031738740763) (lf 50031738740763)) (node (lf 1597507) (lf 9150666019036560490540) (lf 1597507) (lf 1597507)) (node (lf 17248821465) (lf 1103464382010146836) (lf 17248821465) (lf 17248821465)) (node (lf 3211559) (lf 101165002522644) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3424613) (lf 1071975470918910040) (lf 4630814725)) (node (lf 1368103) (lf 8265105198911463276568) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 8412679167994082541622) (lf 1679437) (lf 1679437)) (node (lf 69826572574767) (lf 134701180911652) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1433759) (lf 1080947482513244184) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 1144014369366392860) (lf 7449468967) (lf 7449468967)) (node (lf 48933972369477) (lf 8855464092651374805076) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523800631) (lf 134706147819630) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782161559) (lf 131948911951879) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638576050203) (lf 819749693805723692) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711884953) (lf 1103463281693196296) (lf 16711884953) (lf 16711884953)) (node (lf 3482023) (lf 5534689831825006821388) (lf 3482023) (lf 3482023))) (node (node (lf 18143888187405) (lf 139647037456490) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021443) (lf 981886979388424244) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007363) (lf 1103512760522489876) (lf 15504007363) (lf 15504007363)) (node (lf 3326257) (lf 7969714098252183502870) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1122439) (lf 3162479) (lf 1122439) (lf 1122439)) (node (lf 101166211170440) (lf 8855464059666025971736) (lf 101166211170440) (lf 101166211170440)) (node (lf 1062970472097464516) (lf 9372026953419035902006) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1144045712428351662) (lf 1130514568285077542) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10805715085) (lf 123151744991243) (lf 10805715085) (lf 10805715085)) (node (lf 3691421747) (lf 1035940071326973980) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 8486529212276024311894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693419988264484952) (lf 1130514570432561222) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 48930482233365) (lf 1026920777309929483) (lf 48930482233365) (lf 48930482233365)) (node (lf 434205) (lf 7527109346167288709164) (lf 434205) (lf 434205)) (node (lf 14832853197) (lf 1130507969201946632) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 675616916899020812) (lf 3211535) (lf 3211535))) (node (node (lf 12819095707) (lf 774702702281457688) (lf 12819095707) (lf 12819095707)) (node (lf 13758931077) (lf 1144026463994478644) (lf 13758931077) (lf 13758931077)) (node (lf 1099008066820014244) (lf 1130514567211335702) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3227973) (lf 828753601639006240) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286727) (lf 3260753) (lf 7453376409769309945894) (lf 286727)) (node (lf 1335331) (lf 1116976278525083672) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 1035947767908483124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071983720075411622) (lf 137999044902938) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 42334217805837) (lf 3473785) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 1035922479140667420) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 1080966172667363386) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 138000118644778) (lf 679987) (lf 679987))) (node (node (lf 29139004497941) (lf 954857684640038923) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957911) (lf 1144031961552699420) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348821) (lf 9372026973210245202010) (lf 53332287348821) (lf 53332287348821)) (node (lf 1941725) (lf 134704670769240) (lf 1941725) (lf 1941725))) (node (node (lf 119309428007061) (lf 1080976068271767563) (lf 119309428007061) (lf 119309428007061)) (node (lf 140200551866543) (lf 9150566939844758159404) (lf 140200551866543) (lf 140200551866543)) (node (lf 1008926177661403294) (lf 1130496974353940492) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3244315) (lf 828750302298767380) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3440987) (lf 1071961177267748926) (lf 1597587)) (node (lf 55528894341157) (lf 9150503878454858579992) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 126450951569460) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177957) (lf 1130534359092019232) (lf 16175177957) (lf 16175177957))) (node (node (lf 647179) (lf 83564762955787) (lf 647179) (lf 647179)) (node (lf 129753983303844) (lf 136347495333916) (lf 129753983303844) (lf 129753983303844)) (node (lf 6107586579) (lf 8412679184486756958292) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 134706147213360) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 117653515960331) (lf 1237015) (lf 1237015)) (node (lf 1515703) (lf 1117018059967332380) (lf 1515703) (lf 1515703)) (node (lf 119311441764505) (lf 9372063007504822370404) (lf 119311441764505) (lf 119311441764505)) (node (lf 2105593) (lf 675614716265152520) (lf 2105593) (lf 2105593))) (node (node (lf 102815008776339) (lf 1117010363385823243) (lf 102815008776339) (lf 102815008776339)) (node (lf 13356277955) (lf 954863182198259764) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214430691488) (lf 134700106907668) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3326247) (lf 7969849205141493235732) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3408231) (lf 972888577166475338) (lf 13221568645)) (node (lf 11745419427) (lf 8855401009271242670104) (lf 11745419427) (lf 11745419427)) (node (lf 44535388872717) (lf 9150548930943806783542) (lf 44535388872717) (lf 44535388872717)) (node (lf 110621361578709332299202606) (lf 137999715991588) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1187857) (lf 94567060045852) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 981886979388424220) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522516036) (lf 8855473099850629562452) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114800375) (lf 138001460625470) (lf 17114800375) (lf 17114800375))) (node (node (lf 7895918115861830975622) (lf 136347495333899) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015911276699) (lf 963864884029063212) (lf 105015911276699) (lf 105015911276699)) (node (lf 190221619183690) (lf 1130491476527284232) (lf 190221619183690) (lf 190221619183690)) (node (lf 3178761) (lf 6124985642184786214924) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 819738698689249304) (lf 1302559) (lf 1302559)) (node (lf 11953868503918561476612) (lf 102261695397940) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 55531981545509) (lf 1130493676490096662) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359031) (lf 101165136740374) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (node (lf 12349390984) (lf 8855473066865280729112) (lf 12349390984) (lf 12349390984)) (node (lf 8707854107422429315212) (lf 9371864826031473524794) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856716849) (lf 134701315325990) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1543675923) (lf 126452897726492) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 1144026463994478620) (lf 12550856883) (lf 12550856883)) (node (lf 12618104419557713788998) (lf 9371972927815693402198) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1153058410315284696) (lf 134703462809670) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10330573011789929414664) (lf 1080963973643681803) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216705567) (lf 837764095804915756) (lf 69823216705567) (lf 69823216705567)) (node (lf 1008927827197329612) (lf 1103492968507588616) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3326223) (lf 828753600296828940) (lf 3326223) (lf 3326223))) (node (node (lf 1564831) (lf 8043555118842196099096) (lf 1564831) (lf 1564831)) (node (lf 125908377247941) (lf 1026937269984591924) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273252903) (lf 134700241584150) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211591) (lf 972865487422292000) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3391829) (lf 93465468076074) (lf 286739)) (node (lf 11208532131) (lf 7896044216647034552344) (lf 11208532131) (lf 11208532131)) (node (lf 14564237449) (lf 1144034160575987764) (lf 14564237449) (lf 14564237449)) (node (lf 62129454243941) (lf 1130496975696117792) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000834017453136398098442) (lf 3219847) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3020251173) (lf 1144008871808172060) (lf 3020251173) (lf 3020251173)) (node (lf 12396644407632502292496) (lf 9372026955618059157562) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007267) (lf 138001460478000) (lf 2007267) (lf 2007267))) (node (node (lf 46732801187861) (lf 1026915279751708683) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 1080983764853276700) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348761) (lf 9371972933313251541088) (lf 53332287348761) (lf 53332287348761)) (node (lf 1720444884563640382) (lf 5460866824533992112136) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 119309428007049) (lf 963886874261880843) (lf 119309428007049) (lf 119309428007049)) (node (lf 17248542905) (lf 9150611975841031946284) (lf 17248542905) (lf 17248542905)) (node (lf 1144034166482518174) (lf 138001058463756) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3178785) (lf 828753600833699860) (lf 3178785) (lf 3178785)))) (node (node (node (lf 872488965) (lf 3375457) (lf 108864000032838) (lf 872488965)) (node (lf 11611185315) (lf 8265096191712208519192) (lf 11611185315) (lf 11611185315)) (node (lf 120410282221763) (lf 131948912394292) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 134701180649508) (lf 15906676909) (lf 15906676909))) (node (node (lf 81605370723245044590002182) (lf 819738704125280280) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 954863182198259740) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 9150548947436481200212) (lf 14295916691) (lf 14295916691)) (node (lf 2007253) (lf 134703463465030) (lf 2007253) (lf 2007253))) (node (node (lf 84022336846697872777953286) (lf 123151745187851) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1515673) (lf 1117019159478976540) (lf 1515673) (lf 1515673)) (node (lf 136903762043033) (lf 9150666050922397696102) (lf 136903762043033) (lf 136903762043033)) (node (lf 3162371) (lf 7969714090555602108424) (lf 3162371) (lf 3162371))) (node (node (lf 119857371898002) (lf 1026943867054456843) (lf 119857371898002) (lf 119857371898002)) (node (lf 13624729795) (lf 1035927976698888244) (lf 13624729795) (lf 13624729795)) (node (lf 6778806307) (lf 1103489670777962516) (lf 6778806307) (lf 6778806307)) (node (lf 3309867) (lf 909808493958610964) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074183301) (lf 3228009) (lf 11074183301) (lf 11074183301)) (node (lf 15503581351) (lf 8412724187497681911832) (lf 15503581351) (lf 15503581351)) (node (lf 1495239061920055308) (lf 8855464076158700388406) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 140203907735759) (lf 134701314867238) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5435957261) (lf 100059182235659) (lf 5435957261) (lf 5435957261)) (node (lf 62125695672337) (lf 102261695397916) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307530389) (lf 1144030862041235540) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114783975) (lf 1130534361105285182) (lf 17114783975) (lf 17114783975))) (node (node (lf 1253401) (lf 918834388602028086) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078618) (lf 1035922479140732972) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1558295504352788506) (lf 1130494775062216712) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 7010429357724455305228) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 963853888912588824) (lf 2080595991) (lf 2080595991)) (node (lf 13758931139) (lf 954875276826345524) (lf 13758931139) (lf 13758931139)) (node (lf 1603336999258325028) (lf 134700241125398) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391803) (lf 7969849206241004863510) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188963496369373188) (lf 3457393) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 58827831894059) (lf 9150666008041444212760) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 8855392020763685584954) (lf 5436465223) (lf 5436465223)) (node (lf 1657386792259289136) (lf 134701583302698) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10403094675) (lf 131948911755271) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 1026937269984591900) (lf 12550824083) (lf 12550824083)) (node (lf 14564384967) (lf 1144031961552863318) (lf 14564384967) (lf 14564384967)) (node (lf 1153058410180837560) (lf 134703731048522) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 101715094462613) (lf 954865381221548043) (lf 101715094462613) (lf 101715094462613)) (node (lf 11732696719070832476190) (lf 9371864818334892130348) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101288607) (lf 1103500665089097736) (lf 15101288607) (lf 15101288607)) (node (lf 3277077) (lf 909828289194442764) (lf 3277077) (lf 3277077))) (node (node (lf 53328528777233) (lf 9150359763266782461976) (lf 53328528777233) (lf 53328528777233)) (node (lf 8412670172895966150788) (lf 1117009263874179124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808136231) (lf 1130491477735243802) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 101166076461092) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 12348686384) (lf 1106053)) (node (lf 11476983971) (lf 9371783742546483036184) (lf 11476983971) (lf 11476983971)) (node (lf 118760544960648) (lf 1080987063388209204) (lf 118760544960648) (lf 118760544960648)) (node (lf 1621357445551800420) (lf 1103489671583268896) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 94567664820356) (lf 3408255) (lf 94567664820356) (lf 94567664820356)) (node (lf 3288702989) (lf 116553870114844) (lf 3288702989) (lf 3288702989)) (node (lf 12396716473473078755344) (lf 9371909871923351961676) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2023651) (lf 134703730999344) (lf 2023651) (lf 2023651))) (node (node (lf 117108257235091) (lf 1144008871808172043) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642742935) (lf 1035951066443415580) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865689) (lf 9372063005305799114848) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114718399) (lf 828743704423596040) (lf 17114718399) (lf 17114718399))) (node (node (lf 7969822190145161576584) (lf 1117009264881107028) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17181425848) (lf 9150620983040286703660) (lf 17181425848) (lf 17181425848)) (node (lf 193520556769312) (lf 134699570298892) (lf 193520556769312) (lf 193520556769312)) (node (lf 3326241) (lf 828755799856988180) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 118759604551760) (lf 1409392645)) (node (lf 15369347237) (lf 8855392002071987912728) (lf 15369347237) (lf 15369347237)) (node (lf 113263389532354) (lf 1144046255204073524) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129856929895) (lf 1130507971080994852) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695889) (lf 1008889885857349643) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 1035927976698888220) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 8855446078252865290324) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 16845832272) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279781031942) (lf 126450682724363) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 139646433312796) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 1144050653250650218) (lf 16711885013) (lf 16711885013)) (node (lf 3227907) (lf 972878683709308936) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 1080989262411497479) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 1144014369366392884) (lf 15235375299) (lf 15235375299)) (node (lf 7181459491) (lf 137998642053140) (lf 7181459491) (lf 7181459491)) (node (lf 3211569) (lf 1071938082557263892) (lf 3211569) (lf 3211569)))) (node (node (node (lf 73735) (lf 3391851) (lf 73735) (lf 73735)) (node (lf 12416508069) (lf 9150593950447406153752) (lf 12416508069) (lf 12416508069)) (node (lf 121509793849485) (lf 1080963973644107830) (lf 121509793849485) (lf 121509793849485)) (node (lf 1144046262788341934) (lf 1103486373450989606) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3288604689) (lf 117656804573212) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795126800) (lf 954875276826345500) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510330671253) (lf 8412724221582542372950) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 138001863278660) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768329) (lf 963870381587218443) (lf 18143619768329) (lf 18143619768329)) (node (lf 483381) (lf 1144008871808237612) (lf 483381) (lf 483381)) (node (lf 14698504347) (lf 137997836484616) (lf 14698504347) (lf 14698504347)) (node (lf 3244301) (lf 666609716033650700) (lf 3244301) (lf 3244301))) (node (node (lf 10805829783) (lf 83569997479960) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311491) (lf 1035940071326974004) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099008066820260036) (lf 1130507970141470742) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3350935) (lf 972859989864153110) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10268844169) (lf 3391859) (lf 10268844169) (lf 10268844169)) (node (lf 90068884532267569981440010) (lf 819749693805658140) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 8855419042361449857082) (lf 7449731143) (lf 7449731143)) (node (lf 140753663541484) (lf 1130511270018580522) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12013723795) (lf 136347495137291) (lf 12013723795) (lf 12013723795)) (node (lf 1387137825643986964) (lf 1117009263874179100) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134471) (lf 8855464095949909688410) (lf 14430134471) (lf 14430134471)) (node (lf 2105595) (lf 138002266128458) (lf 2105595) (lf 2105595))) (node (node (lf 101715094462601) (lf 102263641948218) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819325087) (lf 9150539918246993887276) (lf 12819325087) (lf 12819325087)) (node (lf 17114603727) (lf 1130534357481406472) (lf 17114603727) (lf 17114603727)) (node (lf 3293463) (lf 972854492306014220) (lf 3293463) (lf 3293463))) (node (node (lf 10625756950164884619280) (lf 918817891967991832) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027736550504384708614) (lf 1026938369496236084) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407143526567) (lf 137999044444186) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342667) (lf 855785095410728998) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 972878685722574886) (lf 286725)) (node (lf 15100813465) (lf 1035911484024455192) (lf 15100813465) (lf 15100813465)) (node (lf 14430101703) (lf 1144031961552699444) (lf 14430101703) (lf 14430101703)) (node (lf 135805189808295) (lf 1130514567479771162) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 352267) (lf 3408249) (lf 352267) (lf 352267)) (node (lf 102266259734699) (lf 981879282806915100) (lf 102266259734699) (lf 102266259734699)) (node (lf 16040714439) (lf 1035930175990972474) (lf 16040714439) (lf 16040714439)) (node (lf 974899) (lf 1103500667370799146) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 819749693805658123) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 117654858416156) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577650839) (lf 1080983764853407834) (lf 16577650839) (lf 16577650839)) (node (lf 2105565) (lf 16845176912) (lf 2105565) (lf 2105565))) (node (node (lf 119307817394325) (lf 963882476215304203) (lf 119307817394325) (lf 119307817394325)) (node (lf 17114325167) (lf 9371909854331165917228) (lf 17114325167) (lf 17114325167)) (node (lf 17114521807) (lf 1103472078054785036) (lf 17114521807) (lf 17114521807)) (node (lf 3522841) (lf 7969669061156398088212) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335431) (lf 3277145) (lf 6979977264) (lf 1335431)) (node (lf 8338730055520019054755) (lf 8486421091800106762264) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 1080989262411497524) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098538) (lf 134700912672800) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 139271) (lf 102263641554955) (lf 139271) (lf 139271)) (node (lf 130303739125901) (lf 126450682724380) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107619411) (lf 9371972922318135263308) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 138003205521456) (lf 2056371) (lf 2056371))) (node (node (lf 954846693886673028) (lf 116557292929076) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076626847213796245654) (lf 1035953265466703900) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509781) (lf 1144039658134257764) (lf 123709622509781) (lf 123709622509781)) (node (lf 2105599) (lf 675614714117668872) (lf 2105599) (lf 2105599))) (node (node (lf 85231410240267290920763402) (lf 1035945571099918422) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 9372026947921477763116) (lf 4765294659) (lf 4765294659)) (node (lf 15101272225) (lf 1103469879568367636) (lf 15101272225) (lf 15101272225)) (node (lf 3227943) (lf 972878684514615316) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3457381) (lf 130854232637544) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 8412679151501408124952) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921925) (lf 8486466144289054965814) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324327) (lf 137999715794980) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695903) (lf 1116976279532273688) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 918836583665713180) (lf 7449600047) (lf 7449600047)) (node (lf 48933972369429) (lf 9150611997831264501844) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798679) (lf 138004682702958) (lf 7986798679) (lf 7986798679))) (node (node (lf 118208171532435) (lf 131950455947316) (lf 118208171532435) (lf 118208171532435)) (node (lf 32439015923739) (lf 837764092583641132) (lf 32439015923739) (lf 32439015923739)) (node (lf 9150593986187843240088) (lf 1103464381204840456) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3514795) (lf 5682263784414951669772) (lf 3514795) (lf 3514795))) (node (node (lf 2214830101) (lf 1117024657037197319) (lf 2214830101) (lf 2214830101)) (node (lf 55531042086981) (lf 1008908577555300404) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 1130488178931875862) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 828753600967917590) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1237127) (lf 3244399) (lf 1237127) (lf 1237127)) (node (lf 12349391012) (lf 9150611964845915668504) (lf 12349391012) (lf 12349391012)) (node (lf 990904631520952460) (lf 9372062982216054931510) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 134701315129382) (lf 1974385) (lf 1974385))) (node (node (lf 10805715081) (lf 125351036682247) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 112157300195356) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834291348) (lf 1026938369899003990) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 206716307161192) (lf 134703462613062) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 48929945329673) (lf 100064618692662) (lf 48929945329673) (lf 48929945329673)) (node (lf 368669) (lf 7822257251347178405932) (lf 368669) (lf 368669)) (node (lf 15101305045) (lf 1103489669972656136) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 7969687071156861091852) (lf 3244303) (lf 3244303))) (node (node (lf 1302683) (lf 7527046284777389129752) (lf 1302683) (lf 1302683)) (node (lf 15369674949) (lf 963886874261880884) (lf 15369674949) (lf 15369674949)) (node (lf 1892455) (lf 134700241387542) (lf 1892455) (lf 1892455)) (node (lf 3260741) (lf 7305658338692754096160) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155659) (lf 3293521) (lf 7969885243834116915238) (lf 155659)) (node (lf 2617548835) (lf 1143997876691959832) (lf 2617548835) (lf 2617548835)) (node (lf 14564253893) (lf 119853881704500) (lf 14564253893) (lf 14564253893)) (node (lf 1108012517094375590) (lf 1130534358689366042) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 80999653353768227677749252) (lf 3506553) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 94565113888796) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395921) (lf 1116994970223198266) (lf 53331750395921) (lf 53331750395921)) (node (lf 1666396739890462770) (lf 1130534359763107882) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46731190542357) (lf 963864884028997643) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015777091751) (lf 1026940568519524380) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882133) (lf 1026943867457142880) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058959936815324) (lf 1103512765085892696) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 101715631349897) (lf 1117004865827602443) (lf 101715631349897) (lf 101715631349897)) (node (lf 140200551833775) (lf 9371927868729675431980) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144037465285902494) (lf 134699570036748) (lf 1144037465285902494) (lf 1144037465285902494)) (node (lf 3277083) (lf 7969714097152671875092) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3473755) (lf 909834889216999492) (lf 1597603)) (node (lf 55528894275589) (lf 9371864807339775852568) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291179273090748661770) (lf 1080990361923141684) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177933) (lf 1130494776941264932) (lf 16175177933) (lf 16175177933))) (node (node (lf 385055) (lf 774702707851493400) (lf 385055) (lf 385055)) (node (lf 129753983303820) (lf 139646432870428) (lf 129753983303820) (lf 129753983303820)) (node (lf 14430150867) (lf 8486466160781729382484) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 138004682096688) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 47830836387863) (lf 119855827861556) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639129) (lf 1144039658134208540) (lf 12416639129) (lf 12416639129)) (node (lf 15101272279) (lf 1080990361923174502) (lf 15101272279) (lf 15101272279)) (node (lf 17248952545) (lf 7969669054559328321544) (lf 17248952545) (lf 17248952545))) (node (node (lf 120409073901723) (lf 1008926169741606923) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624713411) (lf 963870381587218484) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 134702523645972) (lf 1859683) (lf 1859683)) (node (lf 3162411) (lf 7453367392674450538516) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3424615) (lf 8781623067663315697738) (lf 10000375941)) (node (lf 12282290339) (lf 9150548914451132366872) (lf 12282290339) (lf 12282290339)) (node (lf 1495239061920104516) (lf 9371909859828724056118) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 140203907735783) (lf 1103512761596231716) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1140957193) (lf 94560953008139) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 1008908577555300380) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522515988) (lf 9150621005030519259220) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130791) (lf 1130522266477199422) (lf 16712130791) (lf 16712130791))) (node (node (lf 7896026202252887867526) (lf 139647037456436) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015911211163) (lf 981879282806980652) (lf 105015911211163) (lf 105015911211163)) (node (lf 190221619183642) (lf 1103472077786349576) (lf 190221619183642) (lf 190221619183642)) (node (lf 3211529) (lf 6272559594774731063308) (lf 3211529) (lf 3211529))) (node (node (lf 2214846491) (lf 837753097467166744) (lf 2214846491) (lf 2214846491)) (node (lf 11953940561512599404548) (lf 1080966172666970164) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 57731139018789) (lf 1103473178237517846) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408183) (lf 972878684648833046) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12349374600) (lf 9150620972045170425880) (lf 12349374600) (lf 12349374600)) (node (lf 1062970472097415308) (lf 7896161328929044070458) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129454063665) (lf 137999850209318) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812111379) (lf 126450682527755) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 963886874261880860) (lf 12282388643) (lf 12282388643)) (node (lf 12618104419557713788950) (lf 8855473100950141190230) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1153058410315284664) (lf 138001997692998) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10330573015638421438472) (lf 1116992772206690358) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 69823216672815) (lf 8855274919476792344620) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101288663) (lf 1130514566271811592) (lf 15101288663) (lf 15101288663)) (node (lf 3178773) (lf 765688909446594572) (lf 3178773) (lf 3178773))) (node (node (lf 1318945) (lf 8264916047727113371672) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 1035944469373550644) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808365639) (lf 137998776467478) (lf 61029808365639) (lf 61029808365639)) (node (lf 3227975) (lf 828753601907441700) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3424597) (lf 101166479114282) (lf 548883)) (node (lf 11476967587) (lf 8486340027006813945880) (lf 11476967587) (lf 11476967587)) (node (lf 14497136836) (lf 1026943867054456884) (lf 14497136836) (lf 14497136836)) (node (lf 66527500755045) (lf 137999447097376) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 95117487743109) (lf 3416479) (lf 95117487743109) (lf 95117487743109)) (node (lf 24741897609229) (lf 100059182432284) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716465226540220432) (lf 8855392030659290234956) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007251) (lf 134703328297008) (lf 2007251) (lf 2007251))) (node (node (lf 46732801122309) (lf 94565113888779) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802102669463) (lf 1117012562409111580) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882073) (lf 8855473106447699329120) (lf 66526426882073) (lf 66526426882073)) (node (lf 210015244697662) (lf 5534689829625983565832) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 6789122479188201341064) (lf 1008922873824018516) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17248542881) (lf 9371972904725949218860) (lf 17248542881) (lf 17248542881)) (node (lf 1843297) (lf 1130507969470382092) (lf 1843297) (lf 1843297)) (node (lf 3211553) (lf 7305658332095684329492) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1071965575314260038) (lf 1409359877)) (node (lf 15369281699) (lf 8412670144302153367576) (lf 15369281699) (lf 15369281699)) (node (lf 120410416439491) (lf 136347495776308) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906480301) (lf 137999715532836) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187975) (lf 918817891967762443) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 963870381587218460) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 9371909876321398472788) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 138001998348358) (lf 2023543) (lf 2023543))) (node (node (lf 84023517438318590189256710) (lf 125353386082356) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 2039993) (lf 1144040757645852700) (lf 2039993) (lf 2039993)) (node (lf 15101272277) (lf 9372026979807314968678) (lf 15101272277) (lf 15101272277)) (node (lf 3187075) (lf 720650714149552136) (lf 3187075) (lf 3187075))) (node (node (lf 119859250970779) (lf 1117015861950873696) (lf 119859250970779) (lf 119859250970779)) (node (lf 14161600707) (lf 100062672109620) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 1103490770289606676) (lf 7181492323) (lf 7181492323)) (node (lf 3375405) (lf 909808495569223700) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 13221666949) (lf 13221666949)) (node (lf 15503646887) (lf 8486511163792654336024) (lf 15503646887) (lf 15503646887)) (node (lf 121509793849541) (lf 1035927976967716918) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203907735727) (lf 137999849750566) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2214731785) (lf 102258473926667) (lf 2214731785) (lf 2214731785)) (node (lf 1369121227842879504) (lf 1080966172666970140) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 117112149942421) (lf 9150666041026793046100) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783959) (lf 1103490773510832196) (lf 17114783959) (lf 17114783959))) (node (node (lf 18143619768341) (lf 918834384642424843) (lf 18143619768341) (lf 18143619768341)) (node (lf 1126004372998013082) (lf 94565113954348) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832853195) (lf 1103475376321282056) (lf 14832853195) (lf 14832853195)) (node (lf 3326217) (lf 7231790286609372577804) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 1008889885857382424) (lf 4228112411) (lf 4228112411)) (node (lf 14295802051) (lf 963882476215304244) (lf 14295802051) (lf 14295802051)) (node (lf 1603338648727093284) (lf 137998776008726) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3244351) (lf 882787997316579350) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1188963496839159814) (lf 3482023) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 90067113590792198824411146) (lf 9372026936926361485336) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 9371900854828492554298) (lf 7449747535) (lf 7449747535)) (node (lf 140753663541484) (lf 138000118186026) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12013707411) (lf 131950455947292) (lf 12013707411) (lf 12013707411)) (node (lf 837769598262853778) (lf 1035944469373550620) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16577667287) (lf 9150666042126304673878) (lf 16577667287) (lf 16577667287)) (node (lf 2089211) (lf 138002265931850) (lf 2089211) (lf 2089211))) (node (node (lf 88520954929289) (lf 981886982408585274) (lf 88520954929289) (lf 88520954929289)) (node (lf 11732696719070564040734) (lf 7896161321232462676012) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101255887) (lf 1130522262853320712) (lf 15101255887) (lf 15101255887)) (node (lf 3162391) (lf 101164465651724) (lf 3162391) (lf 3162391))) (node (node (lf 53328528744465) (lf 9371720692151699734552) (lf 53328528744465) (lf 53328528744465)) (node (lf 1630279) (lf 1144030862041055284) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 1130493676758532122) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162443) (lf 972867686445547556) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 118759604551728) (lf 1204357)) (node (lf 12013854883) (lf 7822338305145354944536) (lf 12013854883) (lf 12013854883)) (node (lf 14497136776) (lf 1117015860944044084) (lf 14497136776) (lf 14497136776)) (node (lf 1621361844068098150) (lf 1103490771094913056) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 112159850864772) (lf 3441023) (lf 112159850864772) (lf 112159850864772)) (node (lf 3020201997) (lf 117653515960348) (lf 3020201997) (lf 3020201997)) (node (lf 1728595) (lf 8412724216084984234060) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 138002265882672) (lf 2023635) (lf 2023635))) (node (node (lf 117108257235077) (lf 100064618266676) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505322663) (lf 123152416636956) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769369) (lf 8855473108646722584676) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445881521099734106302) (lf 7010429355525432049672) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7969822190145161560200) (lf 1008923973335646294) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 140750240546976) (lf 9371981911925203976236) (lf 140750240546976) (lf 140750240546976)) (node (lf 193520556703776) (lf 137998105182220) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195173) (lf 101165002260500) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 12348883024) (lf 2483134469)) (node (lf 15369281669) (lf 9150539907251877609496) (lf 15369281669) (lf 15369281669)) (node (lf 119860593524939) (lf 1144050653250650164) (lf 119860593524939) (lf 119860593524939)) (node (lf 69826572574827) (lf 1103490771363348516) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1302663) (lf 1026904286984699928) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 100062672109596) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 9150593983432754987092) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 134704671424600) (lf 8121147447) (lf 8121147447))) (node (node (lf 100615582834835) (lf 7113965575) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228341803) (lf 1117024657037197340) (lf 4228341803) (lf 4228341803)) (node (lf 14564368537) (lf 9372063014101892137072) (lf 14564368537) (lf 14564368537)) (node (lf 3252619) (lf 101164197412872) (lf 3252619) (lf 3252619))) (node (node (lf 2214830107) (lf 1144039658134208523) (lf 2214830107) (lf 2214830107)) (node (lf 8338874188302428700867) (lf 918836583665713204) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 1103500665894404116) (lf 15504023779) (lf 15504023779)) (node (lf 3244337) (lf 972858890352525332) (lf 3244337) (lf 3244337)))) (node (node (node (lf 188423) (lf 3441003) (lf 188423) (lf 188423)) (node (lf 11208532105) (lf 9371954879332323426328) (lf 11208532105) (lf 11208532105)) (node (lf 130305886871693) (lf 1116992771199942710) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080995317645164718) (lf 1130507971215212582) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5436088337) (lf 117653515763723) (lf 5436088337) (lf 5436088337)) (node (lf 1369155862660497424) (lf 963882476215304220) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9003002018649834406084) (lf 1008923971389489238) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577650871) (lf 1103500669115629636) (lf 16577650871) (lf 16577650871))) (node (node (lf 48930482233367) (lf 981884780365135883) (lf 48930482233367) (lf 48930482233367)) (node (lf 483373) (lf 7896026213243641315372) (lf 483373) (lf 483373)) (node (lf 9224362949183415074970) (lf 134702523547656) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260685) (lf 7969660049559096819724) (lf 3260685) (lf 3260685))) (node (node (lf 12819112095) (lf 1080947480969052184) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 112157300195380) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099008066820260004) (lf 1103489670912180246) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3547567) (lf 7969714100451206758426) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187977) (lf 3424627) (lf 1187977) (lf 1187977)) (node (lf 102816082665643) (lf 837764092583575580) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198023) (lf 9371927876426256826426) (lf 13893198023) (lf 13893198023)) (node (lf 17181843694) (lf 1130512369530224682) (lf 17181843694) (lf 17181843694))) (node (node (lf 14161207443) (lf 139646432673799) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 1144030862041055260) (lf 1499191) (lf 1499191)) (node (lf 14430134423) (lf 9150612001129799385178) (lf 14430134423) (lf 14430134423)) (node (lf 2056429) (lf 1130534361910591562) (lf 2056429) (lf 2056429))) (node (node (lf 119307280507017) (lf 102261695397899) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325179) (lf 9371900847131911159852) (lf 17114325179) (lf 17114325179)) (node (lf 17114603679) (lf 1103463281961631756) (lf 17114603679) (lf 17114603679)) (node (lf 3326231) (lf 5903633724897170210836) (lf 3326231) (lf 3326231))) (node (node (lf 10805829785) (lf 954846689523826712) (lf 10805829785) (lf 10805829785)) (node (lf 12027736550504854511622) (lf 1035945568885194804) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 127008828350631) (lf 138001058578458) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375437) (lf 882806693175001126) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p38860 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d271dc2cf2272376c71680690ef61bec37b839101960c7489d8e3b051a45f28c1c0b50cda0b763b582dd23031d043e1517d88e21bfc37e86fb0df245f405480af22ee45e416b87bb0e6e219424284810cfa46040ea8de91bca19b43108c8d034a341a8c0ce091c0e381433686210c9617a4706517da2fa3a4a8bfc00907f545f68bd8471001a097c84c400d85761be416b912f0f76003402f80630e6e374c6f187af215a09e43108de4a2f702140438dfaa133038406c8d729c77085402886ff0d4e1a94351869301424494082824321320f742ee4ddb859e38b4034877b0df61bdc0f68391061e0c7489c80cb227638ec73c8ddb1d2637fc16081d5010a11c402f912f01c23af28bccdfd03aa375a8bbcdfb03aa374a71dce931c760a3c73c477791261dda8b4c06f225702d4895874c8f1f21a43c751398dfa03941d14e2d8df644e23bdc6ff0df61dec7169129059e0ab489cc21d051544a67168e511ce6083c030877b051a1bfc37d86f7225202a405781cd1d5e0ab4165839105fe45ba851d0a305ad44a67578e2d1ce61dec14686ff0df60ab4165828b0056456c7078085225244d406e9138a2531bec165828b004e44a423881ed019544d615b913180c244ba716c1ed1c593b1e14682d69c5b45a43bd8eaf05463a3c15a8087051a1bec37b913b1c1e38b41678391063a37cc02f81d5226138b67639135072638b289ad1690ef63abc1518e8f1ce6018415a8087051a44d48985151a2a21e8a8bac1d5026945ce3dd82d6a2e30b3c193516f85ae428c123516d91261e8a8b5c8950f1545a63bd91678dfe1bec15782b105964592894c77b0dfe1bec05d9129055e0ac48b2c217051544a63bd8eaf223e02f414686fd0df2026407280e3087e3c2c71683a31afa3bfc89a830f00ba022473982b72251458e44987eaa2c31e2c8afc8950ec91dee3bd8ec6a2bb1e540fd513b8df61be40db51218d4e1a6c0338069064e44823bdc3931d5e44fc747913b051e39441498da300a20ad437d86f91c5a44d41318d7d013a02e488f81b705fe0c441878e0f1be639cc07882130ef5456e0f29118a2b3014404e515781e6052a3bdc06102ba04d4123877b10d21ea28aac13500de454e3bb915191261d328a7c1f902321e5c8a6c8950ee1452e44d887aa27744fc89d8e8ea2930374897513ba29207b489d808722960acc1678e731d5e0184898514b810e44ec37d86f707220c747398061057a44c475751499be6017c89d914905660b2c7578e8f010e44c28a4c1ed0df61bdc1c8832d1d8d451e3a087aaa28b227442ec89710b9450e06f81f8a2831eac05a87410ed544ce37d86f9226544fe37d913d85960a1a89dd135227338b41c98ec6a26b073437d86f9039e074489a51378426091a89acdf31c1e44ce07d81b8a26344a4785512f85ae02d4896c7bb2257224c3b151298df2038416b87bb0e6e1d8c05a847308ea448a893c6fb0dee444a892c04f0139448e77990ad1dfd448637d86f7017e03041c8511f8df61bdc43ac0b901760e423a2c74510e9447635c871520c7418c372511b8e021a9434983e709bd446637d86f90371445e2428594a0cb1ae4832511581921642889c1ed07214446391864f0e3d1f4e35a83e10ad6137a3a4c7490fa5088610f82210d5d443e358853d0dd94436267910b90321ba43a3c747111d1d2e3a58898a21307cc2ce510780fa080c0ce5105828a0c9a881c6b90e2d440644387c9912e1f223a5c74b110a1ba287fc6d30d621cb419886f0a1fb43c42ce50fb8d721ba287cc21b006143de2ce84a1107243d640b84cea1e71b1438b47cd91361f32878c815112e20da877c4a70a9d43b6040841ea1d704c418350e98da214c439690e090ff21fc34748179116205a873c10302021aba3c2c7470f0920a644d8828a1cb20a444d8884a1c7082406550e18d621bb286fc68f105a222c43f50dd9026206e44d881aa1b71bec1aa835705e60a1286cc02b005a172286bc225059a0a1286ac6cb0a2a434e09884eea1a30b2c14150cf85920a12866c56b0c660fb423250cb8e2619c444c889b10dd432637290c78b364316444888b1071430e35985dd0e1a137a860c4a1099942fe10c821706b142f61aa8359042e42ee1658284a15f121485750b986fe0d5285bc50509fa0412859c7070ace42ca85ac7070ad242ce10581df073942c607b8120a0f70ed483d50af89ea4242856c47f076a110a855c171215303cc09050a7800e000415b8249214b0b6c851c7a311261eea1acc6fb06b1428637b87270e1d427e05e80c7041542763f8909b90d21dea84cc0c30061086e10c821b0d5d425e2408442a12b122406550938ad211aa848c1e10b191bd639686f4a11f1b3c379449988e61262846c0e703ba05dc105508b830a04aa844c56908dd421e2a086f4a10b1ac437a50838dee1bec6485081892a41fe3f5907d9126201a83dc47f087541e637e87010b59163e0f0820b0e66168c387458b8b1e031c2c550778d7e147c3745075884e18a2839c6e70ba641c64438843912e210a837c6a50d2e41b631b906b8ad21c3a834c4270aa5419e3029054a0cb1b9c38a9063910a418644d8898a0bf1af428b86e8a0bb040c0da4ce1a0ba32f42878ce0a0bb144c28c8cb2a0b71afc3745059896612d401850578a7e282a82ac21d0592096a829c4a70a99) (ReplayFast.packedGroup 6 0x37e28e3cd95238e0e4c70951c78ef6365439d80a71ba2017c23d8089057603740e891bd816a1d8c39b87bb1cde46be33582de9b331bec37b86a70d36077c1c983270721029e6ca91af014d0d1e73285f51dc9029e0538d95068e46f46cc8e648eb722543ad4d999b2a1dec37c90ad1b3146f605391bd0ef647162fa85eb1ddd342610980610df2341c68487370f760b7a841c6f91bf2381c2fa90ad1c090d1e0f49133014e36543bd83471bf217d44e08e04868f1dec0f480a71b2a0d1c84151c381c239a2841c9c11b33398c2f48e6e868f1dec8e181e9226645ec053873b05220d1a684c7630f5e02d40d2827c8be7418442045f193823ba22a5c9c11b310d1e2f585f10be6084c31082bb0dfe1be437b82790f5e1cdc3dd82d90c822e8c6849083055a08f42a583470452349c8a5c5d30d1e452c42051c383d2029c3bd8d951ca617d44e08e7ea383190431e8d08814f07a44e080a6a35f07a437d86f705960a1c1458391046a46ba8dfc08700c2084c89082790f4a22543d851bd83d227028c2d1850f4d46960309120938312148d242d585761be43368c8705aa09cc6808087234e39a47748e09224211f44e087a6a2f31bec8bc8d2e9a0b18fc68251bb8dee2e645cf863f232946e6023809c990f1bec37b8c8b0c7e321a8cec6fb0df246e2053cd950d361a8c30981e922661dec39d86ff0dfa1bec37c80a722ce44fc8ce8dfb0cfa3a1433691b99a0632240d18b32a33b07a489980a71b2a1dec8ce873aa35318fc5cd519da35203840698d9e814f36540f491330e761dec053919d213246a28d0c47b08fa3b924e0c73f034a46d23a1c7f5016a1d0c3b647418f461eac39b87410e9a1fcc4e0519d9b2a46748d3869b0d46184c0f491330ef6468439d51b78e7e46d63b380b4a3431bfc37e867d22fd46760f486fb0dee0b2c143839105460c44132517fa1320aec37d86f922f637ec73f8e851ab211f43368d031912069483cc0b50ec61d9c39b873f0e9a1fbc4e0d17f00e5029e6ca91a70d361a8c30981e922661dec39d82bb0dfe1bf437d86f90dee038c05391a90cfa46744e08d2f1a06322469b864920f210548d082cb1bf639fc73e81a5074e02d41fd87672367220c3f751b1859639e28d0c1e922661bec37b839105fe0b7c3dd87370ec61e8c05a824b234141e637d907904ce39e4165911585460a1a83cc1e90df61be437b831107260e4483c9114a33b469c15d866d1dd211f48ce51af8622099a8d6d12107f646ae3d588330fe546a68d3869b0d46184c37f86fd0cfa467a8d3c06100c6398a8cfc08705761bec37c919f08ee19b46978d03191209cc16d87bb0e6e1d8c3d180b5224246860d28df8a33f1be437b8e691dd2448423e919e814f038c6ca81e90ef61cec15d86f90dee029c05580e1233a39a47749121233f1eac3a087f307f60ffc1d584e91dee12042ca519d83d2019c37d86f71d0a39a477482cb0722032c17f848104963bdc3d583ab0e821fcc1fd51998492464e106828aa243084c1244e1787560fea39dd1210e76357406b8e168e7736543bd873b03da46847498e571cee084c8cc82c500c21bfc37e86fb0d461a6c13186790c163aac15685eb04921e9c39f88671d4619a45cd864b22f309cc64451398dfa0e8a890c77b2332365472b82c500c21bec89080c5039a07946fe8085016a1d9c39f87a71d5617ac124820d04260a2c73b51218e76365472b877b233e468473b9121019244e48bc919ca273084c1628061227209242fa91a51d3544e63d587410fe6464c75151219b2a395c3bd873b234239dc109919f23320b1403086fb0df21bdc35386a30d360e4419682ff224244e41938247019644cc3d38dfd0e7e1d9c05a84850902184c74d8e9f0bea188464381a51a01468637d86f705960a1c1518391065a099a8cfc6fb010a021c6fe8e7722320b2c015828aa33b466416280610df61bdc05a87670e7e1e9c8cd82ff07220b2c73b8213233d466e03086fb048e44dc1068e7723230b2c145473b8ef646646ca8e57058a018437d86f722ce364489f80831cee46448ce91a1233602d41c880c90e7645e689d91788e77084c1628061234a3a6c2fa82490e763a8a8d2c6f90dee468e2828594a343084c16280610ece1cfc3d3919f849217ac755519d9b22034470bce1707263a4a8c8cd9523221dea8cdc083039a077c05a80d11c2d46468c88ea2a3331be423d847d232f3a7c8568e9aa323395c8b3913f1cee084c162806105fe091c6c891910e7701840418477058a1e9c39f876701aa02d40e687ab0e821fcc3d2873b0ff2464c24084851d3e3a6c3108449075610ba8c9c47700c21be437b859509d2141474d85f507fd4646353869b1bb70cb41934d958ef61bec37b82cf1bb6459c8c99191039a0e44196831d04ae3a4c6ca8293039a1bfc37e867d232a19b46f481d5227638228cac6f71736465c5d051918ef6464c6ed9167227e0b3c03486fb0dee46440ef839307220c747498d950df21bdc8ca8471019608242c851978c8e2e9a8c8c6fd07460b3c37d86f723214656043829301a600328c9cddb22ce44fc16786fb0dee39e48c8c30f2225463e037800502694636070847723050b7616e80b49c7722543de4ddb9bb6097437e8e3b2317077c1d1517da2fa02d28c4c8830ef1461e3bc918591061d9a8bec7692136)) (q (ReplayFast.packedGroup 6 0x874164828aa3a3473c5048bf1021e2aa28e7d1cf021a044c57c51cf947604544ee510d8946147488647478e8e20628dfd0c50b39464e35c86e6a31b2274415c897105522264458888a2e71dac05a4821904220fc4514815912e20524bec97d1c5b079c89d4b618df21bf437d83a103b606da4e2c32d064925f68e78d2f1c02464c4e28dfd05721bf437f839d12fa37ec8bd8b61055a37e413182131a9609e406c917292fb34bc700919312fa37f48e786f705920b346fc8e0f00c238b48c6835d1871463615c836b06da25a48c68e08a32725f469786a70d36094c19683229c5b383c6fe86fd0dfe1bec704867d191f19b4646497d9a5e473c37e8c8f1bf225f4693c1e10741323e37e8e2d16c2320e196839c96c3380437f89c5055a09746ff49c58dee1bec5b08b6c92fb34bc37e839d065a0cdc19a8dfd1a5e380415c91cf12fa464c3d188930f760b5c0708e0892fb25f46fe8d2f1c020ae48e786f70dfe1bec1b583031746271469e8dc7029600ac1458dfb055a46fc11e8e0d0c2e349a4becdfd1a5e380415c91cf0dfe1bec5b6897d1886323c1818dc7029600ac1458dfb055a46fc11e8e0d0c2e320a8c9c0610df644dc12391931bf52d865d1836b16c1473e1af86fb06c62f328e6c5e723930b7c333865aa37b1b0c38b51bb9d9611ec76a51b18df646c28dbc1e5072146c614482870056031488c51ad807601ca8cec61720e544ce0f19132a32b039489248999136226488147718ee222543a7518b9bf6188470351798dee1bf437f848922b53a368c583909a5f34bc746800d05a61bdc37e86ff2272121c8adc6810cc144e624491358d461a6c37b860f0cc9449e0038072a227199c777c4890cc13ade24485909d1b003416986f70dfa1bec1d181df0722095c73ec4890cc939e607191b89cdf02e48924d2f801a0b4c0f686f70df634ba710c06703d20c440a54e158df23a048568e7e9c27220c3d34d098f321cfe44187508e771884732473782ba07e216ac05f016a461c09e40a789d21652006c7371b2a3424732877b0e76029c39f8e211ca6021c37c90ad1cc611f434d86a30c26470c6e882d50dfe1bf437d83931c26074400686791cde09cc33585e919111cfe37c90ad1cc611f46e8805f23860aec89c81df1b320b2c8e48e53010e46f239bc0a70ef61cec15d8d950df2018439b91391b3203241658e15215a110c01683a522b61cfc6f18dd308fa17d48d6473fa2f61be48568061057639e475b8dff042611f42fa81d504921e9c39f87671d7a393607080b49c2b1cdc6848eb88e6f3424053877b0e76365437f86fd0d461a6c19a873704c619e43058e4d1bca35bc77e866b0bd638545364e4d8df61be485691c51c6632241ae8c2e9c6719b43358f068e6f0b5468480a70e7636543bd86ff0dfa1a8c34d86790c161cdc7218e4d1c4219ac2f582ad1c6645e48dd47378d461a4c37f85df04d2444c39b8e21055a39f4335863d1d1a0a3c8dd4e7da32a0a3c14d8e7f1b1a3a342fa80e3008e347c05085cf08b639f2710c6fb0df21bdc165828b005e3bba697c32d07211cde107806105761bfc1a38efd1a5e09248dd866b0f460ab439b82cb0f76366416d80dd1c41444e37c90ad1dfa19ac2f58d1f0b9e3b6e2088eda9c2b05741c98e209a5f0a34147913f1d010b5668480a71b2a1bec37c86f705aa34bc6f291131ba534be16a8d09014e1cec6ca877b0df61be437b86a30d3634bc85686131c2a394c889c2cb0516366401791391ddf110c1968e29818e0e4270ac6a70d36385419391b1224d385637c90ad00be0aec19a832d0726449c06482cb088639fc70a802d074a11f42fa80dd03a2456c62b8a6b026210043f7917b236d34be37d86f71d020b2c6cc9139065a444a16acd091c523ae46ca80a71c5244e46cc80c90ef61cec37c8443005a456c72d869b0d461be485686130dfe1bf433e82bb1d6e17d469782d5237d38a60438d09014e1cec6ca877b0dfe1bf437c86a30d360e4c33c860b233a473c8e68e2903a23bf406e9135215a11f477751c78df242b4774519d8df2399473790ad0cd6398c2f48d2e9beb037406c8d4c9a131cec6ca877b238e34246fa862123a203748ce51d18ef637d431091d11a12471c23d80890e76365489a81d1233b0e4c714517784f245ce3d7873722e538a637f86fd0d461a6c33c860b239a38a289ac291226937d68e88d09238e01843bd847b01121cec15d8df5227e45dc8ce8e1503a202d43b3873f0f4e474c6ac82631d1a38cc2f5820f0491474e03081d1016a1d9c39f87a70ec61cdc3a6815d00de001c74685eb049146761c98d08a2ef44fc06e83931c2937d668491c700c21dec23d8089014e1cec15d86ff051a37d415682631d1a356433580d905ba073489d91769beb0a348e891c70ef611ec04480a70e76365437f86fd0df61a8c34d82cb05163664015915b23a644d406e8df50cf2182c714866b0bd646728e9c1d103aa37d28e8d1c70ef611ec04480a70e76365437d91d11ba60b2c143828b1b320a340158dc922b603746e381cf2269474631091cf8dfe1bf4351869b0cf2182c6f791cd8cd617ac6974d09a272077c89d8dff0ef6365405391391b320b2c73c8621238e11ec044873b05761bfc37e867d1d7a03843368d08a3971bdc6308c5d0c82315a8e3cd95238e396a8e4c1d52276) (q (ReplayFast.packedGroup 6 0x1124274923304f6165414680bd091202846d152079b9a0afc04281d700ba02d43b388830fde1d9444a87b10f161d8c4498807068a10ac8f98e1b00ba1be437b8e4107f2109c274827d0b2a084c2448e72a3e7386c02e86f90dee498c2448f0a9c83017437c86f707f2481c24a4dcd83ae02146e684231c8247cc920921d224611dc8e3521d88fa11d478551f388463854763c4751d09390637c86f71c3612042ca84e908860ebc1d28029215a0da402e8ec723b2490491080b50ec61d9c44988830e9a1fbc77190791c82398a83cc05d07f13b1e37c86f71c3612042c8859708860e9421f84450846385476387eb1126201c24a8e849b9b496c6e6847708f63bda6e6d25b058e075c0428e1b00ba1be437b80b50ec61d9c4498883100e1fbc3bc8dcd23b23a0483c8e7f138212146e9859501e213a427a813702c23a2283cd1d900ba1be437b83ab1d0a39dc336849b240e0fe2763ce1b00ba1be437b92629b9b496c928907903ae0b1c042805d016a1d9c44187791b9a39ae70d805d0df21bdc73189c1090a37442ca80f109d213d409b81611cd53736163805d016a1d9c44187790ec6224c3dd83691c361be437b86fb24c20304064859509d239044e084f51bae3734753cec7051137363b388830f4e1d8c449874d00ba083410b8247060648746e64dd780ba47cc7538dd702c204ea720c76711061e9c3b188930f761d341638e1b00ba1bec74d9265051a0a24015820d042e091c72082ff060648146f181550295499616382d6a4c3386c38086f90dee1bf437f86fb050e0a2c1468027042e0ac493084850b2a164406584f501ca16b2930c76311261eec16382d71d3541e6163808503ae017405a876711061e9c3f7876311261d3470d86fb07ee38bc73283470492092c1068019000e0bfc181828b080201bc6f280c109d241e2717c08500ba02d43b388830fde386c37c86f70756498471780c924c7165427483f89c5f1d8c449874d00ba1bec1458217243a38ba930c3ab00ba02d43b388830fde386c37c86f70df617d420084e90b2a0324145820d2281493602e924ca4a30b1c04281d700ba02d43b388830fde386c37c86f71d02394c9308e7f138212149288dd2a4c317d470b8e84a4b7466477f925b08e63c2a92dce8f23b239cc1b4922103ae021470d805d0df21bdc05a87630ece224c441874d0fde445477989c1090a37cc928c59501e20c0c27482d4a22b0eac70d805d0df21bdc37d83f900e613a401a80390b2a368c72880c9222946660eb808500ba12248cc91d905a247ec73f925b24a21fbc4418767016a0ae473b51998df21bdc70d84890b2a075c92b919924b6270427a92531ca63a246e9925f82c249761819154a4b7496477284731dd1496623c84751ded495e15c82c31cad466670d848903ae021402e86f7016a1d9c44187ef0f4e494492a8e7f23320b3490052558df21bdc244859509d2075c04289c124a6394c9278dd2a4a71bdc37e86ff059a456a8ccc05d0df6398c73f82cd2331494637c86f71c3612242ca84e900ba390c1d583f8a49f03c418182d4a49b17d48a04c958dee1bf437f86fb0cda19f464a91ad8c8e323283cc15502a13b5606c90788ef71dec76a4ee380ba46b4771524b806a024a924c0d908f241e270bc47300ba385a923c05d07f51ebe039874d11261ebc1488276a48b02d43b18893100e125a921c05d224d490637d82cd051600bc37c8483088548fe2f391409c87017437d8e811dee476416680db1c85486e166828a9c870a2c73282170586390c05a8039243548f66f98ed501e20d140d5523b80ba002403852398eda02d28fbd1f72471487e02e921ea2471be489152399cf60b0476a5237888a10fa91ac05d02ba04da919c05d006601ca8c5c97d2316383a218c621086147de15f91f6a4631cfc405522f8c4209f413d801506ce069a8fdc6f723f510ae15f8345002e00640d5842b04f941e602e9078a45b07bc1d051a1a3423bcc23c8efea4570a3c73d52298ec602d23a8c7511106489e3df82dea44b47f415c8e7aa4471eec16f8e9ea25b44b416f5221a4420b141638e5ea44339cc1618ed4a43f02d490dc76311261d340395141a282092270dd21b1c35487601c8072a4370da4908c6fd1a4d386e9088e1aa43318ec0064e1b83c207b470d5217801201ca43ec89710fa1a3a908c1ed2421481602e9204a42b0d141b952138e7e1efa908c1ef231d483e8958076a41b0574905c0d72413017403b520789d2165c2c55205807201ba901c15d01ae0adc8aa52018bce19928ffc05d22d147f615f82b51d2947ee3028664a3f3017401d8070a3ef0b1c74751f5a3b21bf437f86670cf2181473f8e9b1d920afc06c82dea31f1bf41d0515580ba463c41987ab048e00540039154a31f01743aa877d231d46168c2824aa3e73a541818dd6a2bf006c05a915f0e71459641987b49c6f1bec71b91651ced47b68f68e0ea3e31fbc1fc51ef80ce07ac27c814ca3db0d1474747e591061f923fac7dd0fe91e464198790a3d71d9405a5161868a02d48b081a6a3cf02d48f38494a3d302d424d91e7a0fa1d8a3b8c03700ba035c0dd80710ee204628f2ce77068a3a528f1cd0903f1478602e80cf011e01c48efc73f0eb947761a28276a3b7021c13b51d98df6474a3eac8970fa9475e8c48798a3ab20443ee8760a3a7) (ReplayFast.packedGroup 6 0x341c3238e1709023a021a3c3f704f61a8c34d86fd0dfe122433e86131a120d1c0eb877b0f5e19b42158e948f5f1be437b8d0d1a0e191c681442b80ba395c8c185f50e810d1e244800d091234243d78271010a017405a83f70d361a8c30986fd0dfe19f46e68e5f1ce612041a2842b068e32226e6c08500ba02d43b288950f161d8c449874d04f6068472180730bea00143bd91ed035534269108d0922511ebe37f80c90df6068424487af050e0a2c10b82b1051a00bc042805d016a1d8c3b3889311061d3440387ef1c6e3b8c6e691151dfd3b8e37c8441088a116c24b866d1dc51ebe1fb869b0d46184c37e86ff0cfa1ebc7474e379cae38dc757820f2499460e70d86f701921bec1c882ff2336395a744c4871dd1374e274805d1cfe141427a8dd31d1203c40b08136a2ff475c0fe4431875610c28bcc1ab000a01ca21cc76711061fbc3b288950f16385c92384391d95456e8c280b4a26b0af489b4efd912a1fe23b6c05d0ed9390e02e80b50ec6224c3a68073000e4502646c053013d1db61fb83f907fe0e941d58ed9068e3bfa21cc1d704f6021400b83ab03560d14721427b885209ec3b682cf22f2365213dcc8d2432323431d843904f61be47649135215a46ea646cc8d04f61dec76e876d84f63b34646827b1dfa32443bd84771b2a3a5415d876c9dfb09ec77e877b08ee003489ad2210ed941fe05a9187026d3bf664686f70dfa1bfc77e82b322b53bf613d8c8d08721be476e8ec90eda42b42398eca9dbb1bdc767c6fd0dfe38be169915a8edb10e437c86f71c3632342ca827b010a017476489c109ea377476781d502c2483a21ccc8d04f610e43b68c911b2a3b32648c6f70dfa1bfc77e476d887209ec3b68c90992b0fdc89a476d88720fdc646876c990f02d43b187671126220c3a687ef242e0fe23b6c27b226a0b4c76644398df21bdc70d8c8d0b22165c2ca84e904f6021402e847508724764643877b1b2a39ec74a82c10cda126c405881111061f743f7876d07fe02d40d28c94990f0b4476e443988ea1be437b8e1b191a16442cb859509d209ec042805d20f21dec6848c87034a02d42158438990f1a6c1fb86a30c2638bc643507988ea017476e82b305a60b3473d8e5f04263c441fc83a507563b647654f118dee1fac3f988931066201c3d5849b0492199c2f3865a9e070c741c84ef9a3b23a1276ec4750dee198433286671c83179c7204ed98df2110a643c47d190e39061ff907f093510e623e83f70df21d8c3b388931106201c3f7849507f20ffc22283a508720d1a646c27b090a1224646800d1d91323613d8489191a32460068ecc991b09ec244877b09021bf437f86fb1c8219f46488d951d963a54310866d06863232648c4890dfa1bfc33e827b0ef639041608481090a11c404281a100ba1a8c34d86f70df6184c76c8621085602d40d28c89192219046464ed99c36017474f8347233d10ae3b388830fde1d8c449880700ba1be437b83ab1c2e0fe42fa84e91cae162c336842a9c83122413d8e4123b2365473d4e4189121bf437f867d04f61dec240848508e203240d086a30d361bec30987af050e0a346e681a5191238be2fa8c951cad322637d8c8719113736684808500ba38bc8c18e9e9a130aec1628e568f5f01740368e771ca617d48bf427b84f610a606c80db1d4509ee37c8dcd057e0d1413d8423215a12042148d090f5e3ba46f4c6f70dfa1bfc23b8efd22451ebe37c848108860ebc8568ed9010a398c74d8213007601743d74d0988521bdc13d84811b9a1bf437f847d08ea3c2c77e81758df2120422183af074a00b401482bf010a386c02e8e691dba084c01d80730e9a224c39a87a3003644dc07780f105fe36f46f4814b02ea3af2214c6f90dee386c13d84810b22165c2ca84e908860e9421f84451b9a0afc0eb808500ba02d43b187671126220c40387ef20f212548e3427b9b9a075c70d86f90dee09ec238859524b210a477289c109ea379477c81611a1237cc77f84771ded37ce16891fa9a13379415f925d1cc910a66e6827b24b20d1423984290df21bdc70d84710b2216541b48e1b0dfa1bec77484f50742081c50c922f02c23c0a24cc07704fb34240fe427b9b9a0afc0eb80851c36017437c86f7016a1d943b3889511061e2c3d8877904f609f47208ee5138212146f2859501e213a427a813702c23be213ec27b1b9a0afc04281d700ba02d43b388830ef21d8c44987bb06d2386c37c86f723e6165427484991be639ac13e92071dca27046f24df38dee0b4433091f50cc9126637c86f71c3647cc2ca84e900ba3bcc6f984f501e204dc0b08f1084fb1be437b8e1b23e616442cb859509d2373415f808503ae017405a876711061de43b288950f621d8c4498807068a39ac109827d084e481c6f9921d0cb6199c24c922f8be237a290ec05d247d37ce77989c11be5481e0eb8085249d47ce24284891de509ee6e682bf010a075c02e80b50eca22543c587b104f639043b188930e9a0d14921827705223a7a720c345057e075c042922e84f71bdc37e86ff1c8209ec77f84891dfb0b448ad4e419b9a0afc04281d700ba02d43b388830f4e481c73291210bda3bf2215c597093509ee6e682bf010a075c02e80b50ece220c3f78765112a1ec43c587631126201c3a683451c361be437b842b23e639041fc8445084e)))) (q (q (ReplayFast.packedGroup 6 0x32441d58479002a37f415c80d91bf232541668dfb04261be437b8e1b0b22165c2ca84e9002a01741fc8f111c110d0e8fe92251ced09ee00a918a82eb0fe403bd1630e9900562148077001a005403b86f708e23b3a03bc42b06860054238807704f6386c37c86a70d361bec7668c91068a39a40ba922f0be20c0c1958c4082eb00542388c9100ee11e40ba8ef686870d0c215443986660c8a215c01500ee1be4785847d08f63ba48568ef6868700541a18e7b1d8e38542119198868711c49294015802a003403b83430eda39a21a1c42b06860ad470d86f7002a1bec169839105fe017489b87a311261eec88982de868710ac03b801505a6386c37b86fb07220bfc02e8e8523b244fc1458e69051a083415b916e802b01dc7668343002a01dc13d83450dee1bec37c8c7f18f61bf437f867d1a123c2a1a1c34323b201dc742401580ee3404042805d08560d0c8ec9225016a1d9444a87b10f163be4766807704f602141a281ab002a03bc13b828d05260a3c6de8d9f1c8e324402a80bd01390d0e03b8d010856021402e8439244202d43b187650ece224c44a88830e9a1eec3c587a706861de4766827b00ee488437c86fb068a31ec8e387af0e7639ca3d7c0771a02021413d83450356001407586fb0df225dc37b8c7f1c36017489b912100de0bfc6828155029648f23bcc34300ee3404042805d0872488405a876711061de473580771a02021402e8439244210ac13d87ae9a0b190416f47af8df21bdc37e86ff1d0a19f47858d050bce47043d74d05816a1d8c44987bb0df645041068ea6868701dc21c827b06851fe6144828d05b90d0e34d86a307ee184c37c86f70dfa1bfc734867d1e1617d41a18d02887301dc680808500ba10e48fe80b50ec6224c3dd87f91d1210ac37b8e69042648748e44d0183ae3b323fcc43923fa01dc042805d1cd23b3410981d7228217b47834439885601dc37d8e691d0a3b3416182cd050e075c6ca442b9d4601de37e86ff00ee11c423a847708e6448c6f48edd0d0211dc23a8473224611c413d8e1b0df21a9c34d86f70df619841668e15085642b44e08ecb1cca0cac6f2834506063102215c47308ea11dc89186f708e2196c351869b0c1d029e37c919680ef029c00686fd0dfe029c33e807704f6021470d805d0df21bdc37d8d011b2e10e48ec91f70856075c05a876711061de43fc866d18fa0d146e985948ff3029c21c91d923ee021402e827b00ee1bf437f867d1a0210ac0eb80b50eca22543c5876311261d340d08d068873365c68086fd0dfe029c33e807704f6386c37c86f71a0a1fe40eb81d508711fe60539221010a017405a876311261eec68087f91a1b19b416f47f9814e4884042805d016a1d8c449874d00ee34048918073010a017405a8765112a1fe413d8033001200d42168d0d1b46111414680a49b2f340437e86ff014e19f403b827b1b2e47646e6842b8df21dec7648e7b0cda42b42154dcda3b21bf437f80a70cfa01dc13d84850df21bec7798e7f0cda0d1463e4d979a021bf437f80a70cfa01dc13d84851a0936561468d0d810a01748974d07a3da3732682c6a30d363bcc30983469a031bf437f80a70cfa01dc13d808500ba3a5474d8eaf1a1a075c16391d9016a395c3b388830ef2121470d86f90dee165428284e909ea375a053c0a709123b72053c0a70edb122464840a780ee386c37c86f70912029c0eb81d51d9210e68d18ddc814f01dc0538489010a017437b84391cbe494c15b8e7b04264874332865b0176199c16e828d05260a3c6cb91591c7910e637e86ff0d02021402e8077014e0ae405a8765112a1e2c3b188930e9a1db437b8077014e122433082cd1a0d029e04286f70dfa1bfc74a8e9b03ae121c9298df31cee395c92b8213243a1a0432d407784f61be4351869b0dee1bf437f83f700ee19f40538d952252184c1a387af1cae17d41a1cd051a01029e37e86ff00ee19f41a1827b1c36017437c86f7014e4764686843903ae1dec2ca85910cda0d1c27485971c8110e603b80a723b247dc13d86fd0dfe19f46868343010a017437c80b50ec61d944498895100e1fe421c877b1cf619b42188497246e3b2a21cc077014e47648fb808500ba02d43b288950f161d8c44988070e9a09ec37e86ff0cfa34341a18e1b08721db61a28dcc88731be437b8e8f0cda126c2cb8590814f1bf437f80770cfa0d0c1fb827b010a0174351869b2442184c05380b503ae1dec1a38e94814f386c37c86f70ece220c3f780a70ed90d1e33687ae80ef0d0c37b86fd0dfe38bc1a18c911c361be437b807703ae16542c884e90b2e41e203bc343010a386c02e86f7068e47f405a87630eca1d9c449889511061d343c587ef0f4e37341a28e5f1c8644dc03980770bce0bfc00481550cca0fe406084e9026205446ee4347868e10e492b82b71cbd10e61a38343010a017437b80b51a0e490416692010871341e042805d016a1d8c44987bb0dee394c8e68e42868f3a5473b924123310d0e13d86f90dfa1bfc1a391d90912365433e8d0d0686075c3bd8e7b090219b4215cecb0c42341a1a1c27b068e47642448d9523ee021402e80b50ec61d943b38893112a220c3a6878b0fde10ac1a18dcd84f6021402e91789a1b1be437b86fb23ca3abc63d8c7f1a1318fc63e442b8dfa1bfc33e86f90dee39dc747866d1a1a) (ReplayFast.packedGroup 6 0x16442c984b70abd1dae41987da8ecb1e443d547638e0e0e7239dc7dd0ff91bf644987888d2744dc13990a2816b2d8405a436d805a0fd21a0c0151ac102d600a80b50682352c1308dfe868302d400a8341016a1bf41b6826107390db605a91d90eda0db2309c06903ba0c4c0a5436d802a35746b786fd0dfe35f433e8764868f00bc1fa43419aca098475841a58816142205ac6fd0dfe02d47008e071bfa495c044918f1c1211cc07081a51c1e19f43368dff1c1e37e403080151a961a8c34d86f704c637dc3058e0d041e17ac69b914106da32220d2cdf91c02495c37c86f703c212242c8859509d2165c6fe8e0901c211cc00a8d4b01ce01840448e010dfa0e741318df7041e06940ec8dc713821a4c70241a5802a352c8978767051a46e46c240b58dfa1bfc04280b51d96397c74a918f06821dec8dd81e11d9a19f407081a50e763ac20d2c77b1cbe1a8c34d81d51bba27043098ec9068e17d40d28c888e7700546b282631c7a083c15b8061228217ac76943419cbe3a5400a8d6503c23b341a08e3d04c63ac21a0c6f90dee12242ca84e90b22165c0708473056e0184042820f068207546ee89c11d921a4e1d58f1107f10d0610780e108e60adc03086f70eea45043b185e71126196c33287bb0cce0b3491582da84ef0b3433240b5810a075c92b82770682399474f8eff1dee018423b80e10cda02d43b1889324450d0613b8341231d0d0e337849a86831bf437f867d03c2495c0eb80850d461a6c1ce873b08f60d043c5860b1c661a4c8e18e6905be1f0c419876b06861dd2349c6a30d26098c37f85df03c21bdc19b832d0f4634fc6958d3718ca185c8e28303138237ba3d1c6fb0f460dac8d68c888f47316432391ca8f1700546aa90991ae601843b4c0b50cda44b21a0c6fd0dfe19f4351869b1cae182c75585eb068232223b2c0150df635646b983450c42323a39dc0151afa3abc78580e704c611cc07087650e76368c14691b88ecf0a6c069912e8ecb3944069829b0e7744c4739454b8b9e347a1a1c05f234e27046e8424980c2092213bd2110dfe09dc16686fb050e0a2c10b82b1231e039401380cb090e44e213bd21124ae075c04280150dfe0d0c6b78e651d0201841098345231e09dc2448767055a098c75c42779d023a7c00a8d6f0e021bfc37d82af1b360a4c06982770f6222543b280b51dee11ac23a8b651dca113476d442b8ed202d21a1c6ff068610ac7298345231e12242a58767055a098c72d454b9cae394c73487010dfe1bec157846b1b1211241498b6488570d0c92b81d7010a1bfc030918f091210ac2a5834504261d9c14682ad0e7609dc13187b510661dac75e877588e639323b3c04701ce1c04351869b0dee1bf437f80a108ca1044340860f0cb51cee37f82ad04c63a4a2a5c4890df21bdc2ca84e924ae075c0428e771d0a038439d442b89121be437b859509d216442cb806124ae1c0437f86fb055e11ac3ba834508563a8c6cf829316da2da42138b64885701840eb808508e61e2c6c880e1016a481c3b38d83110610ac2a5478b88e601840eb808501aa11248f34779900e12523bac4890df21bdc2ca84e924ae075c0428e771b1a3a14069873b88e602d492a87671cfe220c215c3ab23e10d0e92b81d7010a00546aa8d731ab2357403080e108e60d1410980b50eca1da444a88690f621f6413b828d05260a3c6a18d5100a20d0c214c0e501390d0e0eb80150e021be437b86fd091216442ca92150b5a0c0c27c8d4884f7150c2d64175890e032a053c8690ee900566978015014e38b470040a7802a386c02e86f90dee09ec85680a723b20d0c0ba8429015202c424085951db210fc21584e9074a11148998dfd1c0a383c1fc8e090fd641f42f844298df242b400a8e1b0df610a439d8e0488531be470d86fb0e7610a22f8c66d092d10a600a8e1b00ba1be437b8dfd22f6383c06c847d016a1d9c44187ef09023b641d2926282eb120c64840a78df209ec85680151c36017437b80a7015202c424085951db210ac27483a5075e44cc7018e05007605d403940a7a4ae1be413d90ad0846005470d86fb0852029c7028e6301b244cc0dc80f50be110a613d86f91c361bec214873b837200b484b4429a4ae10a4211801500ba383c6fe8df9210611f406c8e430e82004412444298df242b400a8e1b00ba120c9208ed9005a0ebc88c8e031bfa38146fc8dfb00760364039874d11261e8c89085ed1c1909ee21487790e7610a470d92212276005470d8e0f04f637f47038e051bf2022423d878b03b227046e3478b81b200544be805d0df602d43b187671126220c3a687bb0f4e1e2c6e3830322b6091c31e820d0ff11e2e06c86fb0f1600ac753478b80d6005402e878b240a01bc6fb80330076085c01883ad1c051e2e70d806b00ba05540a582ff224e091a39dc4290e761de68ec8e2d04f51cee21492211c5a0fdc34d86a30c26468400a86f70dfa1bfc7078dfd1c0e37e42fa873b0cfa3824644866d06da34da39dc5f50112005476a8dfc8853005470d848908521cec6f9913b1c091cee21484891c3644ec39d45f19bc617c46dc473ba4ae005470d86f90dee37f47028df901b2165428284f51b8e382c0ec925e8853386c89d84288be30c0c0ac91548857386c37c869b0dee1a940ec81d31b9216542c885a70a1110a624480151c0e)) (q (ReplayFast.packedGroup 6 0x44a62b38ea2a24f159c26f412b81ea06ca092c12b003e0492891c63f0e29448625887d2a22b12c426f51138e5a1c3a888c72d06721bc2887c5d121eb211442f50bd8c5a1a0285cc56309621382858c8151086174434484cca15f128440a84cca14b12c427250a38dbe0c9284cc3e7212b12bc271508f8a261672845c3e709cd421e19a819ea1071cbc2d6507d895e138283cc3ed0bc541b636f81450649419e43188310aa1415643088a10e253c4631f86289e1720dc2cd4f078a3e3bfe86386e88cef1cc433b4ef98102108277bc08501123a7c779c4a321ea20b2774c73107453b963f188089dc7221c3744edd906e20e440a8889099e1a143744edb8b8617040184ed58112021c3144ed38d221c3a767c65701953b3622886690c513b2e04280890aa124f619a83a291df23bc1b2893c9d93085c1424eaf8112020c7574ec78112021c7534ebd8912197a75cc62b0dca3ac6444885e9d5f12342284eab91121ba2753c5b30c553a8e399870e9d3f128c2a94e9b85960d3c8db4e9580c21fcc8d99147236a00441244e9381ca032a747c5650abd3a263ad87ec9d0b0eac740c3fb1cff01dc0394e7b83b6394a73bc2b906e539ce01d8e6b81b201ca734c2b922e61dac1b94e6580760fec731c07700e1397e2b08569036a007c04f4e57808e027a236c63708d9394e2ad905c9ca302f405d86609bd3023c6f481fa9c9b052c0a984f9033d391e07a81db0365390606a8041089a024a71ec02d01ee03e42068e3b8bf6180435743b98b921aba1dbc3b9076e1aba71bc087057e4582719c56908c938be8a882489c37128c2a64e15a2a2091a707c4850819383601a844d00e2382e8ef80909c131d5c408849a9c0f07ac0a54e058eee4572701c0cf006a01c2700c549035537fe393871e9bfb15ac3874dfb86fa032a6eec1ed1bb937e629484af0fa537de2cc84949be70e9c1fc4def81e6054a6f4c75b0f2d3796124801907f536e62448db89bc70adc2f5866b0c95377616990949b731c746dc4dd7889a02426e9c74d00e537462cc81fa85530aa438747518ea201ca6e6c2b50cde37263a892089b8f0adc2f5866b214a09226dec83f22b936e616986629b471c141d14d9f8996046a6cdc66f05bd365e1d6840c9b2b0bfc16a47a3856a021c3d14d918bce10326c6c71d0b290e561ca870e9b13086c1214d85807201ca6c1c5ed1a9246926bec5ed1aef0e9c1fd4d7383d235be079814a82eb0b4c0ba4d6b9c26202a6b2c73f241135860ae806e9abb08c41b2808e87630ecc1d886ae84f3036415a8039051e084413c8d430f65356639490849aab0e5c3874d51907a166a6a6c7b31c263252648c15d1921352e1ae81188f17013c3c5432982aa4822190c3210d420ca26a4d1ab07f5350e39f80728d270184349449980ba12623b3c0830ecd34be03091409a1301848ad4d0781c217c2682c08924911d0603187409a03021c8ee489b81b6125244bc2b905bd10c60448430912b0b0c903477181de1dc2449c08323c1222e37d90bc9107074491a488183a2480a43fc475248d21ee041924a90ef1bec85c486d80aa422a435c6b1210d01ce02e807280eb017403a407180ba01c2123c061048d024e041809284f3021c13c41a9810a06a20d5c08503550ff603183fc87f7018c1fd408f8106023a217c089085d0fe603183f88803018c20043ff80c60ffa125c061049504f602f813c826f017c09b413980be04e209dc05f027504d602f8134885b022421640918106024204ac083012921a6246844e8ddb1ac4376461382f2184a432c88b10fd213e445884e903f222c40f47d191161f42422c88b1089200644b88008037220c00d485591062152412c88310491e8644187a08ee7220c3b9483f912648a239ac8930e691fde44988648fbf224c3fb47878fbe1e1a41ec83f107920c641f8830903320fc40c4805907e2012430c87710c1214643b8850900721dc401484790ee211a39ec89b0e79216e44d885a9097226c42547dd8fba21b242cc7dd10b120463ee88108fd31f743f44833906621aa42bc83310ad209e43488268f3721a43cd4739912a1ce23f1c8950fc51e7e44a879e8d1f2204347473d90f61a3a00dc73d00351ce639c801a8e6b1cd400d406f81ae01740374c9580c244d2648c0f100be45d20d3c1cf034d323e367910e99131bdc8884c7f8e52438263dc5a7215d3106358908e96d3015485846f58d621bd22efc6b30bbd2d96034906684b701a412d471f8dee1c7a1aac6fb06a9138635a84e08abf1be42af414b80ce052a0a8c06702a1054e0338152829f019c0a7414d80ce05322eec6b30bb9179635985e48bc31acc2f045e38d66178a273c6b509cd138e35a84e289bf1ad426f44e58d6a1392377c6b10ddd1bce35886f28de31ac4378435b8df60d6a1abc6fb06ad0d4e37d835296c301a482a4015802a35da4e0c0151add25de00a8d6a8ffb00546ae47f9802a35523f7c0151a991fae00a8d488fb700546a547d98e4a1c3a3e1c79903f11ed6319870e8f63019c0ee8179029501be8f1806e8f5f0774033817122ad069e04280ef0376069a24cc59909311e2e072809f013a1e2c10547ab8c6e0ab2376c5310da21bb23d3c2b901ba0b5a3d1c29322ed1e4671d87b08f171ccc83647898c6e11923bdc1e10b4e082a206c06b08191dd60f085948edb) (q (ReplayFast.packedGroup 6 0x197a3a0ce810e814c1e24481ed0e3a16427efc3c7238d3da61b2836716b53d9e7b38f691fbd4c162b384e0a6071b1c35e86c31a7128ae5328a2b078e28f2449c0351125445e27e91168373040c0dc53018b32126a97fc20f0586091a72bc0e31cad048e02480f302e6048a97eca8115160f1c54152fb83ce04aa97cc5c70061418e35c90630e254bde1d484470859433e10e90cea4cf12042ae8590a30f00dc8c3465d842a096a32dc65b019219728f4c66f23d13b96226804101aa11d41d38ee51be61fb48d987e310160f3428d84949dcb113402080d50a2214541e68ee5092932fe28885150a2e32fa4cfcea30415265e35d85b124ce1b9a4c9c99f132e144c4c9499f8a32143c4cf52f58b62185c965d2cb0dcd49fe2fa927e8f431d743d08232a5e715ac27252f18c661acc977c5690fb31bdc3ec52ed89461332975c74b0e254ba63d28248a5cf15740da51e7a3b645948f34f67838a06ec7b3446b8aca11aa972c1c525c91ce604382130e714b960688090a5c7046c3b9878ca5c31aa427252df8bda0adc06e8e950802004c00c9288a5bb15ac25784e4a37346e433848818606220296dc29b01254b6644686eaa5af0bfc68452d58c8217da969c6bd0dd12376495836511b94b461098d2ea34b0af48d252cf9132464a4c0c79f0f791ff603287fc919b0d94466493386ba2602471c8e306ca24ca966c6e525971cf444252c98fe246cc84d91b5001e04da963c5bf0bbd4b16161925ca587252c960c36511f5184639892648c1b184434e860ca57f1ae438952bd841e4a2294cc6d525314aee8df86eaa5730eac2164d4b9a96069a95bc5630e1d4ad644781ef107a1672959c62f08793a0600c80071d01065e0f78196a56318b42ee52af807601c41e792ad8fc61d3a955c5b10ba14aa63a6916307f13a267448090a54f18d485052a58da60cc437752a38c6a1c3a950c11309a539961d38e64a53b484c16d51f5866e47d2390c6cd0e4243828fad29d018602fc035806723ea1c842c985910da212dc28451f5818602fc37891f50d9a164a94fcf3d02be3ca27e1c1571e513e367c6815d02c63e0a7c6cf8d02b23f0a94ed29b018602fc2988592906b452c41a48a39aa2228a94dc6cd24994a3e94790d4a53301ac034864f0c214a5e1bf83a0a52b18d42f2529380d601a4948c5bf0c1d4a3e40d8834a51b01a4033838506414376250928b21ba4352945c113227148ee3a987f124760fe273bc1d31ced4a2615b8d2e8e831d0412452878d521ab4113528585160bb41aa44fb83c613ec0bf814ca5072c142898b1aa503083c93fc2c50491350e6a1880aa4fb008c014802f20b2138a93dc473088e10b41e687e50ff53c0e1678f02a4f3116c93bc3af087549d636c871e8373156c0dc417182e2053233fc55d20f519ee33d87050cfd49ce07f850102a549c60ec813c935315e44d4526f89060ef421e49a98d761af435f86b7135149b6430882e93531c946258cef070a15fc38f86590afa26a40658209065a0e7a935d26b24da27640898af4a4db043408a8a36a4d72814552810f17d949a603380caa4cf221c42185d0a4cb1bec38752638d761b92930c4af24bf1b7c357525b8a7a1f4a92cc68b05f944062d985d08d0f186c34388470ba61a0c34586e722020bf2343c7cb111a0bf434386e6a4af077c8c55253a4a61a243429255a0aa1892929d1570a99494635c86e4a49f1a2426485d4a49b0cdc377524b8b7e1772887c5b3221e1892924c5b31082216c31252478c7a16dc312524387b20fac018436d803e0db2920c053014948fe7fc90030c42402a91ec84510e548de36786ef8e5a1bba717ce2f00e548d6040826ea467405c7bc8293204148be08791fc99131b54644522b8e5a1b343775229a0c21c52347c68f244b20642665223884e414a910c0810a66102c20e521d91221ba290cc63b0e3d485e29b84dea42b1c3415752118db60692907c5670a4e41f2903c5b30ba5480e28d92018946133a875c6cb21d547f62508511099d3a1623c8e848e931afc18386e90e9222428fdc4b70abd47de01a807123be21ea8fac6d10de147ce246808d1eed14d636885350de53da60e08f68a3e3454c09a42238446089435751ed905620dc2ce51e7810e0ad48b951e58b4e164a8f1c061041e1cd28f0c6c10e2947760ef80caa3b3078406551d7842e0a0a44cc899110947362d99072a397128c2a751c9a0e21b9a8e3c5b30ba947165b08268a38711242238f56a3833ac431351bb8ce646e63a2888ca36f221c40a84cea35b205c42f51ab875611e4731ce6307f1469e7af81611e8946368c6854ea34703947ae51a18da243828cfc0352337112404851998c0a096a3afc78f0ebe02428cbd231092d463e2cb84949b3f010c6cf518b8596032a8c3c0d900e1461607680f11e8d38267048070a3071ce43a7507f80be41fa8bcc2930426476a8bbc059006145d62e286dd0d5d1e4615a82d70f22476a8b7c47d0bd20fea8b0c1e301f6054a8aec34f21a1456e313915986d209c41a951579062228c41788610c7e18943418712a2ab0de41768352a29741843894b7397a60d8c5b95141840e0e8a87bc50d21ed44fe0f7859ca27716c42e95139894214342675133894244ca89bc5b1229544d62ce883d114544ce28691bd099e205c44f51318e5a0e8a896c3370de9) (ReplayFast.packedGroup 6 0xd9457f532b86ca2cba994c365160d4c9e1b28b3c9997332c66953258d9e18227d5cfab0cda3e92665c64119954c8e1b28af8a64318fc3238ccca63f045408989e2a63b18fc3238c2ea63300c417a931589761aba989d0b1110d4bde0709244a5cb043c886510ba216134a96dc51909a537be6f7819ca2271ac488952d5a18a1baa93dc63d19a1499e10b85e2a4c32b54680525b87c6178a929c861249b228438a43f187e209042f1523b9112464a90bc64123c147961b28af2a33308f42f250f5a1ea174a8bdc6b920e5446644386e4a10b08f41584f03859a19ea766c2cd0cf12f3e5e7836115553b2e07a81289ca7144c5184e4d86ba273a71ec33507393836706836506ba2b3a71bc365163d38365e38361154537d61ae8365159137a654e83611781375e0f78d9986d20e8256ac36506ba2b526cac6b90d7e2ef2686c5190a1a3012680cbcd06c22aa24e0c5190a3628324ddc0d11bd126ce0f58e4c9363075c71b449981b612624cbc617132d26b636092d49333036c91d478b8dfe1e2a4c8c3a924f5263e0708d0c931b121c71e498b88ee341a4c4c6ab06a9261e01f92da8e73018439c49858c7e494a4bbc6b524c125ce06a8dd692af07848f249358e5e1a02492c62f0d01246e06a8e0c92330afc680491781ba225a218c47908611dc60b18770922b159c90b491388e64bda488c1e724cd21ee0f392e690d700f4972417183ba05c23fec1e91e0513ee07d84fa8ff3185489d47eb85a246623edc0cf10f50306395886a80531bec01380c10516009405f911922f6019c03287eb0fb603c4035897700521be40618443138211e43fe80690ff20adc37b859509d2075405a8d991bea36541c8490f8e4e4c520dcc1e7037114d619c8534921b079c729490b887e10f42588903875e1392228c5f50e810a8622889030541242624482cd0195240e1b2836311f218c446748b1891a166a228c2a108a2154a418c35d06c624222a9c36511e515463dc84538e8e417a228c55306c60d94467863508a202240438ec71e2226fa228c45106c60d942a988cf0c6a0214044808310c62184402883111423abc2298551116218fc48048b1916226ec38992bf0d6e49344dc48b192021c4c95f86c50d86240c45890ff11a9240e4d6856f136518a629b85ac8aa70d7422883630e0a022404385530c6a24241bf890b111e218c48192190c51242e0428089100a20c47578551122615cc48849038d6e1b5436688ef12361ede30c86e68aa70d742288089010e154c3158863100a20c47578365010a02242a887b6916f1a8443b47b791ca15cc47045538e0a021404480870d1216dc2d988ef12f61b541bf871f0c7618a4431880510623abc2a987b7136922c62a089b5078e14f44cc445188a218d431988b088a311444c4863706c624523dbc5731361114622887b7116e18bc1b18918916f1edc458c36312151ede31886371319114638283630f6e18dc4c58ec710be222440b88b1131e186c1ae86e723261afc2288c8312ad22c63768987225a14f42a289850f7222da3dbc7051216245c763885f10c6222440b88310f6e246c30d835d0dce464c48486b70d7e1aec48e890711de0dfc19682570fff0bb419147b78f6e2434376890f0f7222c42a2833b867642123dcc11323f91ede042808924b6127c2588553122111464b9837f13210a863db894905424c4c49c8451124a18dc48189431d8e16cc42f931f2639114698989390112020c3dc84510ffe216c76647b9a62624e476587b7129202240419321124a123449a93191006114c1e083c70f7224a2990c2a10f6e252433786371206250c76385b310be4c7614c88450ba54c6645082a10f6e252433693191d954c4e76587b712920a8404480830c66250c492931310c6218440288a11d5e114449a866d263315cc2b78951125a4c5e3618712a6271edc4a482a10112020c0438629248e3c4433688ef12a2114436a88030ae6160c926883b126a24b44a685130b353b2e3db894905420224041808712624c4c4928ecb105e200c228866d10c24c62765cecb12614c4e98b893512624c4c4948537010a022431987d31272250c24f8ec710c620c42aa5313810a022474f882f10c24c4c04280891d3e20bc43088030f6e25241508083010e11443369319a0ea250a98bc931010a022498b882f0aa14c5e3db8949100621847579313924a18cc49c8ecd9d8e250a43cc52909bd1ee629b931885430a844a487b78c624c72150c089010e250c15087b711de1ee43148f111d8e18ac31d8951127216bc36a86350c16433c80a47b98f6e23bc15089430e0a0214044886310ba20c443886730c7618fc4a886d50e3e15444988573126a21e4492863712060d7c1bf89228f6f0a844a180890c7a4c4c92342a192861c140448083010e4c7c49c86350c66240c49287b705420d7c11489230f7223bc923861910c6253440283371d5e21ac49a47b98c66249438280890106021c2df85e10782114c3ff885b0c523c4431d931712a11ede0448083010e1edc3dc885b100a3b3298fc6150c3623bc98d894ca63b240c1b388d290f312347578675100a21e298dc6cf24994c662589126a62f1b541bf871ea62b0e1493a531390ba21c43394dff8dae37fa988ceb10dd14c3e0ae92c4a61b03643a04def82a237bc0cf530b851e1e9a984c483059a))))) (q (q (q (ReplayFast.packedGroup 6 0x191ca534b8da9962e32a71c52920f9538636e82570b8a101430754df90863f7aa6ec7310741219617286c510c9536e19a8ee8a9b3102c20b54d7878e4e4c7ef51458c7e51ec8a28626a9ab03843c854d38c3643d2a68c335299f1c9c1ce54cd81021072a65c36318255326391864f0cf1531e41491caa5b3211c96c50f5a1ea21c4421885d240e0a54a535071a0e21baa8f3c2b523cd5316070866d05760b72771c6bf1dc5530e3729071a0e2481aa06c51d0a1e2912914d22910dd1ffe176940d0ffd5306415854ea97f151463f54bd85ca1b2c43254bb88f652e63fd842ca96f0cdc1ce5135a26a1c5aa5ac2f5281552ce2f99206a96314349bd51ed8a2a47b482954af8d0a153aa56c1a10a9d52ae29886f2a1eb16cc3398291053243d4a5354a98d8618fc41ac8350b39494e92994a78b66189a8d4c6472351529631e8c32a82f04c436584a721de505c27754a389021632a50d26d0c49113e213844e876f0edc206549f8a1212142c8549d809e049a86bc6fb21ad526e05e8592a4b718cc92d5499905a20bc44488610dce1a0c313549781920b34a49549589121632a49cdff0b194a3e947859aa9231b5438f548fa82e414aa46c42308c9522e240843ea91312e435754258c7e5092a43c42307821192a42c82d102e4bb2a41c3371dd152062139246a8ff0fac2f0547d891a1afc77f474b8d721d2ca17547b8c7e1b143895479891a3bfaa3bc481087951d61388626a8e7223c6a8c48d1aa14de636d840b0c1e4de4777c2d11ddd436e0899202916f22dc86d545d8db65172a38c40b083d51be128860ea8db0dfca35d22d0b3951a6108801b0f66476aa33c7350fc20f3aa32c5bf0bc1518e197906ca8c31b74a2e545f8c5a1792a2ec40b0c1d516e24694598c7e19c2a2bc23f0bc947068e086e69983330428f8a40860b0b9435f8304a8ab1aec61954538902164aa28d43906a5316e35c86bf0d76316aa27c4a721a951362db863d0c4d512e35f86bd175d5126307860904aa1982a23cc0317c230449118c34a88b5114501851717f5511628f85131401510ea1c8354a88327d428a8b84a87f109c7ecc1311fb150f62449090a87702f42c6543985e60bd40185437847e178286dc72706fe436c1ab9435859a1c7aa19c427094e417c872d0e50a99435e1a990d70d5d50c61d7843ca85f18fc95f51e1884e2612785cf0b20a546e68dc9250a2b716dc323915b23c150b629e912ca857144c45192be90f312bc43c54298dba095c2df860aa84f127c26f5425a376464aa11c6410c3219c29a4c633269150862899062a83f0bb41c58352a83b39e420d53b1a2aa0de49d8541b875e1102a0cc4ed282f207c41653e7a7ce50569cc8aa8a80f1beca0354138dba171c357541191124df29dfd3bf16a9503e1b38aaea81b433c1a9540b86b242ec1aa54098d6a18bc2b58610a80f0bb44bb54059cf211baa01d1bf0dd1500683886e4a7ff0d8c54053fd8b8608dc2ef53fb8782471a9fcc6db0d5d4fde42f884f0bf14fd62b184b100b24fce02a84e4a66f4cdc88153898c5a4e22933d26705094fc63988680a7df0a149f6c37d06a5431e8639250a393472488053eb83420d629edd3a3228a4f6a912d22510912a2e1b28a8aa6d34da437253e986ca2a329f3c36306ca2a3a9f2c36506ce2d729f1c113099d499e2e19266a7c30d8c54a53df86c62a229eeca9506c62aba9edc6470d821c4a771c2e510fa3b8a9ecc3c721614e6e12b939aa7af16cc9288887108621742e982951d4d4f565b18b87026227da9e9c02b05094f46285841ea79f043c50753cd8d221a5430453cb8c7619ea9e4cb4b06ce2a729e3c8570fe54e4e9c98848a78b0d9454053c38a8a44b29e0c367152d4efe1b38aa6a77b0d9c55253bba19e45529dcc84b110946762d886bb23394ede17286c90e794ed635d8bb4a7671b7419353958b7e1b749ca53b1a19e1ffa9d7c2cd0ced4eb628e8a04a6fb1aec9be53ab86ca2fda9d4c63b0cf94e9e02880a4a74b143c28c8cdca74716dc3238624a7430d8c541539f95520d8c5474a8b86c62a2a9cec2ed06f20d529cdc6dd0ffd4e661b38b56a72f014404f539584ae183a9c9c81909a54e465fa836515f94e3e137938d9cae0ac29c5cedd0b414e261de83af0bb94e1e241867ca70b0d94594538386ca2bd29c0c36515c54dfe35c937d8c2e1b9a9bdc3c721814de636d8608a6ef0ed423f843ca6eb08f415653738a1e2c0a9b8c35303ca06d29b7d36f11af0d941ae88d6a6df234c1b089228aa7154c4a1536d9d2a0fea9afc0b926bd4dae37b86d70d5d4da6443882b20a54d9e0408120a6cb1afc56249038062048448153638b3a431686286e4a6c318fc831535f836a02f401684429d571ae4755535d865a0c829adc0f502414d662b583e10fa6139429f81209e1720ac785535785ca0bf29aac6b922194d4e12b8322a21b044c886535186c22a82965c5b70d764b2a9a7c225042e177a988c6bb2622491a9a6c619266248ee91d889ea69712ec01852638c32498a926c86106d249329a4c3e324954d1e0fa9244a23b190430c911ca68b0c949a1c1e301f606d29a0c68d099d4cfe30d8672a67b0d9459d533b91121baa99cc8870dd546b68d684cea66f0da40d08354a66b0d945954ef39de6386a999c8710ce14cc636086410e254cbe0c8820aa65b) (ReplayFast.packedGroup 6 0x4cc0c99000917326ac4db899d00ce009400e88c7024e151c09881131f0d13c6250806b066a23ec89c8813103613c418188b9205523ee08a88fa832701ac03280691e7606340c98f971fce045408b806e93370cd44ce8067004a007447d8129022a3e0a499c4f70f3123b6a1684f7135655a4196833512de231c09888c9918e238c05f80b700ce009400e88fb0242082c0f9810d1efd22e61bf89328f33030c05f859289ef1b4427b92c1129513de27b86d70db61b7c3cc88b906ca23b245cc4f70dbe1b6c36b87990dae030c05f85290b2244541e083e7132e0d94474479991c6030c05f894f12761e642968591222a0f041f38997126d1e6648f88b30a3e41dc44290612662375c4a344f78da21adc471806700ca009400e84f70f32252c4938519117222cc0938f2f03de500a45cc9270d6e019c0328025003a22e23ccc4f70db61adc471806700ca009400e92c1256a1e644cd88c31173500c0f7812903311e6627486b700ce0194012801d2ada23240ce8127117255bc28c8fa71e7a3f3c08a879891931b5c35b83351172232428c92eb0dd219046eb88c4aadb1adc0338065004a00740f7956f025255b40cd556fa80622e2ab6c1ef0d6e500c19a88b8a8071464a0152b591c64b0427b86b700ce0194012801d02aa147c09386e9256a3cba960c6d1258155ae19a819c8f33035c0e881f90f321cfc8c48071000a04daab4c06900ca09b28f1c22904d1374e01c91e31ba5460e8c18072a36f46dc37252758e4649d2ab2c84310ba44ecaa9d4a70452544613882aca9ef18c433b54e1813e0ac2857d0af110d53061f3924a936f13a44c9899d0a1a26da964c1ed0c220e424ccc47513311e2e384878a931f0aec4c74c5f82ae317a8bec56b29ed0fc631b83f0a0f318cc83c498781a6261a8a0c6352aa544562b1911482e303cc0b84e6980be45f2731c73322811a4e0e98e6884eb09d4349446980be4b22233c4690e1a119a6a4c5f51a9249fa62fc1d12a7d315e0ae89992136220c00b80051cc5314602590f89887102c299841e8de3310c37895109887310c1b08abe98931b5432c871e9423095430549678bba4ff492146f192ce15f4378820929c11bc63788c5f0af231242b98c51094e15f42bf8c570e4a259c10482070726032c5088abf2ace417c621888703465302378c5730b4e15f42bf8c570e4a259c37882090726032c55f95652acf1c7c166943506ae04040da4ecf8452175a62ec209071114ee29d930498af559c36b8c490d9a317c1038a110a2e2afc36a8c570d4215cc38c8c51094e3b3c33d8c5c9d9f498c443882b0a9e0d840d083551885195632a8eceaacf2afc1bf956586c2310aa70c725073a0e261c48387019550de10483a0a5270bc417786dd252616fca709243286e54a2ab1cfa71e7a05647e7489991324942ab0c0c5018e1982aafc32504ba0caaaaed5292629556e329867aaab31a7c35081048143038c05055578b820f7c2ee4f2782c6055c7935555a2d61d3a301c6030d5d554e2e182390bbd4d3e9a7828aa913015c09353038dbe5222679d30319e55216a428e1aa8830c5c3574fc39fea3de414b90169f1b51045c84f339f1a3ccc7e18f1caaa354ac33d554f83da0d5292fc6f92a5212dc92f554d86d24192aa5c1e3029925ce02089728513085c144554983c603ec0a55547875e00c2aa2c4410b820ebc2f14b6b86c60d745b5554386be0d745ae4f2f9e5e3e3c790815d1f0d550609b800f107d54fe07681369e5f3cd479781631f893cd60ab81591e6932061ae8c809db33b6405a553d864e0c8c0f4814caa0702e4a815453a8a6157aa9dc2d30cc954e621a8464aa6f51dc2af4fada70e10fa7a0cf411f5954d636e95290d5d54ce193953181fe1abaa97d52906454c5636f9314aa530bbca94552d83d60672a95c0bb017a1992a94c2f100614bae35c92eaaa4f1a1426655258dbe12ec17886aea20b1b7c8824fd5828a0c827a0cfd502b23d02a91c0f701f21aba626c6b9189954861788322aa3f07842c9545581fa1422679c6bb19e548ee373919328a937ee91d92be94870dec6fd4a339466143c28e8a42aa3b18fc865550daa1a448aa8dc485083d28ee51d850f0a3a292a654c517147928ce5198517195132c666b8a750a2233da5bbcb770a1e14744f54b7796ee145c4f44a3b9962145c51d4b8596fa2e1428889f4aa33381c2845517894e3b8a67cc6b90d7a33e2632c6b90d7e3192a8ac6170c3630baa89c5b30c4954463999296aa1f14bca6c550da2b2529a869c4a121a5542e31f91bb24a154262a19082aa0f2e941168c3aa667210c99955058102150c21050e18d8620843894c4d8d861b14626472b9dfa2022367c6cf0e5643828c6c6c3094e46343895503817a1652870c54121c150d61c6943506a5337652a851719b949b69369068a9ff144ca7f55018a3e28daa7fc51f148d53f62898caca9f748eca3d5067a0ce1892a7cc6db0d5e4be62e292f8a9ef18bc1f08464a8df171ca3754f58816171430754278782509aa79c3db09c9208641084eea9e3186ca77d23b285d534e31f94d2a66f221c442882b20c24cdc2a7510381be49126ebc731110a223c830883d1bae440aa76c5490b154b6696c85d2a9d70cb4a734dd79bae1672a74c62f27e1539e398839c9d5746f4755889ea9cb144c28c8b76a997)) (q (ReplayFast.packedGroup 6 0x412e0678072a093074c06f9238a0270cb412b8266a023418441494af0e2540362b584e69f1f3e3c80890490bea41427c7cf8f201a17a48094f8f8bda17ac8254f899ebe3e240de8f8e9a9311f410783a71a911e8601f829b0f42261aabbc2d30cc14a7e94f816902ba3f3a894c6b5225155d60158120811f00d4047557381e204daab8d523024155be1118282a4ef12042ae9276aadb07bc314c7330ace18a26b0c1d11ac155562a481b4aaa70a4c15a82d6a427484c16b554d89d61482aa5c3ab08f20feaa5bcb5906ba2dba793c1e703653c6e0f58150817f02fc7938f1aa957460448b476985761da2a41c211051e1e4239cc2bd0e7151d6549836315594f160e8917f02694dfe0ab8f52a6f3021c15a828f225d4db615a82dea65f1fa43b04dd181be3742986c0fb2a9542a602490a8a5d3012409352c188fe0ed420652818bd64a043d688590c394ad674a83fb253b004c94cc0191a5d4a361de855f0bc24a2e1d79476a49711dc2cd521780be018418447398e724ba28fac705055942be31882aca05b0cd4a73502b8c861c4a807c0f3029d3f9e40a87b89f93290c1ce4f9b8abe12041d78a4328853e5e0a2819c9f030cb41364b4986ca2d2279dc0d9253a01ca798d0c10e8e4b4a1a3c059068e090a796c62d27e13aae23984969baf4f145a44c4380b2090a5c8c6d129552e162898eaa96fb043c2694ae18102310a4d3c37929cd268e35d86470e250ef6354855f077a51da4cec481087525be4b789ef0a3227a24cdcb7d1722146c4fa496f8a3e14745bc490596ee2e1247dc671247a1742377c8fb133a268c4b78b23120a1bbc5904905866e520ca7386f504de077c073932e8ddf2c743828337073a0da490b88a1120a2c6c37786f504de1a7420a85e092df23ec4cd896e9297252c832496f93462c7447d89a71642190458d896f26f9269e318862d15122c6c58f861715c2221c9bf49a391f6268c47d899d134d2b864219207045a2a8a4d3cb2126362c8c35c8aa3134e2c6c30d919306c6221c4468a8910ba1d1431b8b1f15c2270e31f89b7a392544c4d5c4470ce1269e98d8b230b7e1c442f083c107ce2bcc462937916052676114899b1636267458e931b16461ae44d18b210c3641cc2d98b1e933b1c144ce8b21134718c449b499d8b621b043fc861506d241cca5b8b22933718d449b499383fe25561c1839a928f214445049058c8218542d886c110a217e4122826691f72414442906111f64c6c19b872d163a251c590894b242d251e396868091f72c8c47d8b1b128e241444290610d722b3c4c9871506d2221c42e89550b5e1aac1a99475163d264e31d8677164218fc58f48fb926e4fc459088fb120a22344998b1e92df221483092be926718fc46e48fb964623ec4998b1a91f72c8c47d8619163a16fc4aac5df047a24da4a5c3690739251e1ae8aa2927712ec2844905920a24de5448363154524164828b1b127608a44a389371645251e98d83370e5a2c741ce83690ff21a0459047f9a42e17cc3fc493b855a24ec4768b229277241458d8937a32624ce30d88fa920b08f415688ed1646464c2ef85bf163a186447dd3f1164123b698d8337254a2d8413348dd8b66211c43095530ba5233631f954d0741232602c9546918f18c430848c58a1e42bc87d48c380ce510c07d8030917f17d42f59034915f0adc98648a7908620542eb82fb09a11e6607082db092e20443e24749806e03bc0dd80d70352555403845ef88ea13ac6f944f388f20eac1fc413381de073c0d440c3874e132c1e640bf82c605747c0402991ba01ac032841f23ea142c01488c725a6221c42188b30a8e1e6409980bf0ac613cc2f740bf818602fc2c644f380d601a41f384f3117e16bc2d8860f118517be2588025003a048427244f38d6a0f041f388bf0ba20d8c30d88af118a18c485040298a8e142c014879911c6030c05f84f31296417c44388851086206c453858d21aa12c4344874907820f9c49b85ef0ba11d264a588e30262417c442881b21aa1a343a48369111e1e1439384e5020e48b40b548a7818602fc2b1858c8bdf186c30b8947253224ea279c0290262232401482e50f32151c39381310a161b2c47180c3017e417c3a48887110a223c3e487cd10361e1441e83090b1a0b0c86a84f30a92158c25884ab0952229c26d859d00ce01940f881f70bde058c7968f3108ea17b49b645ef8d6a130c03380651e2e0bf42f78dd2914f1ad426184e5020e05ac0b682fd0bde07dc6e94029a3ea02fc061858d0f32238c0148727119a247c45a896f0a2a417c443888f102a20f494589590d6a158c453870e919b0cb494648ab87ce18d492544f78fca0f3a278c0ed095613ba099c0c309ee02fc2c987270e361adc09984f709e21ba4447883d115522e61b188cc915751ac47148a7914e22a61b18904914f18dc3188955116225aa278c6d511c6144c27889a68bdf22ac454835d0542158c93288a689e301ac032850b132610741e083e7132e268a0c9c4a109d904ce09991f5129504ce27b88e311da47d44d589330daa1b644e1896f117204cc38c871b032617d44cd8303066a40b20c9c6d513861b644b782e50d6e26742508069004a007447d91390252204c7cd85ef0e7904ce27b88ed23ea24cc36c896f117205544d589b7133a1adc471806b00d2019c278900f1f92) (q (ReplayFast.packedGroup 6 0x3556202840b0bf6179c035927305fe55f48b6874d241201cc0aa8033029a03fca9a42058816039c0f084851b0235fc38e89572a06164c2108559040a115c71d831b02a113067b086051e9a0adc2f382cd0cb23d3c0438213234a34bc3d6881103c2121420585930b2e3d743378473093a3d6c22cc44526ed115e1d68f4528ee115c3028f4d1ea20adc6c08d7f08b23d740708d551eaa076426056298aba110a260cf550c0a3d3420783af03c236046bf9629098251dab14d25d08223c52260c5fb00d60ebc1f283e1081649cca9a80ff0ab21302939c15324e603f471d525d9e8a469c92e56278e22164ab12c98f08ea1efc3e291b3102245bc68383a507561114a3b8f5a8ea33d4415d80e108a23d343a8962384ba3d4a3a8cf51057619b40708f4b00721d42b10c4751eb95876b0e8f490f6203ec7a381d72c3f0e4c7aa561d839e3d1c19a9548ac3719ac7a8561993a6275c28c89e0ac2f147428f8cb8ac2b4044409422189fa140c1104f7f8cba09ba4cdc16102ce05a47bf473781ae1cda4b7c96f1335584e98f8a40a14754a485149e993d2584c541811314f5584e086810f169527a64f489c9022a27928e1c4a729413ec68e18fb09f6b584c7da844b1eb9584e22684471eb5584601d8d4381b6350c755560f874e45bab06c1d109d604ea980c4752601582e7898eed0bea39b2b04c05907e947de06791f6ac0f013c09455c380a61acc35a95c2ac0b111c755862110123bf421755c3875e570a755c4471d55382606d8e089cc339842f585ed1de1398673885e91cc1580e8ea8496ac0341fc234801707f14f3e4ed8af702262a9a98fd31f279e2abaaffc1010365480e087910921e2480a22bc4570aae506aafec25704d957ee24685a0abf3128428784ce9f13128c08784ce9ecf3d9c7c455f78a6e420aafac3e710f1422e2b385372115421631a9084a72b102c9ca55f38a6e4c12af8c0e12905528621394a10a9957be130860eabdb10542f255eb9e96173c7ab55e98b26579e2b0855eabcb06f40fd54bd8c661772970c4a7084e52f442f8624833704740a0852d03350fb62b583ed25c241e2a00d4012201578eaf0828128a1578601881b12885577e1e39100aba357445fa55af8d621ad461d95af19ad577612285f8abb7185c53655d9a2a604e2aebc6b32bab54546118619184d57461e38be2ab8f101c28455bf8aba4242adbc0db01b23a82ad6c0ed02714bd622d8c8c9593210c2eb44558116123422a4a3180ee13ca4e6c0e105ad131ead684c7065a3b02263d5d114621ad4359926b0a161ac456484c72b6e571c08a89e1139a1afc17295bf25ea276aae3d5b709961ad4359926b0a161ac450695bf132e281aadbc6b10a3a044c0878aac9593574451886b52b5a1a64ae38ac906ca27fc5d6815b0a3e05945f58ec11bda389c1c995490af20d547688bf706d62f02564d5c70d6a274c0ad851f02ca2bcc76086b5156a1a646f68e272a920e4c2bc83551da22bfc1b58ac894631ad451895b70a3a2bbc0868be6aba71bbc59255d1866a56b476055cf856e0922ae5c0990561420623a908109e5570e22d83f49d13035427984491d1156f60ec953ea3f3036c8fc55b78d6256daa6dc20729b556de60286b10d6a56daadac4890c1156b6ada95bd2b5956ee35986b10d6a333aad6c50b2b7e5404add95ab2b5956eead995baaa031acca80851d2b9656ccae18a612b9b186453255cb8a3a146452b861714a9540635986b5198656cc65d86172a0232e265dccbb0a3e28e2ae4c32d2145571e35886b517ea28fc0868afc94af146428e8a56ab5b1acc35886b5199e1ac4ad689c1183d56ee35986b10d6a49acae195bb13c2571657e81131559570e661861b0c2e570a52dc5190a3a296a667ccc719ae185466755ad8d661ac4ad6811314ea185453355c38a3a29b2adfd5bf0d2a1a4434b840b0c12183c28482d103d61224065807f083d570619a826c99871acc35a95c10c32186c66155c18d661ad46628617199956f6ade95b4ab7f1a4434b806700d61422adec50b21da02040838505066a066aaddc6b10d6a56ec30a8cd7022a30eaaddc6b10d6a333c08a8c30ab732cd430a8b3eab6b1ac435a95b5180a56de65a8115161556d6ad586b32b6a56dc30d8bfd022a2c12adbcc03022a2c22adac6b30e061ad43848cad0c361a0465955b38e1224d2ad8c51d148d56be0898a74ab5b1ac45378113186156ae38187090d0156a63858703040a16b2518c6b51402275408a8a308187010c061476981c21da2ad3c6dd0655419e2139066a96752cc89151c18b6e18f430c91c0a48f0d4448690d6935718f44d59246877703d443d43278776156422143238d6a0c8c19381e92a6625dc0a655a58e4e0dfc1ce50b1a1624462ad1ca0306ca275aad0c04f0149567e11e959d8c6a177aacdc0e7041556662b583ed09bd5576aae8030ab2f1c9c1c2839caa9f079caa75595a4264812ac9c61b164d564625786df028a142295bc6b50df24adaac7c6bd2191208636188210e2d028602380a0ab1b483c2b385272b17015c26f55898c7e189aac3d483294d561602a8b69024206c41aa5583891255daac0c6330bc955fe30a86410d82432a3fcc7f914f133c66788a6f0a22333aabec2c3049555ee21a83beaaf30adca7ac5ed256952be36d946f29ea00c2228c47d08a1) (ReplayFast.packedGroup 6 0x181e07f80fd005636046bf825b1b1a3d642ffc5ff0c0e1abaa20c2c31eb936366bf8d8101fe03f4015825b0bfa3d8caf58f5c8c07073409a813d09d213ac2c98f5f0b4e59447a443b7876e3d8c15d8f50876f1224159802b076e0a2cb2643b7856600941db802d003e00ac6c08d7f287236342fe825b0cca0e2cb198f508bfb17f43014d8d805a009400f9439039a12fc08184bb1b1a0d521dbc3b71e994f162448f62a61f0e4c7a4526f88ee0b1c8da51858fea3d5c2cc82c3039a36046bf84591eb2018c23a9301074e17bc6f98df70cce19b41fd8f4509d211147b185e724de4c246dc8f4f1eaa021c0e9952f0f2a07f40aa814d1e363d4c17880ff288111662cc82c31ec219bc22c849ca2ff0b0c7ad8fb508e6125224cc169093135f62f68f609aab035c0b4807088d311a41fc41cd9eba0b0c0e6930f1e2907360e68f590c9635547a68f5d03da3d540f58f45060607847a481e7230a0b0c2cc815f278922560af8f5e8587036c06f9594857b01c400483fa839b59547ae84751aaa3d3403081cd057a3d7c0f08f4901be07b40f38f551e8e46141618303010a46d473491b302ba3c5420a8f611afa3d5a15ecf5d08ea35547a684eb22fe3d2415e81db03be3c547a38f5501b622528bfcf5d039a037c2cc815f22fe057c6aa8f4d2c1a07b4b115657a2a64822987cd551e9a07340f581ed03c23d149878f54ac470c0c7aa4e018516110c19e8e00a61f4c3c7a44d559aaa07847a44d55ac4635540ae965583d63d12b29c0dd01b256567a492691e2935567a982611aa946be15d91ae9aab07b40f095951e911eee41f87bb1aa959460ae9623a3d63c52acac0c51ea23c547aa82b901ae588c7a59595051a0a3c7a7821d050935568d78f5082eb01ac065918b059e3d3c7a68f51010e084c0ba80d91aaa4a22b27c487081959367a782b51ea1592e0f48152ac5f11cc1d4842eabd758c47a85269857a47ae1308f529b07104c7ac42bd857a360c7af498181c219bc75542bd9eba5934b258f6124d23d648f58f4f1e9a3d847a880e10cde220410982bd1eae3d2caf58045051e58bc4c08232ac97592cb26c4151ebe3d842088f5d24d23d62b25cf611e9a3d8cb2688812c955936b0d8f60ac973d2caf59280a78f4f1c30f51eb890e039c03282cd23b1192e2098f5e82eb17b42f58f5902ea3d8a310c2c91e9e021c7a882d11ec6017c15980c9018a038423b866d247247ac3ee916b0c96193431087111eb616542a4855d1e8e46141a281aaa5ef19b497b56498b2e07f2a98c0fd2a61591e6c08d7f08e611d47ad8f5904424b02b22c15502ba052c7a25643856a0a3caca5315859e36046bf802b0202590c35793150db6096ab21c02b059e17f493f825aac83458c93f8b6516c23d642f383feabd357a42ca563f869e06e40f682cb1b0235fc1c8871b2c6f088c14555419ea609747a548079016201c8c49540aafb0cf40d9552f83a60ae441f4317810e0afc8da418180f2060418b817982f23d4a102c0ab016208120c0c1811ea545468a8824a876f0adc7a840799eba05f40a2806708ea11cc23b8f591eb63d8c1da92c12c6e1b7430280792a5d0c5e0cf8313062e3d32102c47508e611dc7a88f591eb63d8c10292c0862f3c540a2815505fe02ac2388d811afe067c18b830d06223d547ae84751eb248241db874d0bce45b4abe563788ee3d8c03e8ddca2ef0ec48bb4d8380ca039c20a81e11eae104c7ac8f5d074e11d47b096370912032c15982cd05a23d3c6c18f4ca3df3d7c0bf91eeac7b07ac0a6563b81ce468c78a9639807258d606d8072ac670ae47aa562bac560fea934c0e700ca58d4009801907563d6cb1b9633090649a42f68f4d05a24762934c0e700ca11d41ff84e909d63d140ee8177261a49a46ee8f4705a23d447aa81d71e9a03849445635ac6a58de7b196251ea158d607384752c660fec1fc85ed09d63d347a282d103ba1224934563381ce01943f99147091258ca1a1c0e1068558ce0f080cb05660b341688f4f1e9a084c2f68248ac6358947b0562f851e0b6ab16c3131ea558ae9e3861ca98b0edc7ac52d189020c9a93fc30f1ea549ce04392d0a17717d423e91b31c260fec717c01924fd0b1607082c508a1378e2ae90ac9aab17ac8d287ad0fba355431083bd1eb5371e33582b700c208340088019000e084c7a782cb050a0a2c146834f05b63d1c3df91b30e7e45bc0398f591e2a01ac24281ed23163d740738477298a073c7a44d559bc634be23b8f5c850f19ac2f58d07010e02140088f4f1e8e371c1a782cb051a0a1a683c2b700c234bc16e820d04260a3485d8f4e9103098c7a943bd8bd602c40e68f5d2c4a3d64035847f076a42b44408f55077a462c7a791a50f5a20446838445087922060eb855d1e8d20ce419880e877b3d74b128f59076a01ac2f580b1039a0adc1228d811afe15747a381cf03aa3d247a285050ab2155c9608881029a054400f82ff2a6a092c3d683bd10221114683488181ce05e413644c19eba179c15b845700da36046bf8e4308ea11dc7ac8f6300d608147a480e91bba3d544408f4503d6355222bc003002238ba102c5e703c2121403586051e9a0adc26080cb1eba039c78a8457040a3d6a22bc08908e6390a102c0e71e2a18147a685e703c236046bf82051eaa35547a2845706063d5cabe91511ce5)))) (q (q (ReplayFast.packedGroup 6 0x2ac18885e7076e594c22b8e42826f04e407f8f45064e0af418880ab01fe3d149348f4903a23d7416185e71b0235fc7a982631ea23d2c7b092bd050e02147b18f470c0217ec87340ab81563c5409c80ff1e8a04dc193cf5506060af68f58f4c826f02ac78a8471004a073403f80cb05a634bc7b140ab82720bfc07f8f45005602ac0ae8d2f1ea63d247b187eb057902ae09b80ab241104de03680b108e203fc7a280eb0e9a1ddc8b6813709d23d7423982051eb60c9c7a680e90622179c09c80ff1e8a00940e68303234a3d548c58f4e86233d740168485081a04e417f80ff1e8a13d41888f15234e11440ec81d51eaa3d1c7a8963f1e9e3c541618dcd1ec111460168485081a13d407f83111e2a469c16184e91e8a03ac1ded657026d0c460168485081a13d47af84e901fe3d14075926908220c447a48f5703a2166409b877f10223d4422c917e857b3d34181961e8273121407f813921361d4c15e8f151ea20d148d3840f1ce63d5a1a2d65324110c9e07f802b08ee3d8c3f582f11bc60c9c08242bd82721dfc40892690822104c7a48f5d1eae3d7c2cc917f230a3d4209ece6b000e091a09cc0ff1e8a00b40e68d811afe0ef47aa813d015202c40e881d51e923d1c934810102063c5415e8f4d027210341a28e3b234605d60ba8f62827303fc7a280eb09d213d48d38138868b3d441db802d039a36046bf840d0bce38ec1258f630f5a19b440887dd093619342cb9626857b02a415e413d877a3d5407f8f45076e03ac016813d026a13a4188840d1e2a179c8d3815d081e3d247a98f571eba3d8401d82c3040a3d441a2866f1e9a487c302830f0cf625b21dec0ff1e8a0edc075802d03b249c409a84e9081a179c1888f15234e05742078f491eae3d747b0820500760b0c1a28f511e9a19bc302921f0cf6095c4b6434588ae3422188d269082622547a442bd81fe3d14075802d1b0235fc0e881d51e923d1c9348e7b02023c542ff840d09d213d48d395d9241103fe01683bd1ec603fc15e87c11eb10af615e83bd1ec60b447a68311059a3d3c10983b71afa0922188c2bd077a3d8c1688f4d00c203ec7a382d31eaa0b347a783451ea2594c18880c9010a0edc075802d0f4a384c8b59165236903fe15e83bd1ec60b447a682cd1e9e084c7a8965305a63d5406480fb1e8e03fc07e83b71b0235fc2f38e3b1eb24a643b28248877b3d441de8f4d08a23c5402e80fb1e8e0af4b298311010a0edc12a962322e64604b2991af1ec1114607d8f47057a0ef47a682cf1eaa0b247a783452ca6520c12f8f4a877b34bc0309653062203ec7a38085076e45cc8c083bd1eaa114478a92691e92245c3358f6088a30c4403080fb1e8e02141db91b5057a0324016845121763d62228c505081a179c72143bdaca60a1c7b04311857a032405d80fb1e8e0edc01280a90162073c0eb8f491eaa377493482cf1ec63c547a6831108a23d62188c1cd02eb05d47b042bd8c0e3d343308f630f523d6c7a882bd077a3d8215ec025039a0c4406589191e92468c3308f631ea219b423b80cd057a3d543038f4d01f63d1c04288671a0d24663308f631a5e03ec7a381cf10ce1ea47ad8025039a0c4406580cd0c0e3d340308085076e03ac016802b08561e3c9398e011e9d219e4338f590f523d6c07d80fd0bce5832433c6611ec600940e68311019603343038f4d01f63d1c1db85f508fa219a3d4c6611ec600940e68311019603343038f4d01f63d1c1db847b0f523d642fa886790ce3d240e792b490cf033493484511e291ea63d487110cc23d8c23d8025039a0c4406580cd057a3d543038f4d076e00b448c840d0bce3d84b0d864d10ce384c1248dc71ea1246607d80fd216d1ea607d80fd0f523d6485b8423039a0c4407d80ff2bd11ea63308f630c0e3d342fa89188cc31ea401281cd0622032c06682bd1eaa181c7a680ff01fa0edc0168d811afe54ec33085e71c76199c7ac89191eb6110c21e92b30aae11149648f5d05fe11d424b8d6b0495246601281cd0622032c06686071e9a03ec7a383b708f24ad40e78f4924d21d0478a47a9857a1c747aa4311a8820af47aa87a91ea60c44b0e47a988e2181c7a6806101f63d1c04283b722e646d48a391b309123d8c3d4847f1eb217d4717847107f51ea607d8f47010a0edc23886071e9a01842448f63236a46cc7ad84851eb217d41d583fa857b0af424487a90f1e0af4a2080fb1e8e0da43038f4d01fe03f40158d811afe24642f38e3b1eb2383c94cc1d7076e03ac016834524e645960d584790a92110c7ad4919805a0af4a2080fb1e8e02141db81d70c0e3d3403080fd253245cc8b2836901d600aca978f4f042626c41b38918a5331f04b108f588f831414b2747a981fa0af407d8f4703ae02141db86071e9a0184a20842b08e21f043d4836900563d4416f86670cbe179c8d28e0faa5e3d3a15ed4411ec603ec7a381d70c0e3d340308085076e5654b1191b523660af427485051eb217d494c8400857b588c0168e0f1eb23d4c3038f4d0bea018407d8f47010a0edc0eb91b50e7e46cc96b8f1b02aa05f415e8f14a5af181c7a685f501f63d1c04283b703ae4b5ab11c0fd01f611f423d8f591eb6583685b92c0ab2b179c7b180fb1e8e075c1b486071e9a03f41db802b2a5e3d3c6979272aa5f0d541454607ac5a181a6c6c039243d) (q (ReplayFast.packedGroup 6 0x14147ac417d83fa0ed47ac81d902f907f61868f4f02060ed47ac806b1ea209647a682b700f23c54b29805d039a07f48da80891eb611fc06582cd1ec60edc2f38456876f09647a688ef0bd63d82186c1031ea209647a682b700f23c54b29805d010e46d40fec0791e2a3d4412c8f4d1eba1cfc0c08f57076a3d6420781fc830300ecb1a4139815607340aa814b061a3d4a081cf5d1ea209647a682b72ca601e478a8103027204bc7aa83b51eb201ac23b8ddd1ec504e61da8f5909ea3d7403c8f1501620ed47ac8f5104b23d342398f5b02724b02081c3b51eb202ac0e68103076a3d6405581cd030214140a943b59eba3d4412c8f4d056e01e478a965308ea35f43a0437780ba20fc8da921f190e1d347098007241204c4123425986ee0b447b18f511eba0b3c7aa80791e2a02ac0e696311eb203fc2f3840b04b2054c7a281d90c410dde7ae80691ea207347b080cb090a3d64b1293c4863b18dc75142c99f6a350c1d496350c7a1d343ef842e857b59147a4417d8a0a3d1203ccf5100f23d72056c31d036501e615e8f610cde02ac0e680ad1e8a0b241938f5902fa1f1440883430a0a054c03c814c82fb49a47a480ab122e3d547a9817d1c410c9e15b84750bda0d0c40591b31c263792056c2b72ca63d849348f4903a202b47ac847529e902b6193864b015a49a47a481d11ec219bcb29806500fe0ddc23b84731ec63d6c6ee84591eaa52ac4074377856e01848f440ada4d23d240e882b700c2594c7b08089015a00447ad83b508fe104c7af815f0686202c4038e1309d236441244327a4d23d240e88f61039a165c2cc8f5f064e022404280ad1eb63d1c240855d0b1a13a427a92df1eb10c9e9348f4903a222049348f490b323d7cb298f611e96083c6c184750bda4a22164d2691e9202ac2cc91ee858711d46bb40ff864e3d7c242806900ba07347a88377081a14147a291a7068a1cfc16180ff01950b0e16182cf05920b447aa8f4f1ec60764043926e86ef0eb47ab803b076a3d6c6a1866f1ec10c9e20784f51eae4b0401d8f5b1ec23d443378d42863b0cf473b413b86660e6a07fc31d0a1602ac0e68f511ea603fc0aa91a70626052a07fc25d1e961d548c080ab064e3d5409d8f450626184c07f81d31e9104ee3a683271eaa09747a5875523021ddc05e8d811afe076407f82ff062a0c2c09d84e909d6531207fc0cd017603fc12d8b612c8e3d3c8d1930b1e910c9e12e8f4b019a0c3c5b096431e9d0c76aa0831180720b160668072857f02ac0e684e909d63d1418e815283fb0adcb2980ab039a1cfc7099209027a05548d382ff029504e6b2984c0825f3d140ec925c820714140a640ff80ba2d8432e8f4f1e96021c15f803922d102ae01680ab1eb204e47a380ff08e211e40fe40ffa88204bc0818f4d01563d6407f8f45076e0b147a481d11afa0c42162c0ab1eb2040c7a68f5124d23c546be88ae825f51040558f5901fe3d142758f5f09d2040c7a6812f03a207647a48f5524d217ec78a8f631eba0b147a8412f86ee040c7a6812f1eaa02ac7ac8d7d02063d3409c8f4701fe3d1402f83b7005649cc7a7915d051a44bc7a8412f81563d6407f8f4502063d34181812f08023d8c1938d7d076e040c6848f4c8803040c7a680ab1eb20edc2fa8d0906ef04e47a3802d01123d6c16ac4812c5104be09c8f47005a0324097808903fb58a47ad412f82063d3407f8f4500be0edc8da8e13025e3d8c1668c951e9d04be0558f59076e17d4125410382060b247a782d11ec6021c1db8f512ca603fc7a2805f059e3d540ec92390e760b5441f879522e61dac8da9189019203ac0e6812f1e9207f483f888326fe098478a41fd83b213a42c685950b2e1c440fe813106ed0b5609c8f4701563d642a4855d08623d6a097c10305923d3c04383b71ea2594c07f8f4500be0b3c7aa81d924721cec1688f63019204e47a380ab1eb204bc27484eb1ebe169c22890911eb61524218412fa4d23c540818f512ca603fc7a282cf1eaa07641648f4f010e02ec1db80eb20fe05543bd91a6820704e47a38103020203fc7a283b701d6009401581cd1b0235fca20812f08023d8c2fe83270912096c06582ff05aa07440ec8f491eaa1c7498a82090b25100621d8f5c825f3d740558f59025e57ac7b1412f81fe3d14200812f0262510409c8f47020604040558f5900be0edc0758025005607346c08d7f0bfa0c9c244825b107e10ac065874d2136180c38e86d92abe0c947a582612c7603a2200cf5d288204e47a38103020203fc7a283b701d600ac6c08d7f08023c549348f4903a210ec7b185fd064e096c17f8e68887702acaf58f58880302ac7ac80ff1e8a13ac7af84e91eba51041db80eb005610ec20081d103b23d247aa85fb0ea23d8a2fdc4890e3a255a228c4812b7d10ee09c8f47005a073404480031eb601c4240855d08761d5c2c684451022463a200c05f1cd248e48ff82ff0fea002412d85e710fd0c9e09c8f47005a00ac04380891e9e3d6c241828b0362110a188ce95253a1002143c71d2a0504e67ae8f51288203fc7a281d5010a02ac7ac805f076e11d48b98137a302366c7b040ab81fe3d1402f83b71b0235fc18880ab026e3d343028f631ec204e47a3808503aa51043dd41398202040c2ff4137827203fc7a28303026e3d547a981d1261d04de7a881371e2a) (ReplayFast.packedGroup 6 0x1acc9514d91815a30926c6c37f24c1114e08784532bf1360e318939892fb2aa437d86f912fa2f340d18c0e9b031cbc3408631282935fe31a93749afb321c5b083529a6b35f469a86471a7535f631f86411a6135de69c8d3f0c7a34f26b5c6db0a11350e2db86470bf122660e98898996f32dc28e8a50928f16c49988947135934be31f93332201198e16686629a1348a43384d078c820732682c56b09bd32fe1998124997716fc9fc4cb58a1203cca8c4cab82620c22649cfe51f8e057479c4c9184ca321e167825a8e73084c39c4c57884e49b43124b71905620dc0e3859c96cb0de4176906c94af080c1d14a3585d621f24e2c203071121cea11941110e5259e23a8496923301041e6932f0121181e031860691f7144c96948af89f24c3244acc3b06ba324a440c4a10d7a46da433c71d091254ea403c47518ad07ee0e881fa8e93058c3a447eb89f23c6a3eec3450b92436401081208f830f8cac047bb86ce0d845b847ada79e1eb40878115140d1eb651c810d17dd1ea607280a28f4b549c374444388de159422184668eff1ccc932477d8c7e529a1e8c5cf00ea4ab41e84765ac6a11d4954475f9cfe13ca3a8c24f22091d0e199825307023f523a0c631256d1cee07a81db03691cde0728729809e027a349c365180d19862b185670c9714a42c5462186ca30820d2c53303490c76348869b0639184e30d90648c0f583c23e87428c07010406881bd0ebe06a219dc729067506e61a781b88bff3b6c2f045fb891a19c22fac8430f9249642e9458d8a665332260c379273a03ec4e2447f92ce4ff476d924328ad116639884578c621a02228c3c70ba10fbe1f792f2887716fca3f44318e0e11ba206c2570c191006375816b0f0a223a1fec63112690ede34284ce876b102c94843778c6e0ac21a2c02d00460482194c10f02262a8a192c325021e044c555432595f604345f942d3997e0b4c28e851f19550c5652b8cba862312048ec401180223dc47b5828f1edd0c3659f810d18750c2e382839c85a732fc6718cbf0a3632d2164c73307390b160ed959a84b3096452e8a3f0a1a293a15fc1e729450af6ab182bd1f06059c79442bd82c2056c78e425984b2503451a42598a32394a125d09f0b25092634f86ad0649091e9d185b727ed087636e9352840b1cb41ce41fd81060ad414982dc839b18542d888fa82fb30b430c8c3482eb12c435c90b909ca142c1e09400827b14b483e413987c2403209bc6350bc504d62539336825f1dcc08d41038a1e4dea07fc3c1118902de0f68592815b18d411e92c681570b4c8ee407981ea06d2008c011202a0a5c7f9401185360a4c7f8400f80a6551a001c0790022000c7a882b91eaa0ad47a782bb1ec60adc7a680b3001e3d64055874d2c8213a415f85fb1ebd02ae0818f5100060adc7a6963b2a81003e00182b91eaa0ad47a782bb1ec60adc7a6927f16c9000e09c8103019a01e478a80032c423d6405591a3040a003c7a684f5025e587c7a940ab80f200460748102801f58847ac80791e2a11dc7b1860501fd000e00180791e2a04e47a2800f1ea60574987400f800604e47a28103019a01e478a8f51068a1d4c3aa800f0f3646047a482d703a20d9c39b400f87263d4a001cf510206033403c8f1500ba04e47a28f5503b2003c8da8e13107e1d340018f4d060604f2001c00302723d147aa81d900f23c5402e8103019a003c41f874d00223d5c056803300723d2c10a8103017602dc03c8f150156096c2f380312a8e0eb47ad8d051eb102b609c8f451eaa076403c8f1500ba040c066800f107e1d3409b401180f23c5401d8103019a01e478a80ab039a060403891a30579003e0428f4701123d6c055887a80073d540088f4d02ea02b47ab80ab010e3d3c10e80891eb6040c05b88c91e9602147a3800f00060bfc09c8f4503b2033403c8f1501d204d48d381370e9a1ddc93884e902f3169c228413780f23c541628102826b04d48a99204815b3d440ba80851e8e003c17f81391e8a076408180791e2a02ac0e6813723463d240ae81350efa1dac0564137820603340bc81370ea905e603c81811e2905d617f81391e8a076408180cd00f23c5402e883f236a1d348c4817902ea06047ab417982723d1408180cd00f23c5402e80ab039a468c7a48f5119221a4cabe8f4682eb04e47a281d900f23c5408180cd016e02ac6c08d7f1ea60c2c18a81751b1a3d2a0bac21522ed004609c8f451eaa076408180cd00f23c5496282ff02723d147aa81d90206033403c8f15234e05747a491a31ea205d47ab840f1eb20ddc00180111c2a39aa0bac03b0302487c3a6801122da091a09cc175061a3d440bc8f4d056e05d427481390e9a458c8b68d7d049200641fe413980f23c5408180cd0156073409c8329029504e603c8f1502ea040c06680b7015636046bf86df09fe0c4403992091e9600ec09c821b22ee3d5a0bcc10300f202ac7a9861301d105d603c80ab039a0534081817901d1040e1da8f59090a0ed47ac80791e2a07f40be8f4503b23d5408181cd00d605d20bec17d1eba040c1da8f5900d63d4412c8f4d056e01e478a80ab039a054c0a682ff02aa0d143a6916d192a091c1258f4f000e179c9608d9701963d6c7ab82cd05923d8a1a2c0791e2a0d147a8417d82fa3d5408183b51eb201ac03c8f15039a05d66ee8174861b))) (q (ReplayFast.packedGroup 6 0x1514888433b9c1e306c2458c35091a0cec2cd8839103e05f461b821d1802174c9528bb70a7a43542508bf08ba705f43908c36867705f461b86cd043a30047078c1b0a1614548888a08867305f461b86b10e4e1bdc49f8aa906720d845e643399c1e306c10e8c01181e129c0be8c372b4a0cc419c8bb71412145486a881f155220e4884417d8e4e1bdc19d817d0d2e174c49f8bde8ab71ab42ad88768677087460086bd1c1e306c289848b186a303c2e98bdf0676221c447882b107a43bc2ce81bf1551174e7078c1b091630d4246865882fb122c680817d1c1e306c10e8c0109e3144cac7417d8ba6087460086bd1c1e306c289848b186a12345ef833b111e20f43e1859d1c1e306c10e8c010a26122c61a86bd091a2f7c19d8887102a282429f8bf1218205f425091b70086221440d849309de13c40e881c7229d1f0e2458c351c1e306c10e848d17be174c37187270dee05543e18546880304c420045d3843a300435e8e0f1836144c2458c350ba62f7c24690c90916340232cce0f18360874600851309163404ac745d3843a300435e8e0f1836144c2458c3502fa0cec443888f105620f43e98bf1094246dc2e98c0f0b3a43bc0dd8aa88ba7174c39386f70aca371c3488d8d0e3d174e24485d28c8b48b4a0145d3843a30047078c1b0a26174c3228a088ba7250419a94cf138a1c9c1d1421d9c1e306c2458941043a20ec61b851f141222242e987270dae16242c18587260e250c32c80cb040649844bec727252d250e32f956724c1222641d8c370ba636346ff483b843a142c276c72d234105f6276817c843b087455448358c824afa10ec21d18721b5c393897d1c1e306c2458c3512825054930837f1bfe16242c185870c76303cab383a1019607bc101859d141220dc41d88150e8a3e245f887c317be17ec6c890e9186d1f0e35a856b1b8d08762458c350f86190461692610e22174c1078c370d8a2edc19882ed06f208723e1c7110f8614d42e98c368f87122c50487c3111230dc41a86c11c2920d67078c1b03e620d249fc5651b8d222641c888924a236449cc47c39c1e306c8848a088e2f193c48746d3a37e4b4a33bd0ef037e1672321c4a10d7a14643749403110e22144478815103620f4afc90c109de13c42cd804303a2055c08c80df0ee61f0a2e9cc390d72083a2c9c4211b2e107a276ce0118690cee93186e51c0230b2107c33b1c1e083c274858b1872306c4a086430ba630d433b8c3709da2fc4258856321724454890805707ce0f5c5ef8c2528ee12342af957f03ce03d4616859325f2122424293248ba7083c70784e90b160cec3218c1b141214542e98c3718fe1b4c5db8f1b02622aa40f98fc50497078412545d39c1e306c28a85d28c872824321853d186e383c60d85150c8b417c447883d22122aa22e9c5d31871190e70784e917e2151c276848b186913b62508e0f1836282428a84ed0b3620e440f90d5254a2eda276ce0f183612345ef84ed1c1e306c2468bdf0aca1be488944ed8c6e505219dce0f041e13a42c58c1b187224fc4a1833b186a4f0c61b8513170a4b4c9758885111e190c3208645103620f433b853f17e21284462940309da166a33bce0f1836144c969888f107a166c7078c1b0a264b4c442881b25d619143208643170a24fc4a1848d17be44845f884a1118a500c276c4ed20921fd4161433b9c1e083c60d8c39067652fc61b85130ba719dc554433b841e30e434e85d317e21c5c61b854506751c5e7078c1b0a1a199c49f8943170a231496992eb28060f04443888f058e074c9588815107a3094081859b2496440a33bd2eb0c76360c33b45d39c1e13a42c585630d3e14fc88a87d307ae51dc2af81e70b261214876459f823e0fa4271420f841e122e22c941487ff2434284420f9802083c61290e9186e30d461c8e0f183625041ff8c2d02fa1904831850b0a32147c5f88a09213212bc1f3811d023e3b6c86143ff8db6102c118c5bf25223bbc304420f986a083c61682310c364c6c61b4231986a083c6168c010db6102c24585af0b3e08c4600820f185a102c7078c1b187224fc4a1884110864184438902b0e2e1c4c33a863b0c8a124c2068bb706e246d48d983ff2049167e7079415051a306c61c893f128608c4420884920c220f481587170e260ae4336859f03a64522245d5b5289108c62e885d3078208a42c682310a52105a118ca091c1e505460d8bf108a22f7c31b82b101322aa44be812503e6043c6e0858f1f21083e7078c1b1872185499886410b6255fc4a3889d113e22842458843109e1d1489d85d10bf219cc0228df3041e1fb43cf82990461383e2a78c371b0315048964b5787ae137a2a7cd8112822d5c61c87250af215cc2bf857d1802303c35e84a7282a364437388871056153c0d0926106fe0d5c1d0827f21c537368dd86e696af36045ab8d019b2250525abcd011b0230d46fd8641185a4b3c1b4919312821ccc554836716ae02b41ce8c25066a0e842d185a71b9a383c88a90b900ae0d14af14e0f9282303c70784e109be0d1439d80572885364661a817d0c363642717c3e32331388612b935c9c2b4c6c6164e0f8d5a12bc09a8c009b9b1ae45548a0917e2049428e810f24a236fc8db8dcd110e1a245ef884308a1380630d93491849379631b92649b9b25f46e3caa906ce1c3c31b8b569b37) (q (ReplayFast.packedGroup 6 0x380278ac01d1e2917fe00e85fe862300741885119803a4be287bc01d29f1003e00e800ea1eb00748bb48c9803a2322055c01d0155434e00e95e2a0b30074a9a4fc9803a578276dc01d1db53e6e00e93189ec30074a574e93803a51421c4c01d0711317600e8c5c9bbb00747cd4dc7803a3f2232ac01d0ca911fe00e847e9a9b007492f4a43803a290a5b8c01d2a5125ae00e943892c70074a214903803a240a4acc01d2485253e00e9256925f00748c5492b803a3a4a493c01d1bb9032e00e80ca80630074018491f803a416247bd23d0bf523a631b90a08ed3186c3b448e38d12114245cc88705f221f219dc3c706761a0c34292250ba122d69ec9118916714743b442cb8516486c165871e902722cc90090f7102606fca6348b383862dc48e548a98c7643d2452c427221d1da69ec93388ecb00747b0459b85ea0482200c33507350f6e00e96070062416405fc3db1a0901ae39b8121024a03e43e940699a9a371a033c0f302990196a98814c80b7219444f401d803a453c896402980761d92013c3a70799009628b8400803b4b0c0358065004a00740139569065a247c35f915f110e2214447881520c2206c41e915d066a142c01488b3124e049c03488e30a8e016c1e0841a80b71afc452806700ca016c976892f0b06253c87987130b3a166c1b8924b0ed202fa034c6bf0a1600a4297892721a624aa013d2c3004e01a40328f81115201a4032915d00522564136806900ca0cd445a811304d21164114823d12d61a1c4b148a9aad20cb44544027a5860d940348065004e09a411e88b8804f1afc8af8887108601ac03288e9004e23dc30d841b00d201941e091e30bad00a629f8028a2bf01ac03293d10dd1009e0358065004e106c8b48459188539a638383a283eb07d4734448f891e457a7afc51d021e3d7a8c2c6b50ace1f62852c563214945fe19586ad0a1145c60789170a2f311d41fc4dcd8c3237328b8c5490351373635d863d1b9945ae1e09114a2d301a40328268a2cb02a4038515d80d6019420f4f318a1e3cc2014c5290a6e00a28a9d2d30e8e57e28a7c5450a621504014514789424b32889c63d0ce1444606b9182a20f16c430a85d0a20b159cafb4b5395164ef45a951038962417287cca9106ca2d62873c6af06a255ba871c389299d295e19a8a56a1770b2c73950b787c652f2312c6250ce142c608795f896f353945c0850f16f1428e5a885191695426672b8e790ad21e225b3c703074511a61ae8b6680275804009846890673e44419864d88ee0aec336864c989f1af4627507f88e6112424a91d5012541b629b856709cd418e82c84e4a0974c0caae425985a60962824cd2d1a5234944c28cfea04b380427150158e4a31227f9c1a509724d2a7f8d0450cda407a7eac63721113f1601e81c123353e4623b866d09353e160f085ac876f20541db4f838dce221c42e8dcd051e189a7bfc4611919346e35d91c099ef0d841ae8aac99af338468d8cf70a1a335a7b8c365184d0ef60b083bc9953143c65444bf836212fc08241e583ca0d34aff4f6f856e03648538f3a8c4b111c3124dfd8d6a37f2758c37f06a534fe9318eb1289934e619289df022a282a68ec36515091eee3dd8ad906be2a4a66dc47725ed2e9669c8d3f0c2a34b25ceccdb0a3634725cacb9d174a18545ca4f6387aa250a6bbd09d0d9934d669a8d769ec31ccc1858c5d07453d7e1e3939308a1242e1a2890a9ebb129c0d18c569eb714dc48a84e71df23d6625a81209eaf12d473d4f55ab321aa483c4f538a7e04e27a8c53f22413d3e0f381b68ceb123433a4f4d810214cc7cb4f4b895e04f42968c1b1c020eb426f4f498a3248023b2c3a70ec93d1e592851915fd3c7e78f81611f093c5e0af8f169e8b4c7cb098aff021a2fda79ac02d004604a2794c14902093c56a948f149e3b08d411d80309e2b1b7c8b890a29ddf12bc8934a3f947e5714087810d17e928fe51f89e1022a283274acc750c3231ca186c30d14e939fe68d851b19ad39ee04d81209cef09945b082aa9ce71a8434c86a70d5a58da5e7cbcf06ba0d9456b4e5381fa592a721cf270abd38be7178e3397860d8454f4e2f86ca0d745654c4f8d7e1ae46274e15989a1b2c6334e0f894e50649114e01823a047c01840d1839e03426a1c6c11a85251e30a8946834b1b6c0d244c185e213026e3c2b722f11d260e787489b2f0cd48834d9181be4c026c6c0d32aa528260628a089b0711e495c4d01888e58ba2cfc53f0b3d33ce31b8e2e8e831cc43a0431d8ad20c72661c4751be531fe2b594f298a31c74ac14c3982e642a261bc62f1c6530d61969596985b330cadd4c25806a412a60dc52d2b21303e2a195a8826706ec0994993865e264a600c52921312506371894097e318c41584bdf895e56325e6c6f70d361a8c32d860f090e1be4856957701690e361c69566976f01946284aa985e254ca504c387292d27160ad8f3492871594a9c49418d7233ca13dc56904f524fe177941291133dfc136483b81ca323241cc0e5013d0afe2ae82be903f015487c40d181a257923e1c121024a015c88a46cd83aa55ca047c293011d19661668ec88ba7194433d448b8ad218cc1f1846486770f1c28c90b08673147c96a9108843b4c4c375420f8e8a17ea0bec21d180205f461c86c3041d05f619c8bdf02fa30dc366833b1412) (ReplayFast.packedGroup 6 0x558424380652aee38822a7d31f06b6340c31a823d0bca0d741f593190bba286a0cbc369032d0f6698f835b272a196c3a183d9142e2cdc30c8a07171214742978c730ade153c6198bdd181a18fc213948b209d2e261ad9395142e2cdc30c8bee966f0d6c98f8a1707b24e542a78c2f187a14bc639856f26aa4f6a50bc3d906b61d0c9ca8b9b0c320d8c1ae836513e215bc5888b370d7244345bd823d171127c64f8823d142d2e6e3a1931f06ca277c5cd851d15f52e6e98f835b0e860f641b2939506c62e6c4ef86bb06ba1ba4443888510ba41845b78cd919a63a54176915a96df1aec374888520c2221c42e881502264a849a083c1045217942f086350d562e9c5d0915b16dd2e6e3598ccd17361be42b08c7d8c6a3a8a639c56f26950f661ad931f272a0f6411e8c730a0231d630c93be98e70d6c1ec823d263e4e546818619097d0f6698f835b0e864e5432d83d90c3231cc3e0817d18322f74619863f091a04943d68fbc98e70d6c9ca83d90c321d0c18a86df06ba12fc31a85e508fe0f0450b8b892542206444790fb0982322a5c4c6350bca0fac2ee8c72942f18d42f283eb0bba285a25fc36327d10f6698f874314b64c7c1ad87c107b21aac3a18b890c6a179423f83c1029231d45f984bf18224d54a4244bf824a12fc5e74c7586b62e2431a847f02924c7c1ec86ab0e864e5436f835d06ca32f466686bb0982286c63a910d18f932f609284bf15ad2e2698f85df9a0614065ac836715550f661ad87c1272a1accacf85e107d60f646a685010c32177c1b1817d17ba30348f08c328bbf375c5cf8b8923c22e62280c35b0d66177c37f86df0bc20fac1ec8b710d5e54944ac824f0f823534220931f2b3e1d0c9ca865b1bb614046668f8f1a064d5252dca5b197a147c51e535597c205f42138c109a070d8c87c4ccd985e333469b8d0326aa29b26edc35b0bc21acc2ef86ff2a4a256412786df07d60f645b88ddaa6a708fc11b80308a77247c29d534b87c6122c8568416a6831ba444388150f924d0417e53398b7e1b7435992910c16102499c534581f25222118d2c70e1a1c14a3282310b59222e07a888aa3b317842f286a923b1177631a91412b3a177434e84c0a6731b74ab0957700ca569a118c40f04614cce29794708a77380429d532f81ea0d52992c2531f014c3e43c85290ac64c3a98fcf2d06b54c66040833304dd4c560f685909e073c0c14245dd92b23b6c2ee50fd83de43f2989c3e70a7e4b5a987c1ed293d4c2e29995c6a607121c20d5301a6e62bca97cd55101390fce079812100aa0fca97bd397055d4b7e36f84af25594b5eaab85dd0d52170c81243f38bca177c1f98eda8887110c9c3846686571b64a0f90cf0655497e86c9522995b497cad88caca4b3490405080a5083619ec011964e995f490405084209473496465785171471496628e850f149144d629f90b924b24452899cb0506ca2ff2410c36515a1065e2508821226644d4083812d032d28de52a8519146d4b563e190b8a59315843874f9786f253aa73ec2072a110d6e7cb92c906b60e041c28e7c86b753ac1ad52cd8a7e43b2964c67b06b54b162408e42a5871f74ab852bd84160e8295cc731061619e2721c4b10ac6390c07a855ea56b02e405e8590a56702e4a4d52b1a206222a956c6b50d5e1c0427052a98d6a1be425886aea5470fa4210804909cd4a7640a94b0997353f465c52998d5213f43045297ab1613827cbc35b04ae3e5c196845904ce57f402582430b8e486a7cbcf9706b549fe93f89ff0a2e2f9a93fc50f0a3a280265bccb70a1e145c5204f97865a116480995fd00960cb412b86dd01023e5c12152438962490a7cbc02b05de54f26cbd27f16651d0e19681450a6602043a18d971f2e07fc065840721d94a261eb8030a50b0d944ef435b86b64a14a8a86170c3649c28a7d14f01954a161ad861b24d933e64d48cf8a4ff0d94a8a527383de0e6a938c365166549be244890ea4db48a45e7526997e6114c505525d85da0de49a2939ca3d30ccc2978081040e3e5a20ec07b083a0164134435b9ee2186492e91e886570bb41c5832b0afe4c340a6835b00564a12931c365185549769149225a44a497292fc5170a1e28da92ecaa506ba2b42642cc2b06ba321292cc3d71c01495e1768355261a0caa8cdc3852335490e35a86f927ea362291ec07f04d148a61bc832d273548961b0836517912aa6554953ca437095ca3052059b2e032a8ffc51325d547be28f888f107a44228f5c40b183547a661191e386ca2c9a7b8cf711655477658d8365182d476638684dea3ab08241d14ff19fe240f2697c3c11a5d47060f995faa37f57c433851bb866a398a8dbc3c11ddf149c7774401840e1002485c90b28ed46be9a1832aa34f0dfc36c890f248e45528d2c0e50741468e13994a6a3430bd4a8c519b865e533a8c5cebd0e3d45de420885b294d43de2b588e8a073295c8715031895e43da817c70d05613dde0ee81509eeb161c0654f739eee3dd422484471ee53dd6817844d1ee93dde7bb9039089640c28b4c2b51ff1457ea1e871e8cab15fca1b8654a2bb0dfc39394950e3d453e10485aca1af24340da82f521ad418e10480ca803b00748314909803a2422871c01d21c5412e00e904aa04b00748124ff3803a3fca7a5c01d1e95207e00e881e9e3b007478e4e01803a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x312e08382fb27f642923a3d135046a38820cbc18d032e49c49bf419781fe06346258bf3183a2ee455586bf1b2e065c6018ae1141607cca0141978bbe18dc5e786bf17e61464555881318223d8c0cb8d3914161d1c89c419781020cd471095a5047630f40cb90d29b2f06346258bf3183a146407f8f7117722f841e38d9715c234e450584d30e8f1d1c83b4d97831a4be47b84c4b831a3dc46258d97031a03fc1b28afb15822ce435f85b326723b8c2508b089897063407f8f7106ca2bec5908ac10a321afc6258ae108714e865998617165549c693886172669428e8518367153a1464551539b976214645d653998a320d949ef4cbd997a29f262cc0ff18aa185c62c5393831a177a3a5ca9d155e2a7c287874aa7170d9c1b08b4d16962d1c521850f0e661ba44438815074257e410389e8a70f14642878bfaa10f081c843537faa2a309a9bad37517fa145c5025375a6ea0d9458253758a2e0d944ec53739806145c505535d81ea1f0a9a9d2850a2e0d94584534b95ea57e45824d97831a32e47b88a5b0c2e0f946cb529d982e308c5f68aa507ca49ac94e8a048b4307cc2d043e58db60f9299cc617031a49c436d836507ca10e657d843913bd4c7e35f83651dfe2c6a987c63f28554a760f9938a989703fc6258f710dd20d944438afb16422ba494e8b08a5f32f846018bf3078e3cc27f9cc1d0a26300a1f2c40b0b1a51bc1ea83e5006205047f952f797660d9455d52d7983a14645f94c458d7a1afc6224c4b8d7a1afc6254e7b87ce1d0a0cfc19f01e60672670c3e10ad618dc3e98139096a39ec2374cb999c2186c65c52b98a524252950c3e728bd4a4615b8f3aa503173c9405275923e2d5c090803107ae00725abc53f09c214fc5ab8e00a46b56148524f6188163d828f7cc170a322fb28ccc6bf0d76314a0c6c459031940c681890d7835e157a861c021046a53820d6c02d003e3a4c4b1827f035a032a827c2f50976051c0d68104a0631ab4aa74cb9a74a32e2816c6bf2769311e35d8c469fbf0c5430b865c9f7b332428e8a6899a3334428e8a709f1f281c1b289da9d2b4b04a0e4ddb99a2146468c4a37836252d2028c05125f11976b0b8a36859f020419a82ce831b1cc485e818d16a6185c25f42cf84de09b432e82d1059e4ae25b9d54316e531ce36d840b0a5212bc65a94e2906703844194af38a3a2bca59bc35f15311e961b38361168d195e5a28a96831b3cb46ed87a501fe1cc46398d4d1d2a2a5c53d95d3155e1afc1af8657031a2cdc4e54e959bb61e9474a836718e62d441b08b47031a27948f790769d2b03fc5a24ddb86ca1e946398d4d2ba6376c1b18a9506ba29fc74a818d13913a5639886bf166f41dc28f8885111e418441e8b3728d5376e1b280ff199931ce3988537220a159c7c2955b0cf608246394a1b8a7e44523d2c7a514364f2259bc36927961c5250dc7a5108f0d949d047a594362cdc6a68aa529d22a6c1e3817d1bb63f7c4248847103222343d285190a3a2a8ca6d89ca9bb72a9453d8229155e05f46ed851d1396388619a92349bb743ec14a888710ba4f2ca534b3796a6286c59b85190a3a0d9c5a894db13c92cde59b94e9143605f41b383611bae2d1ca6b818d13d12cde07f8a1b168a388428e82291bb60cd459b4e2196a608a435f85cf06ce1ba4443881509a6043c4f483351bb748d459b4b4586ce2d1250dca1b1a9b193c33d4a1b86ca53a450d8d4d16a64f8487d8363110e375ca6f8a8e943703fc1b28ccd0d7e286c6a6c5190a3a574ca6d8d0386c6272250dcb530b9e286a666c36314f923161b28a95118a2a121dac6db076932f61b193c0988f1af435f8c4699174bdc15644bf897e4efa63ac0e5055d31ce32880ca831b06348164bff8c6e37f24d4c9a918c92e6e39986d506fe22dc2b9871f1713079c86b4b6f8d6a40c209ec52d095e15ac05f8e0102792cde1b389e48c1b097430645718ace12c42af85711215286e17d910a942f0d9c57749f193e20d7c1b0835d14f527c632b8b4706ca29fa32bc3670bbb0d8c54c45d386ca29f2280c587071110e6089851d0dd24d0444385cf102a4a820c6c73114ae174c5214187830e06341cf43f381e658f21ecc3dd297903fe61a80fe871f0c5430c8a5a861f09bc187826886b70e3c32b927481ff0d6c98f80ff07e60f9c3a183d9087231d4280448787ce121a280c35b01fe0f9c98f83f30e8614021f9c0ff263e0d6c2ee861907e60f9c3a18439097d177698f80ff06b60f9c3a18d02890f14dc48a91d9096612d49a943f381fe0d6c1ecc6df095e0f9c2948c012bea476486189150e1a1aac96b83f3261e557a07fc48707b24c7c1ad89f10c3203fc21c8bee81ff27c430c848707b20d6c2ee8bff186603fc9df49f1890e4c7c5f9835b263e0f642438c3d1806140407fc0ff0e8517761ec931f08720d6a2a7c1130a3a3ee43378fa0890f121c2a7861907b20d6c2ee89f10c320d9457b49f182aa28e44a086e9110e20541b192a10f720f045c187438c6a46622eec5dd090f153c1ec835d06c6186498f835b087227c425f823d263110e6a1486dd04ae4a442439577179a4a4c21c93388a9f4c7c1ad854f0e86285c28e836306ba0d945b78b32942f4c7c3a1854f07b2336466993211966145c97547438a9e17760aa83d9263e0d6c35986dd0b7e095ca149291179a) (ReplayFast.packedGroup 6 0x2f2e23a8df697834c0428c851315dd285657c95f9160d284e509850f0a3a2852509ca130a2e31ba4e7c9cf0a2e2b2a5bcc10b15ce22d457c4b4b8c6e572a59bc09b00ae11ba21ece43258a10f2568c25920852a0e8c989331119287e36d840b095e14a4a8c4a1782b23f724e4c50b0b5a0962462d5ef0835222e20586db095e32d484a47a5847a09ba280c5011bfd1d2e1bf918a88d311a45a5835f178111a61b184688e8f2bec58491fd13bd089e12882268caf48042ce81a7239517160f795fa89a7159c6394453a9fe3372202c63f262d0f562e2840507aa12f4abd443b8e4e40e221ccd2b0c2e34da1f5c3f7082d053e0a7900f096a4c121f2cce90c2e33ba1dad5db14c906366f781e92ad5042e0c680ff02160f941da95d72baa121c1f584390c32281c5da8aa717de1afc1b3836125ca2d545e58c0d0c6a15843bf43ebaa0a0fac21d443987ca06341da810b2baa121c092817d155630bc5f98a0b1a72147421c8c030a5e15e461e865b0c8e3f0221cc18d24d10ed61f2817d0216063407f84390d6602b424383b50e8e16f45cd84530e9510ee2a180810875114e05683b5090e0d9c5a58b4d09a6114c4f244d3815a1ccc07f83b52896121c2a190ed14ae10249c543b58b7e1acc999852f0db6102c1da950f28de097c4ac92c709761bfca2a86ae88730f940be810b031a03fc3a3861b16a62ecc35f91bb140a10e429b856719c231cc2b88bdb1e36522c5fe8657181510e65028aa517da49ac28e86e9110e205485884d308722ff23a3c9a90bbe2ee48dd8a0b0e8e14dc2b38ce118e615c478d948b18064d5428b8fd88e8f2aac5f983250a3a1ba444388152162134c60184398782543a1f2c18d06ca10e41f2854fa7421864ac943e588720d8c1b2818d01fe153c30c83e51519153e1f285de887310e408585370ace4a8c1b280ff090e3d6c1f083d70a9e186c55d8b2915c646ec63989d90ae251dc78d8b05161e195e28b943e8a9f10e408584870ace063407f85df189646ec639935288730d8c1b2835d0216063421c854f0d6602b45478a8314fe2e6c54a863f0cae2724a828ae10782231232bc51d25d5153e30d836515ea46ec09289d90a9e15442978b0488730d9407f89a90bbe02b48dd84388ae342e49ae85708b77082480a80ca844f0a04113443b840e0cd4843819f025108fe11f843a887310e459543998e66081c13d4197995232cc28e8a4c8217065c30c810b073216ec1f386570e864efa32bc3e711565304a32870d0b7a0f9c11f823724ea007407b888a8b7b1e9459b8a7a8b770e640be810b0d6a065c30d861901fe305c5528c2306c22d4c5e485bb17b637e42b588e917fa30ac31f91fe8b772ecc35f848d0b7630acad28eff066a147c50245bb891a47849878c0b17fa158c3a38c728733042c0cb8619073216ec1f38743097d16ee1cc81970c3618648f143998216065c07f8399269222aca60870d2bea0d941b18a851bae29f454486cb0a2651e21ccc10b0d6a065c30d836516a62c6c1cc848d0cd22b8c6fc856b11d22c148ff8b2e8733186c07f8abb0d7e2c6c1cc8f0713b10e6629f8ae1066a4a0c81e410b832e186c30c80ff02160e6461193bf07cb33cc6cb4399832e042c30d861901fe16f49a48bed182e2ecc5528b530a321afc1b08637179216ec5fe929d07ca19bc0928a0524d636b497281f31f3e302c7c58565073249922ddc361179218dc28c881318163d8c21983c11e6110ce2b2863708de119404d8099086616ea2dec10b032e03fc50b85bd0cae2a5c54d947d1545195e1b38a170b7a042c0cb80ff015a375c32b947d16a1285e0cb810b0c3603fc5f68c1717662f6c28c947c91cf07cc76e95fa8b7b042c0cb8a1717d614749c38ae11405042e0cb861b0c320d945bc810b097e33cc593410b96f211141b1836506ba065c30d80ff2692287c5a98af516362ca45688cb90d7e18dc3748887102a042c1f2926b26824b6c900822907822c3c15885811286026c04c85bb9486434a085c6bf0dd2221c40a88eb11ce2bd4582934b0942430408b810b1dc616f42dd946696f30d940cb861b0c3203fc5bc84bf1b2e2c9a5bcc36306ca065c30d8b79197202b450b8a889973063465c4b7981fe065c30d836506c6287c35f86e9111e20f45bc80ad1bae22c45444b7986ca065c30d8ae31636123498f4a1fa5ee02b453e4a17815a142c65786e30a32147c50b83b515c251c44b79619143e09848f94a178a26146450b8b78997332e4570865c832f065c7078cf32725383e0cb818d01fe177c0568d97847a42146bf86d39cae47120cbc18d032e365c60e937f15563d9c7078df907c2300c36990571df2282a707c18d1b2e4dfc7b381971c1e177a7b3cc1d1fe6147c5708a0a9c1f06345f08aab183a03fc7078c030a5212bc36d840b28e22b84a8c8509196a395c07d908d1ecd383e07f818d17721afc0be8e0f14161b4e0f986d29c1f4b343a383f71c1e30426cbc18d24e206340cb85df06ca2c84625851f0a26277c5708b08989706341b28b2b167216cc07f8ac10d7e1ba47718887111e127c421878518962c2429486db08165364a388ae10a120f0403689df025a471c17d816c98971afc374888f0f0a221c3e4884306ca2cac59c85b31dc623e447a84a7095612a458a8747250a04c4625935702da05ac117822b2221)) (q (ReplayFast.packedGroup 6 0x58f41904e63865e398a09dc2070275397e1009062999b0ac441d83a296f709c468d4b6da85e2db25a7cb4f06ce2a82558c36506ba2ac25a8c365199910f61a2843c814b029431a82b11afe02b4369423f8e4e0dfc1d0909f03c224aa112c6350d661dfc41d820104120e4c09b8e5f1311029679685df047e08940528b512732211a5a8c0a5047e0d941b18a7d150251f454440a5844a08fc85180a48b7b179455140a5847e042c0528d950dca22345a887452ba64a6454d40a5844a08fc052810b0d661b8c39385bd06fe22dc4668e3d024a151c7fb8f7d1f7e0a7c4f448cd86fe1b5c6ff8583171108fe46685de814b029411f9166919b08944668e21151b340c28e8847908e4f22466c10b119a2a349f3836506c64d8454a4a8d919a089408586b327ce0d941b1835d14fa29fc1728b9b0ae615e45468aef25952336399822502161acc0be8b7b1b2a1b945a88aaf14f6542c4668299053a1ea47b54b7b8ae62dea950cb4915353e260be863b0c7a1c7c36a93be96f74f9c2de8b9b06fe15e445b857f289606d4372801f005a221c749881510ba09c4a2691bb16f630345538f891a05089695082250a16460a681d29d06ca340a94ec9e506ce272a112c5df23b20894924810b0dd622343a28b512ba64a669cf945b27b92d46442906127ca0d9493842258bbe492411287270962158c1f385e1251a4294355869d0b864beca1a82851d61089608582250dd524de49b85e586ce0d945a84225911e20f48ec83e70bca178438686a90d56139411288b116d72dac2de527b9056511a938d42f02f949a66788ae6a3b30f9c29b91d8a4932d249ff8a9a96930d9c5a44143828655aa923c36515d946be1b28b5c94bf146452f4cd9855a1ca405d828a99ab46bc1aa4a7794ee147466a4a7799a229cc68d8a7699ab334466a8d1b19b147ce28e8a72a0af1ccc82b51e38a3a22d28bbcf5f0a3a1a0c45a51098a2a442264ec6e5110e205445a8aed193a48bc5174f8d8dee38ec20d4d2587620ee24f7c9ef1f1933fe3168934994b02e4a1d4c5d8f5216b241cce5710720662624cca519fe109c6924b81a2ee481a1dcc21b07712c0637b822305952bce393838718912bc6b0c851f15e52bbe5808aef094e2bc2581c1f3111e20f4afd427b8a6e09ea2ddc5bb18b9275e4eb851f16052c0625184a116012c0e28b8b0293df27bc28f851313d527be4f78517170124963918924a3ab3fb41d04cdf82162ca445a8ae694b3337c28b8a58a38f014c15851c58a7a43fa2c9d51b0b25460e1f391d89a7312ec69c4d318baa471c2d88d30a2cf4e9c73c80a3014a09a405d802104b53d960988f64a23f331c28d8d12a2231cdc2d64ff39fe60d52568c54715a14306a469310a17716c42fc441988321192629cc550c32314a858c3c125e541e635f88b4a0ef492c97542259e360894a05807920df03149f74cb1abe219ca1c7c6e9071e1b9a0cbc197196137be244859494f333ec53c813118cd332ea968dee94df29bc9908cca877f1a7c34e83be974b185446e4a6f99b249ec66a47f994ea29bc3fc8a66887310e45d250598c2a29d282bc6f925910e262be8388a08b433c13644398872186430d8d2094bf147452f503d882a09b281cc24b07352e765ce8a789cff39fc53a4fdb965e0d9c5cb4b7b95ee0d9c5bd4fb58e0a3f6a7d8c48901953d0eb1b82aa872302e41c84a179f7e285c7a14faf9f6a3ec47d75015a83602d48b3911f272d3a363828e8d0615403e9ce83791fe74c341904fdb86160e8c39b834b0555058680381611f8d17ae7ed85eb0bda40da7edd0010bd2402a7ebcfdb1fae11347b2418d831a0e7a7f6c0bb018a082a7ecd249240d3f4e01b80350005321e1368c8707393f36648839c9e6f55b479b4fcb8e664752684c63f1a1137f63198dfc9f8b20549174fc18c6e267a671ca4f19c607cc5854e29819238a22ddc7270afa16b47c283930b753176393857d299e31742d64e0f9a6a383a7cdcfd31f9a19b47e54b87a7721b9a397c567224e1cbc20b8f85222d1e2e4fb8517170d09ee39283e10fa61e2c09c906f04f53e46421885d2202521ca894f8b89623c1c1d7855e9ecf45d488c90589db70f8485243ed87da41e408e811f1db5123e1e1848e91c718c4a6448a791c6229a682c52d095e3412256c4ad058109ee392827b232a060c2b98f6708cd0b0676395131d4e0b04a344be7a70e2f9c2898bea9eeb3cc4700494386d2250a20cd2c108313d9e85684189ec716cc2e894270e79250e4a190d29e630bcc1408f1b86b24fb403c4f07896254da3c5c7250dee159c09c91210fa60f846fe84b31f0a16b43c5909708cd27564e9850f13a9275e4eb851313a93b764ff8519140538561e08e149ca718cc721c3dd1285385624f891484e709cca654d39a1b24daa5bccb79165128f669c83251479383e32d90449bef4e045ed4dd78b123dd25dac6d51769365e7df8f4302c63fb269bc9d906ca2812678c36502f933be36d92988677146419d4ce181aa3f1266ec0e11f21336e35e8e14811f033c0474bcb81be2f2a403c0d7100d32e626b934487b317041ec434b869642ea659c31b1ca531fe2598c7e86630d3c923420586620812654c4732c0931be37d8f9a87a301748c141fd80720f42069c0d303f9091e323824698970aec66d438d818a0e3251cca3919e1) (q (ReplayFast.packedGroup 6 0x32745204401a376316c3728887102a0054200852f0ece49ac9a5836517da47f45fe4767811a46ec200852f18b61b9444388150ebe1d1c9a68c9d27562bfa3a3ca3d192e1d1c1b28e62880346ec0928015080249ac7df4401811a46ec62d86e5110e205409284010ebe0fac7a28fbe87d7265c1e085b10dca2234428864107d617da3afc6d306ca2bdc6668ae48da72fbc5ee821c8803049451e8fbe853f0ac436982ac8147028c5a4819fab4a27c2051cb49033e100428580a3040e02040ce8ccb0a0a13a4777856f28363cdc7fa8feb206a40ec01c80d70ebd028e200819f0146316c5a4808d1fea3de43b386e7110a41842ef8d03053e145c3c5883517051d9e2b394e31dde15bc2bd85771ade01e4ab6941b1fa23f8c7f5903b00be075410480cb207e0acc2398767204110060cf8b490a6e410a0cfcb4914ee081c654850b0102421c0cf8129004232442004cdb8c724612654c08d002a193a5a4c335011a00543998b490d6a159c29b862904120e4c65492a316ea506c05a86390b1d2dde5bb836324fd32a631c92b696930cd453bc08d002a1946546864f8bbe211c5a98769043a2d2497e83631535023608583fd29b6023433d86510ca624d438686550c9e142c84182090155193e33d863b011a194c328864f0caa0da48328a770a6e44141c9904294ef00540928fdb1e8a29dc7c98fbf045a14bca258c9d17ed19563998e5f074102361fe8733011a19ec38e865498bb0ccc7a64b8f8ac63e2a2e3c5631e0d089e2e38226896713a466d40bf896602fa5bac5671eb50cae2bc832a92171ab495848a58902242a21dc33508750f6e02783da8e5f46c487341758ac605d2301c3a91951089e17982268aeb0bd499742cfa34e4e72035c04f00d509de0e78602848f1b04123408d811a09dc1678d030a3e335213bd1bb0aea0234285867b0c7600548b3848904ee00446fd8b75172e29dc5d18b8f0e5e0f044524575811a19ec8dd850b0e62158462e863b0ade420c2ba8209121237ec008878a9ecb2d3c1b18365150d0236167808d1d7b3af4699c363281d023633d808d0c761cc4832836907423fb484f8664811b316c37288870cf618ec04691671bf634cc75ed1af152934ce42e836300222f9460a817d04e241d2046c67b0c7600542b08e7d0ade15d492c815116a6316c3728887108637ec69983c1011a2dd49ea8fd6811b0d8c0468a0f177a3d94603408d86c60232699d101255634ca66ac5e52ba517f648786d9070a1bdc8aa82ed273a466c13f890d047e3af415887090bfa495c2c18cd4841f22341078bbe936f1b9c443888d179e21745df8745136e05f2410d2bf121e0e14393857f10424554a1b8908a57f2f6c552919b140a0ce460b85790ae62ff40be94331815498ea1b80caa48316cca5051f38c7617ea8a3c50f228d47a6a3986eaa3c70d941ae8adaa3b30f04083906c914f210c453510d802a49ac8c98887102a1ae41b289d915ea4d2c886856f161d39361b28e4c90430d744104a5994b2144c28f8a4a872302ec1c8518393ba145c5834c9b9672577c57d4c97992e57e464d513d8d1215321c8c391074112b69d492be8787210c0be9101240e01141e085b310ba0f0c82b833d204a3074555913d128a05f442e882b26aa3044256854ca27b158c50d88791416442460150a3a3262234318907f8e624ea446e5079977e37a419d8e0ca0af21745e790258c7e18927e1cbbf2326221c40a86b91bd222d4081851d1c6647a47bec9cb06c227ea731cbf323c6282a5dfca9b06c22efa58dcb1b1656516c5944ccd878e549c45a4caf83624b525eecbdd078e2fba051d2410f52568405190a525892f0e9318b2e96c70ce453d48a7878e229a53bc9f716c62dd45bf851d20f129be1e385d6811b2abc0468be48fff5544051469381aa41fa2e1c9ab186514b60d88f8a862b12bc296902484d74ca40be42318d262c3209dcacb06ca2f0a052c33320850056052801506f227c431a90a30559005609d801507ce029419687430ffe27c209dc0150a7e460a00ac015014a1b8c09d823126324e5412c4231802a029411893191e5a1b6439391d5231508c609d8015014a042c1188315065a3cb452d865b208e29bc320863d23e504ee11880a502160cb409d826f06164e347be4231814a0cbc04087a504d64eec4f84015802a142c8c180150a1602942e183851e5a0de40858a770b7e1b74118959d195e081c89e8011272a2dda53bc015014a170c1c28f2d06d2042c7318ccd0c6a0ab413892cf14ed333605280150a16170c7318379021644f41968caf024a3f0c66645c3814a08963998c82802b476405286b3002a150c2e18635044a0ab482b954525920e049a752c98e660e8405a82010b5608244cf45c3814a4b242e14ccd93d23ea22e1c015014a04ee196826f061657b200ac733014a04ec31a8225055a0ac472b80151b360cb46668763026e170c8c8413b814a04ec964c37913e104ee052813b021602947bec32d04ce32bc8678f7ca037159c3998379273a0e841009103260a4a5c9ad42258e6618d41588379073a08941d047ff8df60bb41bc87ff1fe61a744bb4ff385da0de48aa90cf1fe53df6092901b1fee3df47df829713d14b1639985670b5a149ca81443d887a429294cc4af0a5a1b7c0a2949ea1470e041bc934ea0c70de48c84f6baa42) (ReplayFast.packedGroup 6 0x2d4c57a84cf215e4e1434482710b86189a1e5c6e3011a0d9457886eb110e205409288350796491c4538afe879700541b283630f162fc472b86310dd6223435c83cb20fe2be21e5c6eb110e205410e88b507960f1408993e311b24d04252822b1e463e8c06c83d08f171e2c42345bb8216365400a85bb08b22d4a2ddc6e7111a16ec3188767a0fe05f22e1c63b29ed124633d893507d7219c185408da376023407f801507d620841f5808d065a03fc3998015073a0da41bc92cf19090fae0468c3509220fac046832d01fe1ccc1ce836906f21d9c80985c3259e478a2e1c17d128248ec8e489b7110e223498e8bcf10ba2efc3a285c28ecf14dc2b387331dde15ec5ef907d07ae04840798f150aee453a248c08d186a0fac046832d0e660e741b483790ece404c8f18bcf06ba0d94248911d15a51ee62dd884706ca0d8c546878ba5fa08722ddc571151a16ea3b3c0ff1f8615c21f5c08d07d61d7e19689a713e116ee8c98887108e4f6495043eb865a1ccc31890af031b0e747e590c320c50236085808c829f081c19a87330102150c0c640a3878e442a046d1bb07d6028c046801509a6053c7b88c450dce221483087cd0ebe0d944ec8abb160a2ca417290eb285e0da42dd8bc28ebf3114373888520c22a940be8361285e2f24615874786fe16ee2be8af30ca9053e2dd836506ba028c1f584d3029e15f457985730caa0dfc56a8ab1159a273c56585b32a2d053e1f580a30b760d942698567189e1b9c44388851086053c285875f2305053e05183eb09a602342dd8747189e0d940a78b3d158a16cc8e48e151dc5053e373888520c20d940a7942f13b9053e3738887108622141b285670a6e053c7fb8fdd05f23d8c55f8131160d1d1e1b2856713522b0437382e5110e221459c88430ecd16ee04680a307d61ee42b387470a6e16ea3a3c4d3289605f48e485b30dce2214830888d0e8a221c42e88b30e8e145ca178a0e8e8f134ca25817d23921b9c3a3878b141d22ce603902517ad1e2e269944b02fa47243738747177a1e2c60347478b6622343a2888710ba40943a34881969a0d9c54f47b989a64dcc6018a0b17721e2e0988537029e3f723a3c88520c21546a17926887d746ec051808d002a0fac3a3878b06ca2bd44ec910d0aa22cbc2bc8b048f1749ac5f68a0517662a9428e86bf25ca2204605856f17f91d1e328828d0e8e0d741b2878b0afa2bcc32a837f1c9a37d44598ac68f170d943c586b926c91e2e1b286e7110e2234421885d0e8a26ac3dc878b15f22b744e18afe8f731b9c4468745110e217440a8125106a2de4a0085b31f7e14bc3dc8add204a2bfa3dcc7b911662b7a4d5c2fb240e473a3a3c17d0b660cfc2be8af30caa0dfc7be84010d7e2a5c5d68f5f175510062008de9116a2efa19fc5b31b2a15c437390730c7e5094443888d0c2621743a295890ce20cfc10894d48ae3283c5fb88b317c90fae046801504264cd4165c36515f6277c4598ae88427309c5f98aab17c245dc50540a38146142c8dd801504260fac2b886d30dce221c42e82cb06ca1d1c5948b2715c65204587474786ca1b4c3738887108622142b3850b0e8e1d7e51592068e8f2cc48c191b7132d0b2e10983eb0da61b9c443885d002a46ec051850b0ae205f41658c2317b6520460542cb87d605f48dd80a30a16084c2b8808d0da61b9c4468745110e217442188850ace0b2c2d991c91ec61d1c1e082e30ebe139a369cc5b0af2311a1f5c213014646ec1f5836513561b4c35d86bf157926ae00a8cad221a15e459746d38dce221c369878b8a3a229c4e846d38dce22343a2888710ba2be456e8af7135647221f5c015205a05f41f586e7111a1d14443885d23922f744d5878b0a3a27f2248cdf50a3a3932200cf7d0a3a37a21f5d3ad17d9084e05191bb011a00544d486e7110e22144218f710da6084c1b28c9b15d1084e5f9851d1415028e051828d011a00541f591990dca223442887451ee210041ae8365164e2b8c59491130c7a084a200c6e5111a1d144288c2317b62a940be91130c7a0d84109c5b71a7e373424885f904261e421f5c08d0802159c3758887110a210c36983eb0af2311c16589d320e20be43b349d386ca1bc45988b070ae616c49db84a716250b2e2bc8c47014615fc2b391bb0e6605f48e483c10a6e2454836869f0d5a12d48819111024221dc155802105950fae3758885110e210c2b38c5b13a60d9429b83eb298628ae17c8f6287d72cf41f58b3093a7316c375888d0e8a221c42e817d239216cc1e087470a6e245483691150d5a1d7e78d82710efa5134619474790ba2efc82b85c28da7418442e8843179e274c3a3875f0da5274e4d4856706ca2b0459c82e50ecf14dc7b1475f985e05f4955915b07821ab448a47478af215cc93d46d3987a0d945a04401a376005420086eb110e2054369926b0e8e0d942bc934a8e8f49ac5028bed23fa15e45fe46d3811a46ec20086eb110e20544468745108622143a386d30ebe1aec3b3483593a633344e8476786ca1d7c2d8913b05f21cf42b9857915dd1b4e40a86d3132e1e2c666876713f91e2e42e8bd5135605f23b3c815199a2a6c917857917ad1d1e4d485790e8d10068dd801518b610047c78d37011a46ec3728887102a00544cb8a2b0ece0fac5208ccd145d1d9e8dd808d002a265c515852f269a)))) (q (q (ReplayFast.packedGroup 6 0x4894471837f1c7a042c69b851f06720cfa107c08d002a067c051872716a6477461a83c3233234dc28f86e9111e20f4a369224833f38840518c35033e0234107850b0aa21882107c10b014630d40cf8015091e238c1468af30daa1c9c046820f06fe08fc38f83a1055618ec0f786eb04e2221c447885d107a529c2ce8e3702f9083e7068bcf041e0d741b28ab128fa2b1a107c20f20b612b65d48361152d123e36a872713e20dfc644871f0bbe186c31c88b70c9e1ad495b8b88833f028c247819f07871c9c1e1419f866a067a247c0a3011a1b8c24786210ae212b426746219c1a147c2ddce4d1ef915c6681851f126d123e085857101461c9c046848f0b760dfc1d08fed0dd608fc44782ab107a09c489f862106ca2c745908d3f163d188660c8c1d1a7e05f22ddc5bb1c19083e447883d111a1d1444388011efa083c5df924b1d5e19d4afd82bb03e607c40fb88d1225d16ee5e785bb06ba0d943759473158d16ee81686e5111e35445df448f891e15c608580a313e20dfc393808d0dd622344478851107a15c42ef8937249248b4afd457193e20dfc39383a127ce12fc45b85b30d760b1433d82690c7657722a8c6d50e4e0dfc38f83a103c2082c073923d0c0a107a267c50b0e4e0dfc1d081e11fda427c8c5865f0d421b5ca498877195e0962256c0a3186a123e318829e87870cd40408fcd00420f0a051c10b01450f4607f8c52814700540518bc30146005424783d11bed123e00a808d0146477428f8e211a6d0f460518015011a494444688850e8a41841e8848f24e2309a247c36516350f46928888520c2028c00a8b530c620f2639884ac848f302c109c365161d028e0858213011a028c710824687870cd41328e7716c2027c156870514ad0b2e0ff9298848f091c28f83c9141d091e3108b248147084c165848f0a3e028c71084ce814738841238213091e147c16583c30a16028c04683651c9a277c4eb9229091a2774697888a848f0b2c1e1824706ca2ba49a68ae4848f0f4419a83c301020994122848f05961ae4109850b01460d94123848d10e65474598424796662ce46a18247109a109c4218b1522d64aaa1e8c213091e147c16583d1099f0d944e843d18786084c247851f05960d944ef89db07a22772247c2cb011a0d943774401a71e09bc133830b1cae0aac5b0837923a50b2e165808d0426028c2008e210a16511425786db2026102c65a888b18e642e438692b51efe0ac2200c2130786100428f848f1c4227f2247c21301460f0c16584010a3e1ae424783350102099412284cf091a54740be44cf979e30bc0be931d1a86091c426885126aa2174ab288a102ea3ed48ad448f9416281c2468641219510060468c1d29e205f21e8c63f0b66464c4cb83cb910e223442e87450c490f261b289e287871164165c213011a3354710851f1a05084e085808d05960f0c10983652ba62d048f48aec84270f0c165808d187a30845f28aaf06c2084c5e983c90e0a0c2c1d1837903de365486295fa87930b2c557836716ba02346108be5078630f4109938e87870b2c05183c306ca0d8c8f18aed152a3e5c8578741167a2b141388b190b661afc2138eb887871cc416580a30d6a2f94557836106ce2f4c5ae88c70c621d040be8661182a3eb4213904c8597028c0469251110a418416583652ba60f0c1e4855115d10f261b28363079249444429061110e210c35c83cb16720f442d99401240e09c41e082f905560ab439e87050e1a127c43c84e516121cdc6cc91bc87974944447883d110a41844468745110e200435c945b1d5e40acafd86750bf623c41e543d1a4a2221c42e86b9167216cca00862b088e431a1e5c899057645221e4d251111e20f42ef88b115010f0e165836506c6494444290610e620f0c1e58a8087871cc4928888520c20f2c398808d05960d94ae9836324a2223c41e888520c2221c42186b901461d7c46588cf14fa41dc9f385b32802481c77183c1079208ac256870d10f22a148de84ab218e0dbc1b8848e85974944442906105960f0c9388be087870b2c928888f107a22343a28887014602341e8828d07850f46928888f107a177c4588cd48597494444290610e620b2c95083cb8c6212b2165ce210596428c0be42cb811a340c66a93e716c649444438843240e1ae4a00829927ae111c8134213866a1bac5818a0e814738840468015014603fc10983cb059619741b295d3067f2cac8f48ae28597023410983652ba61b8c57883cb014603fc16585bb0dc6023457880ff0dd62214830888d0e8a005435c833f15ba50bc66f43cb8146084c07f83ca8427028c19680ff024a00541e88015014603fc2678213065a1ee42b886b9232610044468379061624cc0be44cf811a028c19680ff002a3e5c83c812507a349ac7d440a38216028c371808d07a200541b28af10dd622343a284cf17862c6c57144cf8dc602341e880a306ca2bc4375888520c222343a295d30596133c2ddd2470ed22bfa267c08d0aa20cfe3718af128b61da457c40a3811a0f4400a8d95067e028c60b91ef184e28145ed8aa524d6239c5f640a38c36296c51e8bf301462f8219fcd95011a0f4400a82130dce223c41e833f182e47bc5028bdb23822a9219fc01507a219441468213067e05f21e8c10b0b760f2e04683650dc62bc400a86eb110e205442e83cb24d6) (q (ReplayFast.packedGroup 6 0x221c44683c50946129442e801b058252ec46e426b8206009402281751d7a18dc09d8c2117ee2abc6ca86e72392221c44683c1102a20ac0b68c3d11ba18f4619855104d630520dfc09b056105d609d81030e6612b41bf85730ae2211c399813b02060bac1bf85730ae20bac08185790ae606fc02285b306c605d41b286eb20e2174c577888705f21afc43e42eb837e040c2b4813b0df601140128365158a4f8431b8ea30b661afc1729147161a41cc37391c905f6221c8dd887d0a5e04942628dbe837f1ccc09d8045004a040c19f81bf17ee0dfc373888d108e18dc18e921911b906fe0818025008a04ec19f81bf05d61ccc256837f0ae613c42b8c31d071a15fc2be926289e30d9c7b292e507322792256c103004a04ec2b486fb1d7a18dc7518399024a3d146e042eb8b662abc54e85730af22a8454f850f228e0b8c1cc887713960684a0b41bf867e00940818a97175a2ef42bc8baf0a1e1b941cc88871f8a27e209dc045004a15c40df84ad06ca0b9435f85b31c1a0d746fa91e30a32451c771813b0946160c56641bf8ae2009425686bf05d638346f483610dce2f4c44388151056500c0df81c7239644e45e285831c650bae02284ad0d7e16cc0128a99155e2a7427882eb0dce221c43e84a30b062a822b8c57106ca15c402285b3004a2ac41ae8df523c61afc17291470af22b2a2b8c1030ae212b46f486bf0b0e1b9c4438815073215e47be922f1c65161e01283088ae301142d98025155e15e4278d44b15322a5c54e8a9f05d6451a022c02502064f9c31b80450d6a15ac850932702f912a660a84f10a2612a2278c677095337e46034045a7ce05f49308025008a4c9c1b28b1f15f22afc35f83c986fe1c9c3224045820618dc01285690efe011434c86bf0dce0d944438b3d105615cc2bc887716262bbca56435f86ca2b12184caaf06c22f4a135cf4903ef070c8e541758af20e645bb40458de23182012c02506be040c02281f704d615ac31b86b50efe464c446888702da1ae48e483c11266223c41e882b06ca30740ba8c110672282c6828c030a2619da0bac56b0c6e1ad43bf9193111a24cc0b68365183a1ae48e483c102ea0c24682811f1806250c5c24309868a10ca135c103232622341af8025110e210c903822902da011431b893304d60d9460e8e210672282a135d193004a07dc1af81030ad218dc3bf888d126605b41cc8125147a3702022c6b9004a47241e09193110e210c903822906be040c31b885d055a09c40228ea70ad6045e2118788808b1ae48c98885004a16cc1af888d020618dc49988871086481c0fb816d15822aac172873d045623d419e91c9008a2174763828d111e20f44158815088a09ac5908afb0a320f1408b9077094a006ca5c82c084d707dc35c802523920f041af9193111a040c31b89330b662214830888710ba15a43bf816d0d322aac5608afb22b60b9459991472a1e2c220fbc35f232622340818637004a24cc5e7810302db18dc83f402582fa0d940be9193111e20f4442881b110e20ac40a8103157e23c447982e507922ce4930833d04d62c7c0128b13022e2be42b58df9160e04d4a2786ad05e62d5c4ee41178d72146425191cb1e92386c32b92ed0e7a03bc08b83a90f1a16d400d402582062afc58f82e511e6464c4478785110a206c3e686b909e237e41f08f51160e460c85289dd0262041c01290d502da0c2434381f7095612a46e944f1a3262c7c1af8887102a2be428c821d0782040c2788e2104524674598855187aa10ca278caf90aca18dc4ee91cf27c61a1c50a849f0452160415682b11696290c140827f01363f24065843521ad09ae8c9888706be498437d817d020618dc2b487330efe2ffc57c839913ba473c0928fe70a3a36fc297826a8793040c1af86372326221483083c889a31f7c3bc435f899e27c419e835f27ce464c4438843240e16cc446874510ba13c487c435f86ce0d7a21dc6b908750d7e267835f067a464c4468745110e217442184d1151e2a442d9920709e318fca1291bf2b1113468c9888710861ae41b1817d155616cc903843b8c7e3e0a1afd193110a418435c8cbd08760dac1af8a8f22462a42267d4e9020512b655884ac891f2aac6088bf3183a14647a491cb0376167221dc5dd14fd0f0e01681b48207042c1e1810308761afc046822920e60d942d98ae688770d9455943c382160f0a081c10b02060d941e1c08d0452123c1e1817d0b6641c483986bf28962ec42c3843b0a3e27e21e1cd950785123e046822907860cfea2585791b29040e085833f091e040c0468229099e134435f919d0dce41cc44685b30e8a2cf45988b1f24c21c9c36a837f19121c7c8f98b3889a302341148ac515721c9c8ce8abd15621b541bf8c890e3e2afc560863b11ee481a267c08d0452133c35f86e7110e17d48ec8ac8899f08a45628579156e1af48e68abe8207023411484d10206133a268c6bf0dce41cc44385b3114e2be2267cab506762ae2081cac5156a0f1c2eb88490af220640818ab6891f042c54b86bf011a08a41e1d1cd02f90cfe35c808d0452042c8c99073110e1a242d988430f9220ac0be8abf0bae4d5c45383c1020e2be485292b920da2c4c5838b1f09e2111c2a640758e9e01d2107ccd90561067e1e384d081472fac50d8c08811b023400a80a30e4e067c1078b5323ba) (ReplayFast.packedGroup 6 0xf2403f83fd07020e0c065847106d20cb48078597254a01a407f8fa91e8a419431d867b094a10242064069865a28fc7ca8f9f1f4a0adc0708069051a0b5c3e2881106863ea2034c32d1f3e3e940708f9507020bfc73c800304ce10048eb820d1f3a01a413a87a287fb0cb4164812a87933e04112c24b0256049412b8253049e0cb4acb8597254a0ff403f825f0792032c238822506d20de42008a3f094a1246a74808c88033e7c7d28fa901c219bc1a1880f23020b849b6828d21a23e721fec253044a0de4196959704ae093c952849101fe16d4a7483fd1e063ea43ff84008b6b0da47d484a5a4d63d1451e87890c25124651f8fa509220ff433d866504de310c9814491947e3e7c7d4866f1129100691989e884970cb409595970e66165c95286b50a6e159c310824b08020c7c252929709220484079832106d20e041c1914f091212142da8d3501fe4b3c8049021207e22fc41945b5a046402c8239037064e4102200c32d025614dc12b85b500f6097c175901b080227c22dac12b04ae14dc2c9424b8ace57cc836869f096a0fa41af9274825704ac092832d254a04ac2a382591f4e410c07f8a3e82570cb4acb832d049601fc2e9812b0b69174e19687ac8b6b1ad403d85b5049e0c7c2e947ada16639a22dac91f003a1054270424b865a565c19695fd065a092c136431f8d3e16d2125c7ad06f24a9419687fd049609642a381251e7a407c06c87b3057a02bc9048755016e12248c08ff105bd092e125812b8f5a0de41c1812b0f710c66046857084971eb4196824b1b464fc41bc87fd063e0c641b492a5065a3ccc2c592a9217216bc285826f04521fe407f92d924491ee6254858a8f673f3c79e82ff057a3e9c8c380ed23e11eb619690388f1700ac00f82428f1328f47a286410f591de662490488ed32dc4018904b1c5a09223a8cc7519151cf610d82228ddf1bbc2ce46f19836100c70046efa1e24802369cf1d05551a66138944c831b18d4399818d1afd092617882488cef159c7a5448ba692122a32bc6b30cad19d695285f28cc30de41ce448b891618cc1f18e952111195e36e929304ae16fca148bcd155119467f987ba86471b7494994c104ae16fc37f832287db0fb400a464f8486310c9f944a58dba12921cfc32102e20e7a322c85d0ef9189689c90f12211188635682f1252e048427045f39ed251d22f2ca93021a27d22eed3b10dbe3fca102c37904090d161a28c7e8ba7138420a84e48b6b1aa43568aa88b0f30ec30a8c308ae333dc5e8836515b113c604095fc899f17cc88344c5983e34345fa44a98ac612a225cd28709bd088e11182ac895b15ac23244a98962514a252d3b301e654f223dc2ef0ea1119e98e817c849312ec79441a5897200c20a2c145034a12dc124930719dd0f261008954878b18dc7e587330a5e15a41ce83a31f0a0e042bb83111256424a1afc02b05de093ca9e433f855a474c13242eb8fa63d6409c42c1923e2d5a14ac53707c21f4c09c8fd52a0a3d5a135d231241108fe10b8242838f477c612417594be330209dc63f22463e4444e41178d363b4a022cedd0a3a147c5f5401b8216006a012c56907c214dc48a906d0b5a4b448ca846680370094081801b0d6a15ac0ba8637214204ec02286bf06bd011608181750c6e006c2b580450b661b9c8e49073110e0f04114885d055a09c408b8ea68277040c0ba8637003615ac35a90a1027601140128c21155e365437391c9110e223444783c106c220ac41e8bd3281230f446e863d18661544254417580361ad401281c713e23af445b88cd06c605d435e86bf16bd05d60e380450276040c00d89f106c6009475e86b5116e23342d986e7239241cc44383c106ca0be443e8175150a129c54341c78276006c35a8045004a040c75e89f1116e0684466944b0dce472444383c1105605d444090ef1ec905d615f84b1036242949ac804f08cd04ee081801b0ad61ad40128733027618dc8508de523c60c2209dc13b00361ad4022810313e22e6c2b988b70da615fc03c91032162472209dc0251d79006e022813b02ea09ac14a81c70036040c31b85b305821afc839822906fe1c9c11f42c186ca2ad200dc28d067a16cc081844505d61afc17286e720e647244438885045e08ac1e2885d10fa1f3476384a3094a485c00d82c10f661fec21680b308f6476c31342eb820618dc1bf87270b660d9455c851925b208a411fce3d05620e847f6823e838f040c14a8637027609ac1bf872702ea011417586bf124a1b9c0e3888d17e6237431e863b29222fba0e3c63706fe1c9c3738887111a2054415816d067e0f24256863b0e3e37fc350869110ee4284a0181a10aca071c8e5913917f112b6373849391ba22321e4cc1d11ba18ec31e871f0daa306219fc3c915450bae31b837f0e4e4e6c375888d02da2ee446e863b0c7a2ed438f429584d605d40228295108e16cc5a886bf05ca0d941b1914715122a1428c8ee30b06128c5434295808a05d414a8b450d7e04ec135837f0e4e0cf42d990730dce221c44685e510ba1d1426785df1f1219c433986270926520a14ac13b04d60dfc39380450b66040c54b8a7b0d7e41cc3738887052a217431394e91f122aaa135c17502760cf402280251d7a09ac99681030c6e0a342d98025088a0d7c35f836511fe24047a390730dce4724771822f0456))) (q (ReplayFast.packedGroup 6 0x3f9418d87af1f2901f628580670d421ab403e84110a1101f603386a10d5a0c6c07e850500fa546205bc0d909d2019c8028f3901d23f942cc80b71f8e0c6c07e85051366400402b8999104e14842618128816f03a47f2800521361d4c905400581d23f940e884e9200a03344418005016d03a62748067017a02e405d892b1eda380c3a6877701d23f1c1d8c6cd03ca3f82074c067063603f41018e0681b313a403386ab0d421ab48028e591cb63ff40748f6d24e63f940738f391ff60ae406c90070762075c0ec8fe11f8e141480084991c061d348b1917909e60e9480187ad0ba21114467449982aa059caa48f9505da391a1d8cf39006a020c066921e81b33ff49398fe51ff60ae40748f6d01ce3ce401a8083019a13e406c8fc684fb055c7ca80f70f4903a680280e301ca3ce47f281d301d2126480340e989ea201c80040b78b3205a413e8d5480cf22cc0748f39016e401c80280b907623ffc283815502c2059c7728f95200214140334507909a02ec7fd80e90a0e3ce21d8c84d01763fec0748f390762141e8fb828d05360a4c7f78ec91ff113fe2399002876321340748f39016e401c80280b91cb2396c0aa816102ce3e5403380f30a0e13fc1d8881f119d2136802844508921134801928b1ffd1fde22284490fed13464268f9481d302dc8039005019a02e407180e71eda3f942cc80e91ffe113445a81c5037a3e547f0884d00f2400c2a4847309a2244a45ac0e31eda40140748fff089a02dc80380e71fca16647fd80cd12e61d8440888b5093903a6074864d88224002074c0e31eda02dc803900501d23ffc32688cd888a1124435d28b20051936802847501ce3f940718f6d016e401c05c8bcb101620248d98efd0eb621ac7ca829d00120fe427484eb1f8e05cc033429d81c63db40738fe510d63e5406680b9012219340de854900f23f82074c0e71fca038c7b69005089a01045e5880b23661f942f7802701863f1c26181231f2902de80280cd01d240040318475016e3db414e80e71ff63f944668fff089a010446c8ffd201219bc4b3880b101246cc77e875b19860b0c32684e90bd6152414348d981ce3f947fd8083200a033415c81d3116a4912466c415053b02dc7b68f39119a3fec14e8c2491a313a4661429d8e9e1d6c14e87da919f3fec7f788a723be261a466c0b71eda401422688bfa07a3ffa439cfe10fef49dc801464d819a02e443580911b0621ca05bc0e301ca3ce47f2816324164014074900101c63ce40728fe5100e3fec23a80cd017a1d343aa87570fee460440888bf0936165c80489171ffa02dc388871d201617ac326480789d213e44038fc6919713a427948bf9ff6401445ac66f2011058e7f281631e7103a607488b39eda038c13640e981d23fea368c4770da103a62078fff200a11340458e5b1cb202f480484f50cde104c79c80e91166169c848961108ee400c80592c10ab238ea459d005019a4024612866f232d071e0e387da914f3ce4b1c8fee9147104479c489582ce3e52439cf95109a400a428c1c51c0a317a0fcc1c503f121360de8fe101ea4b9a424c87b1fc119668fb8987051a0a4c7f786591ff120d67f080eb10f5058e0aa8c9302c613e41f98f94906713e47e3482f9b8637043874821847a0052400c8011861206689188a10e8a494ca598cb11a1119960f9866490030d9459a47ff81ae36f23fed26b003628fa3fdc6c90d82319a3e9c365162d1ee61b28b2c8f67228c98b47ad8aba26723d2c18b0f47136ca444789940a283c6838a0a8e57307430a8c168de72814503861514151bbe288850d1405161e2c38c28808b01146fc944480430084aba46d18cd2125a357cc630036315233ac10b20c9199628d86ee8cc31c9c85e4657a4b60052328c10b22f5184e08594248bff09048694239848208e401845d39fa601c20bac17517391746357821b020223222dac6df22fd10c638284308a0701648e344fd81fe006a267c51326d112962679330889f16cc8348c57105a20bc42288030ba219a4227448b8c7a2e92238c537027110361b28b228803102c36d8cb487fb042c37343c98a0613f410d438386461cac489434d8da21bca191c473088e226a17bc34d05ed0a2607082dd248a0a3422280a084a700ec03891f901ae3fa2127cf2f1336093c4e281651e49093e4cd8f171e31092e7a08f1f02ce056c7954225a0de06d4a05418d8c6641aa095cfab1f3d03660ec921e80f70cb4034807b01b204ac399848719fe195c0c6867501fe04947d48f450f12252a106c7c1002906361968cf3031904ae19680d902563cb419692a515a203fc2a382590cae383a095c32d01b2403c17f83e706461d0c796865b0256083407f9009208e405c64a8e130f7e40844c7903e82570a2413340d98db20e147b5407b80d20cb412780d904be01ec03f87c1002a04ac112818d0ce9089612b92a5065a09642a3820d2b2e1164707412b8f820cb424383e7123e1eb400e85ff2b2e162c07a928c81b301a40958125065a1e942e584c307ce411410680ff1e7e405c819803b20420364039874f0eaa1f8c8c083d31b1a1114ad08f78841b4a941968650825701a419687a5025619d407f8fa9065a4a9407f8ad10e66094c4f4848b002a19848eb93a7246504ae03483e7214a121c19695970b1501a61258125065a0894125812b2b2e) (q (ReplayFast.packedGroup 6 0xfc20a804d200e4024133866f08224004031847500823f1c0ad8f9519720484092802b01ea42cc1f38fe10c9e075414680d305ba3fe415c82a51ffa077c4cf404180323ffc01f80011ff6402433780051fca07740208f95016e0f9c06c40e394b639fa06cc155041633fc19240b7800a3f940ee80191ffe00fc00081550822400423a8ffb201219bc133804d1eda035410585970686203c8c0936d05c23fe4146823e80df0354b01809080830134855403f80323ffc0028fe51e72099402c803f200e05840b390ab1f2900fe45f80199eda006479c844d03021d3c3ad897306ce1f6a00ccf6d089a010401f804b1fde40242e78ffb130e1e843ae801909ed00fe8048f6d089a01041e080d5000a3f940aa80011ff6099c337803f1fc2076c037849710121d6c049828d0526082c7fc8b750e6608fc76590bd147a3e52037c47508e640046f19002807f19bc22680d5000a3f940aa8001007e260424e90030b2e3fb4188403f889a010406a880b10121f943ad89730126070414682931f2a3fe4092823f0986172c1e9400582aa001479c803f1f8e057c0ab90071f2a104c20a804920023ffc80283a701be40249ad8fe101e201bc7b681bd089a25cc03382770ec23bcc03ecffb10222602037c03f1f8e05540ab8f95000a3ce4024815f200e4014209900126b63f84042847503a2017c73c90091ff6099c3378289054645a2033c44d123100fe0aa803f115e055401f80fb000a3ce480381651f2a0124090403f800a3ce40aa8fe1007e3e540dd80ef02ca401c20a8fff08264014804900101be0e9c800806308ea00040f587eb01fe019c49389091ffa26c47fc4067a002402c2f5916f0cd24f1a01fc0051e720554854400583de01b40b48163200d0006033800500fa3f9414e80011ffe00fc79c80d9007601bc0008fff00fa00fc06c8f3904a61d4c3cd8067000a3f9414e80cd016e592465240b781c63db403e8fe5016e3f840dd8f95009e019c07b80012c0e286c09040b780023ffc03e803f01b23ce4129874d0fbe019c80280b9020206d443d80b681c700047ff807d007e036479c82530e9a1f7c7f28067200a02e40de81c71fc2400c08081b50a92244a01fc00100fa3f9403380b901c63db401f81bd038a3f847ca81012bfe06d402481290b36062c88a403f80023ffc80280e31eda11347fd8067000a01f47f2829d12e61d643b086fd1022262c805803f196607941438fc722e23f8201fc07d073500a62099000800309f479c8001082a401a000c27d1e72038c7b68ffb00ce001403e8fe5053a401406680b90b3200fc0de81c71fc2400c01495ff08e61a4c19e83510002001c8f38ff8807f0a0c13e8f3901c63db4033800500fa3f9414e90051ba21e7440880e9007e0eb41d79001200611245e540e9a00a0a0c03e8fe500ce001414e8dd10f2e1d6c2cc827d1e72038c7b68ffb019a26ec04880e908920ebc801429d83a607447fe8cb31f8d00fe0718f6d00ce1a843568e591cb600fc01e8fef1f2a03dc5db428380fa3f9400280670d561a8405c8e591cb605540af80651f8d09f6036826c838f071426840d980fa001403386ab0d4202e472c8e5b02aa0194649407d800a019c35586a1017a02e472c8e5b01ce3ce403e8fff01b205540328fc702c205644ab85a71f2a136c915854681b301f47ff80bd01763fec05c892b1eda039c79c9005119a0362074c06701760a3414d82931fde3fe410c805912d60a0a06cce030e9e1d6c01a80670d421ab406680bb1cb2396c8fb898701220a3414980291fde3fe47f0821900b2362414181c112d60f7c79a8f9480fb02f405d8ffb017224ac7b680e71e72019c35086ad200a033472c8e5b089a01f47f080d9123647dc0e0828d05363e547f780f700aa207c6c483a50b964aba06cc0b9017602f44958f6d01ce3ce47fd800500ce1aac3508e591cb605540328fc702b23e5406c829b16d23fba06cd005089a071a03ec0b9017602f44958f6d200a11347fd80e71e72001403380290fb647dc3ac807d0fbe169c65282bf016f152413e407da00e12640b0402980ce1aac35086ad01763964146829301b10016033900509d201f47ff8029016e3ce48fc874d0eae458c3bb87df1022330c80084f50a0a401c7e380050d9a3ff47f095bd02023e540748fe50e7615242ae827d9226400a074c599064621ec80140b7805201f47ff84e9200a033407180e7016e3fec7b68fe52002020c22684f50a0a401c7e3859900be07444288c4b1f2a402c02480e90eba462441286cd0a423f842618eca81d3019c35090051cb225cc72081bd051a0a4c7f08ff906624bea014c02901ce3f9405b900109ea1414803815f1f8d02de03e8fff01c63db40209005089a13a466187ed1dfa1d6c14e402989d201f47ff90051e7202dc0149000816f13d4282816080fb13a4802807d016602c423a84732002400c2078505200e3f1c2088f3902c2402403386ab0d421ab480280cd017a02e405d8e591e7202dc7f2892b1eda3fec01a866f077a3cec078828d05263f8406cc72f1ff102de79c80b70e9a1ddc44186cd106902de9058f3880fb13a4033900501b201f480384f509f240047e380b7082a3ce44cc909b076102de03380b701ce09f47f240b782aa019c79c81591f2a03dc3d1407d81b2019c285807d1e7202dc0b4816102ce) (ReplayFast.packedGroup 6 0xec7e380f3200a036402481231e72099cb038f6c8093159c77784df222a05c42d681eb0e4a445a01dd00500923ce401d80f51fc2009c80080411ffe001472c8e5b038e47e423b874d20161ddc4c684e90d99012601d80af03aa010407c912702d100ee09680b71fc203a401d8f3900924d9a01dcfe500823ffc0ea9007015e165c002806d007606743a9879b01a23db4027812081d301047ff81d5015e000472c8e5b0b5207842d1900501b203a479c8267038e3db423b91250e52402c15489092c0e12e41ed40e98092060c09040b7825a01040ea80af03ce21ec48680792006449c2a48125016e06740248128816f01047ff80af0b2e060c80283831e7100ee01d8d54804f01040ea9007015e165c00280e90986159c26f80f9004e3f1c275954d1046458c3bb84f30d9a21248014027815e03a42b3804103aa137c07c91151dde130c7ff8597000a00040b893431fca3f84b1e81731e7200ec06b80710e9e1d4c3f1879b004e034422280b681d303a47b6815702ce3f1a0abc1bd000203a47b691250c6e02bc2b481d5200e01047ff800509d64014232815702c906f600087291eda03a6074900482cb0eec7f040e983aa401c0208fff015e165c23a80d901aa071c24a8f391016048c8d985ef1f8d0106802816503aa107c0b281692002075423a80af0b2e000402083af017e400c6468f6d01aa112413384951e72202c07491b311950106261900104ca03a479c80db04a6036c0ea900708ea02bc2cb81bd092a3db4222804081d3130c80081d5200e11d40578597000a03a429088252012202c1354265898640040ea900708ea02bc2cb800509d21484411882522c6202c27990030ade12044ce9279088a3db406a849482cb228c80282651eda099c222816484d70d0c7fd4267800a380c3ab88110e9e1d6c06780af0b2e125423b900b0cb23fea132c005200a104479c80db04d606f680280010e5202bc2cb80db0379094e0b1880a83ab02bc29b85430249071e0578597000a03648fc9231113506f6222845b09fe1252047cff9011e3fea0c5ce03019e382a0c0cbe7098902be057827d1e7205a6040812482cf03ccb03403581be001401a8e030e9e1d4c3ad879b0122467c068844510e5058e79c80051ac9055e6bb8cc281b3000422280d881d313ac0b381731f8d01362cc8fe5090a4242020c0051c061d4c3ab879b102201042758fc702e23f942cc80d117963f8422487ad200501060028e030ea6209c3a687770082148480185991fca05c43d6804d1f8d02be0579007200a130c0028001201203a40ab8df9069a1ca47b690ed080638040b488270ea6380c79c84110306445443c8fe50e1a1664989816282d313a40028e591cb6148c1e4808c82af03a405790ed01d202bc0ab8ef882c7395c83d8f731942062c64f415781d240240579005000a00041f084d709ba0f5c64684111eda3ce406a8e030eae20440ab92c12c9e400c80584490da1055e5ab80011cb2396c204893f19960784a8f8af3019503a680480af200e4014002800101d2055c1f3816302d210440c08593081206f42cc8fe521c6547a0deca5514ba062e07f8102830331042c94169a01202bc8039005000a40040b38a21148a12345268d590216293a0b3c4eb07e63f1a0b1c0af01d2055c1f384d72012401c80284c3000a13a41a681672002107c61c8d6b02c2058c4354167800232347b68005081605840b2c44926ee400a0b1c00509e611243f88f6d104e1cdc29085991fc905865128a2d0c2e289a0abd007200a00147ff8421222a105c83d9003088e288c2cc8fe501e30784acd40e9815e15ac1f092a3003102be261900509aa136c7ff852901d211140788f390826136480490010a7e056c16185eb000a14f40ab815922fa120c31786810e4602ba0add1b310163fec070866f12cd056607d95cd14cd055e3198743280903ee30b905881e3001472c8e5b01b600ec8fc874f0eae1f8c4088027079a0f4c80083a50752400c80492c10da2173c8058fef131a180440f40e9a00a03a4002853d0a7e28b4085900881d3136c7ff800101b3113405bc7291ed902be4ab8ee88153042c400404d8d9a3f82020ca311c05001600290048033049409080f909bd00160028fe502aa000400c8041009a3ce485a8e56809b010400c80051fca0554000804d041616ac2b490070e522252026c041000a3f940ef8762808301048008475003200147f281550002396472d80b70b2e03a4069804d1e7202a406c8155000200147f280b701d2013405480af0e66396c72c801901a60a341548ffb2426229a074c019000a3f940aa81df03ba0c840748e571cf2030414a8cf30ffa04947ca40e9800a3f940ee8fc702aa3ce40b081591f2a14dc092404d816e165c020900108ea00640028fe502aa000472c8e5b0402034c79c80db009a03668ca87a908523e54222801f00a6056424a8fff1f8e202c1d3814d236613a41fc404d9cb639640008155000a3f9400c80b70402034c79c80db0e660104800847500c60aa44cf804d1fdd034e72b8fc11cf102de0028fe502aa00040f0820a809b0a9c7fd93791ff1010600c80051fca396c000815504da104c0358f95200e056c7e380471cae0274175908d0dea33cc3fe83c500f500fe03d815080333fec00c8fff1eda035404180051fca05540008e591cb6))))) (q (q (q (ReplayFast.packedGroup 6 0x24bc7fc8ffb0cda180c0194017805240040099003004e3e5401e8049002e13a427c84f300823f1a024c0271f2a00f47ff80430026400c0149001075611e400285970a82150c80280df088e125440591b30fca402416183cf0bce172c07d8c3702c100f60099003005240041d5847900c6009c7ca8005000210548028f392012037c01b807102c61d348b183fb0bd6249c7fe81d3062e3fe448481e703d63f847e381bb1ac1005e0148fff0026400c802844701be400480480171fc2079c0338967101620248d98efd0586244c2f585492929005e0099003200a009c7ca8005002e06ec0e7880d0f36450a014c013200600142078fff200a104c79c900923f201f43ab401793023fea009c0271f2a005c7f28013007a3db2009c0132002005c7f28029004e3e546f184131fc23ce43a485492159004e00b8fe5200a037c0138f9500923ffc021800500c611d40098fe1010a03bc0e781bb00a620fc215876f0f1e352a029c48100020acc06581ed1ffa00d615c8ffa8027120401a900508ea005c7f280df08be117401480050002396472d81e701960acc38785a5057e13a427c8fc703a2004a01ac481200a005c7f280491ffe00a40138f95006a13a427a84f920023f1c23a8df30083427462f4035802e3f9401480271f2a00d4800907b0cfe15242098fe10e923ce201ac0351cae3ce201ad00508ea01247ff83a700c6005c7f280df004e3e540218423000a47e4732874d22c61bf466186c7006a165c15f8fe1010a03bc0e781bb0ee206a40d3873520a6129c17385b921bd00d6002900500923ffc8fc87530f3611d403180171fca037c0138f950002010406582b3006a3f842ae843e806b02140e781bb0ffd005e802826d002e3db40248fff00520004209900120120e9c23a803502b60fec2f5848301563ff47fd866f05721e641468e78806b000400b8f6d008e111404f401780923ffc01480271f2a00d42748053032201bc8009005002e03542268cc308ea07048d98fe11016463c162406f80a6104c0144053806a022c0148f39019e13d479c84e900923ffc01480271f2a001480085d30e9a458c3bb8df3016254fc4194035804e3e5401a81790051012601480271f2a02dc7b680af002e07140e08fe502f23f82019c4111ffd00a60148f6d00a6116c210805300523db40138f9508be11740248fe10002396472d803303763f940f08081133d00ce7fd80291eda014c80290090cde00cc0138f95200e116c7ff84cb201a116457d4033804e3e5480380291eda014c22d8fff09964034019846880a7014c011947680a700a47b68001013d00ce02480291eda401c0138f950002023c2ac8557006601bc2658fff00a63772019c08f0aae156402480271f2a000401980431bba3ffa037c33d004e3e540248fe100523db4002800100de3f94048878d0e7e030c97a8ffe81870004188808f009200a47b6800501863ce48fc90048187011c73c8e5704fe10d44b5835881230004188808f0a920cf40138f9500923f8407781ab03ae0dec7fe408f867a12040248fe100523db480380271f2a001493c8fff0086132c0378fe503c2425c856843f005a4004802844501861f843f491630eae17bc66191f91f8e13a479c8177029901be07781bb25c6069a024c87b005a0b5201ec1c5002d00d67f081c1002d00a60138f950392005e01a8f39002e009c7ca802901de3f84802803d000a1fdc0c54035804e3e5401480ed1f8e03bc7f080eb006a401480480051ff619bc0f18081261a052c5c880ff14e900a60138f95007a00140148f390092380a014c0170822005c014806f088a4a2a037d005200211d40138f95007a01bc80480678cde3fea014c029200a03540138f95007a0014801844901221d743b9811b002e00140138f95007a401480390030892062c79c80d501221d844088473092a1434744864c805300a479c900501aa009c7ca803d011600142e980498092224a014c415002f40147ff89730eba1dcc8d9800512363ce40138f95007a023c80380170992019c08c802912e61d743f291b30eb21134041806301b20e9c66182c3079e1cd4363822b0c2a0ba489b4067804e3e5407680ef1f8e3f840bf84fb261a2344800401792e61d743b980d5007a019c00b811a811f25cc3ae877301aa132c6cf801700cd00d680280d5004e3e5401e800501a2401c01a8fff099625cc033875d002e04ba01ac667200a009c7ca803d006a400c224847300dd00d607480d1200e40140478fe50b3200d4451408f81d20eb445180271f2a00f40028e030316111483d87ad0a92023c7f040e98cce40140138f95007a400423a88cd00dd036623a80e881a303440148667200a009c7ca803d08ea03647ff80e9889a01ba06cc41501a3199c80280d5004e3e5401e80051e72246c7ff8e0303161d343ab844508921bf44089003015e103c80084750936165c15f941b1fc21524099808f1fc902de22d8001191902be1d784e9081e10548008f39200a036c0b1880b106600144cc909b08ea009c7ca80010d9a56f47f08ffd0f5a249c222900b0be23fea047c0271f2a0704077874d0e9e1bf43ad81a9004e3e540e0800103ae3ff4240894f011d01263a7914d06c60462020c0271f2a00140f581e103ce3f1c7f28fe1037607ea01dd1f924620c8a013c0af03aa01047ff80272002) (ReplayFast.packedGroup 6 0x1b6c50f85291275012628a94a8808f2d84168825b0056087c1a981b280772f3c0248c1d008e304401d8bf325ae042c3758887102a3d2441581f715550126085804700921acc37d8733031a4d540298c3d0d7200ec5f98c1109464394373405380762fcc0238c11094615e42a68c03105a143c99d404d8d6631f2023c04d008e0122026c03b17e6014c02692d680a7042c2b280490c661114359894512922f3c555877f24ca30743938c3d24a222141b3906116b201745dc8067180616142c0863300a6018c72980cb013243cc15883690bfd019e928888f107a221483091bd284216741b78371218e492c9a3406384fe0dec1ab40538362017431980531ca6434c11c8e9b05590176319837900a6390c86940538c6609040df4049984e0124601803b17e6143c9698887102a014c60e913900360bfc447883d110a206c35e84a112922aac51e832502120cbc02e8c3d23fe2e142ce819309de0b1c23e81d903e9017661395970035014e0248c0300762fcc2878c2725a6221c40a937b17c20e64505922f155501266138053185e01249be404d8a3a0e645054049910e00ec5f98c27009230740268053185e16c4421845117c215a42bc8c3d02fa119c7c886370bbd014e0268049183a309c297803b17e6014c505851d20860cb400d4053a44215e41e08c3d0d72010a026c4fd184d01260248c27185e5454613801b26fa2214830888710ba210c2cb817d240e08a42ef8bcf05da17f48ad8c3c809300ec5f985190b2e309c00d80ff06761bac5f08887111e2054415883d00920f042ef8bcf0aa2123a024c03b17e61464613801b01fe087201dc03b011a08a40248c27020646749368c2e809300ec023c08d047a177a021c17d02164722020cc35003500fe35e810b099e108c866403b8ad61ad42ef88e9187a042c8c9888520c205f401d89a3185d00ee5e786fb02fa2aac443836716b215ac35a885d1086042c01d8c27003644041bc915505da0f0413882811d4e108c236809b003a247c2ba8f6680772aac1b388ab16b100d60a580fd1a7100ce31f91b88053013c9ad40278d762e1c2fc4017abaa161a009d1e517d5002e0ef959a800b1aec3fd40018026400c0058fe500023ffc802803f000a00a479c80271f2a00dc80280db00e21d5c4088013200611cc8048067092d00060138f9500523ce401b800500ea009c7ca8017200e132c00280291e72004c80183a9006e40240fe8fef00021f8c1e6844508964e5c7b6401780523ce400b800b1fca004c8018005081e40147ff91f90e9a1f7c489854918f500a600b84110052401c80280170026400c0138f95000a3ffc02183a9088e132c1e689910fce1524413900902161494291859709d20132014c413002f00a400b900100163f940099003004e3e5400290050066423479c803701b646aa019d0050052002c7f2801703ba400400990030002396472d8597006605dc01a8f6d01aa112484040359cae034c2309098806740140099003200211e401d8f38805340148008029200e005c0058fe50066423479c80271f2a00dc0ee84e90026400c23c800501b600ec038850d0e9e453401a815322c203ac7f081c3023500d6800801700163f94019908d1e72004c8018005004e3e5401b80db00e21d343a7875b0fbe13a401a8fff000207741058e59027e01047b6883b1efe11142318d83214253b2020c00b1fca005c0ee90010026400c0138f9519c211247f095551b0500ce800802909d2002c7f2801703ba004c80184791cb2396c2cb900500763ce40bb8151063e00ca01dc00b1fca004c80180271f2a001401b80db007601c47ff87571022125401fc445089220ec7b64033804e4c14803800b1fca07740098f95000a0544986939d21fe3f84af38a3f13aa28cc0d18a12805313a40058fe5002e077472d817b007d005e800800b1fca00047e38029002e13ac80381910ef5005e00b8fc70026400c800803309e500f61a791908067009c7ca801320060eac23c800b1fca00140008e590fda1fc477e909b085e56b436695bd05fe3f847fe8927247e06e474d834f072e1c6c58040299f8e40040099003004e3e540028f39006e00cc01484f280673ce400b8fc7200213a4275900700163f942d381e1004e3e5401b8013200640041d58479000a401406d80710e9a1d5c8b187df1022552c6c1842f0066125a01ac00b1fca0784009900308f200148fc80db0e9a1d5c73287df102234044898eab006718f42a494952015005e00b900480531fc43fa909b0eae4594a9f4017888a004c801800b1fca11242238f6d10763ffa005c0132006002c2399004801700a47fe81d3002e401c00990030112009c7ca800b1e7200dc06b80350081002e0148ffd0066002c01a80468017005c80380132006009c7ca805f0016018c7e39001200a10447ff84cb088e00f2023c0291ffa074c0099003011200048b9883f23021e540248f6d008e027414687a71ff501260e980271f2a00140fc404180ba44ac6aa403d8026400c1d480271f2a010c00283cd0fc21f9c3ef80a7085a046c2a481bb26863f82019c0dd1ff500a600b9007004e3e540028001200a1664493900b00523ce401b8e090cda3fea014c017200e401400089272016037c01490010026400c1d590090cd245bc8d9880b1b2100a60008927201607b40099003090a)) (q (ReplayFast.packedGroup 6 0x2320b6c50b0376142c89085650a161b8c12c8573196e05b4656863307c64d2484484190e8639e20b6c6e30216464c4468a8d0c6e24cc0b681968377448451d41b9a41e4414af9848909621dd2098c1310c3606e462c413183760f440988ce48377185c30c83d1037304c41f241b382b2005c086854f2b722cb20acc15914da29840d5c61b100106a655c8365008901260f98048834f1d2c4be80bb041506760be810b240d050e0ff8142832703fc373418d821653ba00cc01909cd062e7aa8014830753a4a3b417b821e1992080c10105ed05e630d867082ef1ccca1b4173866611ea0b8c32f16c905a611a822682cf00ec61d416597123d3a0b1c733229d058637c901482b7585c88f41578a52222a0a9c23d19e6005209dc0ff232501160228c1d08b216f2051c6bb0f6d01160be813b008a307c1028e0c808b054c60b813b0b7a1b8c08580a30c6e2a0c610919b121e011431d84930dd5054e2de80ad183204ec2de8d7f254a09c468d8c1e827716f409d8c1702a6307c0568d7f16f630620a9c5bd0276305c0a6cd7f047a23b209dcbb10036307c0a68bfb02ae04ec94d8c2082771ac439686cb02b604ec5ec85b30c7e470c6048c8f02a6129460c413b8b7a18dc2b588e924ca3084097836b0275056e2e586670e564c6c60c415797f6004c25086cb278602bc377813102ae20742774157802620549178aa2829b006c8748c1e8147307c5ec80a3186a308435c814d02f9028e5ec8c1f01fe05f40ad890f0e2e18ec60c815707820f1c009808d04522e047ec8271084e455460480a30879056e0be85b3183e30840748650829b307407f814d0c7618fc4878c2082af265c60f4153878214f488a414d8b661b9c1e5804282971acc953413fa73a0de4196830b073a0e6c158873301ca076c98c820a82670f846fc8915004a10c42589503224904be5e38365159d04b607f8017025a20040898158825b03fc667410980ba16b2053c53d021214f429b80a70233103460f40a78a6e14f408c86f70e4e2ffc053812d01aa14a4285812f02661bdc3938bff0a7a0354294836516162bac8f68427167504ce61d8c0517762f8c253848d251d04be393926f070a42441d040a78a7a035429b80a7183e07cc55640a7825a035429b85290a7a14fc285812f026607cc37b8b3f19c61c9c5ff8aeb091a029c785413383de25f429e87ba825f07bc4be853d0a6e3202096c119025318c408dc7230d01046629e85f282131f4c6094103a48609a207dd48f289d035629f853d01aa036606c89e081ab14fc06a80fb250a02ba07dc10b0e6203ec29f90bd1a6d03ee00d853f0a5203e61968ec300f503be1b089e281b30d9405740d58a6e14fcad185290a7e142c06c80ef144215ac06a40ef821647a206ac53f01b214a406a8a51015e1ad41b188e913d5036629f80d50a16036406180af01f229cc1b180ee81f314fc05783651a06274429f850b0ad60f8431b90c113b503be35a8a2921ee27ca061c10b0d7a030a06cc50b02161af4372888f107a22c435e80d50a7e036407780f914d2006c057835d2452287207cc56b0d6a23a468140ef8a7e142c08586e5110e210c5128a2901db481c074c2290119036629f93491156279c1b389d081ab14fc28586b901aa042c372888520c203640748405266228a49a48a6a81d30f9c294853f0a162884525856b0c664d248608a4881b3142c08585290a7e03649b08a4a81b3036428586b902161b94442906101aa14fc20291bd26620da40748a2914d63b6c1ea8107015e0d8c1ae868713e6286411490d30c6e06fa074c7110a6e192a06cc50b0d72042c372888520c214a429f8a47080a298a06ac6b90a1651e2067ca55144a22c453240af819e02bc50240cf81aa02c2057c0af0162033c50280d581a24a6c50640cf819e283494d80b1816228340688a05015e033a058d42d01d2283c05889fd01b228140688a0d1b02035206cc0ed1b0203b450790e901b103b66818a0d104202c622280b1141e03b406c85690d9e150450380ef140a18cc3e083e30832098c06040ef81d2282c5079331113a210c4a3910707ee0f0420b40ed81da1cb437680ed888a02c650680d10162281206cc0e901b2281450580af01d9036606880d9141903b64ff8a010dde280c4fe848d0f6603ae31f817c81d3116468140d98b9627fc50590e914021b0c37784a126364a9450386f313f216c4320933121c2227444f887d109e0c0485d40d59416280c24685cb0e2227fc1e387892636281a069c52b09d90346371801b01a6281c0be85b301a2282c38b8a0f0ca208a480940d1803603444f280d502fa16cc08586b923262a0c8e48887111a18dc42e8745204a27f2068c01b021605f4371828d01a2283c454890e81af15a46f240d3941a006c06980d5986a283a069ca0d26fa221c42e817d0b66042c35d907304520344323862704e242bc9a68a0a81a328344f2801b01fe464c443884310ba05f49038229065a177480989fb04e6281a067c015047a340a061c48d219102de1f38567211614dc02a8018816327f4057ccf3253902ae1b28be2814f2cec58b842715d502762e085e2812300ac51b408f8d6632ea03ec21700f9022e521835280fb3b341424075827a0d12038cf1d00df0ac48fa809b050200c2033c63f10310176104820115e615f406540538816) (q (ReplayFast.packedGroup 6 0x21e4383805502ae074c64340b5815e01140b3851f1fe1026e43c870d1bf24ae43838055095e3bbc294911500ea1ad404d40ab81562baa04dc2b10e6e1ca405e81350562079c39487370dae0e4201ec03d10f237e429492b91436026c08e8707095e167c710893d1e3a42ac20183bf0a11026e83d94cc807b14a46fc809b011a44b42b885291bf2026c01e83d7095e167c4b18e9321a64d0c1408f75058220e4817403d807a026e04083d71e3a0cd40cd403d9bf214a401e808d0e420dfc2b84099838600c201ec03d0a5243b201ec3d70a52104401e809903be07a40cc811d1e39026601e840707ae08d4257859f0a7644d42c8403d80aa37e4203809901360f5c257859f12d602d41608e0100621c340a08105007a0ab205ac41100ea1ad41108268813721d4646892f055502662088529028501d66fc80550e0221e403a81611c4101d629480550dee1bec6fc86f90e0221e4a0d80b51c521a6c25786a70d464ab4200953b0019015625786df00ea39ec04d80990a52015402c81490d4604f4956414980ea39ec04d809900aa14a436f84af0d6a086c6929211029243d202ac87925721c0402a89770fba14a425781bd2421026e0eb8099813205cc37840998a5239ec03a86df095e1ad4a7181dd25724b7c386870107d202645b7809a83af39ec03a86df095e1ad40eb81eb12ee07b4a7181dd0e1a026a0f6c1eb00ea075c73d87dd12ed07ae0eb85291bf212bc37c870109be506c05a88670019075e0eb86a32435075e29484af242205246fc80750dbe1ad48ba893f03ae3d9c3e19343252e4e7438681e683af075c95c41e78446083a0f1c56b166d06f60a48120827b06f4090409b8b920ee411140758136079c03a82f105de0bb429492b903c607aa04dc1e705e20bbc04d813d02424b720f5cc5d0241079e0f382ef05e24a220f3c2ef05da026c02c81e30a560c6203ac2ed05de01d404d852903c5026e257863701360fbc02a82b083c7008c25792970e1a140c18a909516d2083a03ac2ef00ea149c2b386770c4101d6353807517fe0bb4196959703ce4adc16581e283cf0cb4acb82ef05e20bb435384af0e1a3d2c4818f27213e07843b640758e662dc4383870505de0bb47a5807503c73fb4739875083bb0f5c95c41d787d200c20d2c411082a24ea04cc1d7034a10540f181bd0492079c36f81dd065a026492e81b68133079c2c0855d01324c9406541dd837a00b400f802b0d6607720d2c1d7037a092436f814903ce38b400f802b1276069420884c11e9e15740f5838101960c3c04c85d90d66549204cc02b06da310c31b809908d507ae0a482f12b9107762ec876883af06f412484bb029238b41788c010a5225dc90890d8837b052436f81dd127606f42bd8411003e00ac0d281d7024a13749928162837b052436f81dd1276104425d921103ae07ac09286b507ce07b436f82f1097600b40de83b883db075c36f814903ba24ec208832d09824a7c2dd41eb82921b7c0ee893b0822078e196826e837b0d040de87ee83bb075c294812483af12ec0a486df261614cc178946313260e0490241a98a16096420586db03ae06a443b41db84b2142c205838b03b6095c2da41db84b2102c2858257083a096412b81491ec1075e35691a0834b101c49d81a50a1107561ce80e7124d074e3b1800b1cd1073e6d78db10e1d07262f28b5a838f07847d841c5989a12cc67d41c38432085c9b890be8383243494b935b09c106fe5218354837b0e4c84f8ed8833f1144344819e835355241ff4135874225f498a40ed8056007c86c8c6e81a32014434405780362d4a012c0572376009202bc6e300ae06041b28bc080af015c00d80d10a2647740688513008a015c0d482e50d7a142c085818b04520d74373812f110e1f2417e810721720f9c07640d181a2142c0c5823d023f22041b18d1c81db49f427186ad096a08e4112890b042e4fb2068c05700362ff41b2928280af0094285805701a20de485c832f24ba1a7c3b184e080af009419780d122aa0de402b93b104e2433c9f386dd073e12fc3988d1b0bbd034670685131c5d015e012811f065e4554140876305810096076802500ae03b4243802526e9015e28586e308a651140c58363047a27ba012c02502fa0d948c1402581da015c37b8025037e1c945ff86b50ace1f6400d810b01a21af404682a5283e38ba068c6f70e4a2ffc2d980e920e5015e0de85b300ae042ca7882310a2e1af40688a530dce41cc25388b8804b07040de813529a603b40df85670cce172c35a8733004a18e43bf8b72826b042c02b80ed003606f40df81c1026a2d3428b94f113ed04d62b3836306ca2a1428585170d7a27b44fb85bb0dce188409a41c1837e06f433385cb01da09ec66d41bd837a06fe4eb8365288906f62d986e301da142c0858567037a33e43739073110e22144218f6305f2059a0dec0ed0ace006c35a81bd06b61f64318832b13e106f60768057220a07846f7867a8377090c196835e81db03b4656801b24fe0d74509816d8df601ea076c6e3041a49fc11e83631209015e02b86e304b215cc65b81bb02da042c8c98887108653bc0cb8cff01da32b202bc50b217205b488a8b8f01ea015c09041bb82da142c52c8a3b0ae644541f381bd037629cc28b8cf4837b339c28b8a628377042c8c98887108644541e0810b1d9e) (ReplayFast.packedGroup 6 0x3dc89880fd0e5a0e74060800a81fb1cb41d1912d032203de95292370e5a2224643824d04d9028e2b287b4811332b467540878afe243c1c2915502ee242201ec1b7036a007c01e4085967e2cec31f8b428107160c12c407d81aa04e2009c01300fa0ff40098083010a022404386850d7e1ae407b892101fe24c44a8890f0c76028c0be40f780261ae435e86bf0d0a020c0428089010e0d7407b895f12ba25c44a9837f1bfe155431d810b293225a207bc35d00261aec4779229002603fc35c8685010602140448087130625e44bf890f0c76028ea4c85548107004c08880fd00fa020c07b896c8107004c03e8083014623ba041c0130222006c03e80830b060454056811d120e0d9c46a411d80261afc1fe4115802626fc08591928107004c088801b00fa020c4d2905f11f623040a789b48107020c15080ad012211fa041c0130222006c04189390227054c4f840838026044400d80830026054c418411180fa004c07f813b0226254437386bb11de48a40884113802601f407f8583004a1baa088c35d130503f603e801301fa04ec08a81131e5a044208ac6f90ac215bc73e807a8227004c04d832d2b2e116448e4111986a26fa07ec07d0026006c796896501ef1afc08586e7002501f644380fd00fa217407b811081070d744bd407da6de004c0898153002618b43988115023a020c03e801481071cc4359862d24ca004c08a811d021602240418f7b0c5a11849d79266823b004c0858089010e406208ad3890305044e4a4836511f104464758365127103f6443855310ba02240438f110c56513476a868b11de18ec07e895106ca240207ec7d5010a021c39386d50e3e0da41bf834911ae248a07dc377011903de763855281db015403440b5847a04fa009c0131b0203b2009c0b5002603b489693c301ee03f407d853d117503ee07e811106ba44b4044853d0a6225d44ca820501f6256a088d12d0a7a24a207ed12d0a163bdc07e80af021e234a07ec089010a3a7c4168817225a142c77b90db022a22b207bc93106ca2382009c0b5137226bc022835d025e44b4285820512c2011407b89a10a5614d400988bd02263bda07bd12d0a160214a0b8545117902d607680b5225a03dc2a288ac81ef0d948968545015d02d69b78205225a03dc05a853101fa234c46f90dd11a903f6042808303e6043c0e58793102e44e41b2892c816b02d402240f78e5a03dc15092b681ef24a41b288da81db23f41b2894c816b0d94472409b816a026c00d813b110e210c1b1808d0452067204dc09b06ce006c09d888710ba210c1b180ff0d72010c0ce817d0452173421d8aab2812404c54c8273154d026e04d8367051a0d8c2de8a9f0c862a7205ac0411a65026e00d828d13e205c419685dc813336ec6d6866d1b8901d60aa80752b4a3ba4a73837d01323cb422c867b0416566ca95826d04de09443028c430835026603a8fcb0e6219ec2448dc680eb055403a809b1e5a116404c90130096095c36e8243037600ac7b040998cf601d46a687310ca6026204dc0750e6209b4afe82551a9a0266746868080eb1cc434083eb0cf5018e2b288e880a71b5c3938583071a375c101897c807b3a4c1e18356806b18dc0f1400580aa12bc35a8df90a5200f400286db143e31cc029840b0e1a1c1caa480fd006a21dc58082af1cae107a01ac09b1bf20154002803d09a614a4257840121724ad46468a1f00a6051c2c8909f1d6e31cc383870d08160ac430683a2800b018ca71803d01360fa409080f501ee015406980350036200403a800507ae0f9c1e08df90d6a2e3c2b88f1b118e258c1388d3506d2026400d880110824aac00b83652b710266830885b0e2a529c69e406381a6015401a801b01360fa41eb85630132018c01881c30ae1026638680551bf20a7a031c6b500aa37e4294803d01360f9c1eb80d3006a006c03a870d0e0e159c2b184dd07d202643508229100200141e084e9051a506c698884120c215c482780b504160e8434083691a6a196c38a843900c502d6698884110b62004aa8807f1a6a02d413894a71a7a129469d40b58ea23a4c1ac83692a92093c3fc4099805603b408e92b5191501d604d83e907ae01d425786b50dae0264386873d0062015401a801b01a61b5c04d83d707ce1ad407685708133026c1f483e7007a1ad405a94e280c716c4955902920a2210442590bb0bee0adc27987f323020b5c16c80e1039900d604d80630dae14a425786b500aa00f41f381290b1200d428484110e4e15e41f48d37013202d41278fed0726462a05ac12101ee34e204cc4af0e4e1b5c04d83e907ae0f9c03a8df90d6a0e741d195a5070e20ec5808f43242a086c69294e301ee00c2031c45901360f9c06983e907ae00f42948df900aa0a3432d8063027a538c85c87791a6e042c046922523ba147c4b58099005635f405a82631b2e285c1c988c2816b074c000901f1f4e3cf405a8ff102224a4209ec09b09ba041c06983e700c6196c6fc83e907ae00f403a852900aa1ad409087dd01ee03d4a9185c70d6e1de469b810b011a1b9c1148887244a47743e4835912c6147c15292f7072a4d5c7f8816680c7026c1f3803d0a52159c2bd85770382058c0319224826b343c5318339165104768c891d5051504162b880bd8036489204dc529013602f41318420817b3bbc95c803d0042)))) (q (q (ReplayFast.packedGroup 6 0x3c243028ee7083656dc09d80391b0a3a143a78ef50eb6120cae18d9d130e1114a184009826a179c12b813d0576052c12e81452b6e179c429885922c61d5c0398d85001204ec727887f0c0a38fa0a5c13d0576179c09a82571d76052c762885310b218148b187571d6a58d4004887e827b179c09a82570279052e2f38144827b56dc09e81458c3e006c30e413d90aa489a09dce4504ba3aea09ac2570d6235c4337816701c2179c12286b3026a04ec00a8c650036187462a88550dd21efc44287cd112e0c1209dcd751ae219bc35986b10e12187c694885322c6357c12e8d4f0236541c20782b11ad2570caa58d6c826b1c2c38186b10d6a142c20f94710812065c66b8f85181e095406541218c2a06aa08fc5cf1c21046e6a785cf1acd045608a8d8f1b0e0a3c6c5406b830a01aa08cce971d3238d46a48e54822f3984b05410f9b6e17b46d541038d6a049207dc2ff0ff903c615b91511cd503363fa8142817b196c69a8ec4816f043c31240aba49e4d5a053c6c100cd020e070827480f318fc42f889f2a19012e0568d7f0d322002023c015198e0cdcad28c7106ba2fb2020c573023500f699e817c803f007c4be402d8c7a4b8200fc37f29a20dfc393803d0ae6082400f871f071a071a00fc03d253600542b9820903c21a7c350887700f206d400f802d013e11040208a3f006242141fa8faf015501062b980792be500f6020803d0d6a0dfc0f087272b36012c64480830e3e457408f82cf116e1984023810281071c6433d404b83c2082c072837f0e4e3fb4acd909f008200f494d80150096156c95b8563114a157c0d880830d421a7436a86d91d622d8405382a504d1029e31c8ec907ce1782041c71f231617cc35a816924ea008c1f486d306a23e32025c37f0e4e04ec8af403d800a00f2020d29b002a07bc388804b0dae00f42c18a3f0082116409e808303b606a2041c1190b3a20dc40a92012721012e37b807b25363ddc00a80d905a6151c1bf81e1067a1c44078820b024a28fc072824b1f0e3e847908fb903b20ae47e983750fae1cfcb1a4031802a17ca017c0a70a8d005605e815313e202f400a86b301061c9c1bf88b702ca1c7a00ac01512fa27c200ac0bd01f6005406686d90dae1a840418201040e054408b85db005e02dc092812104c6012c11b95a5006104862d38420805f00bc016822513e1045e05e80cd040e082435986f70b1d00c60db9559006103ee05e92f1019b1a7405e865701061a840668eb113e103365048ec8817b02f40668c3500ad03360418727022e1b5c1c680cd08b21d2a066c11706fe162439383a101061b5c1c68dd701ca37fc07d81ef019a18ec0028053024a15e4ad284e902161c4402086e3081604840d0905d26864d7c908850b24520974375945d00361ff444785af026a3ecc7dd8fb7107a167483390808243262412e945c822f020c08b86d50e8e04848ae41178e4e0dfc0418145011a116409e86a11d620e7413f82a50742045c1318e3d0296121484f85ab083d052e1bf865502750516a74872706fe020c09e8e3d063a0e8484f813a827b1c9c1c6874a82272cac1b2803a8107044c04180bd986a02f2089c10b06fe1c9c1d08e3d186a160c04185730036114c62281ef0225047e09085730e4e1d0438c81a682274d8c8ee40838106044c051c3352b49020e0a2823d027a020c05188470b06454c08f40a3827a028c3308a3c814704f404180a30ae61c9c0a589e91a0627c4423836706c6160c1bf83291536047c969888f074220f42e2414b847a0512041c5730dc6020a051c6b30e4e1bdc05141458d661c9c37b80a3002904f639386f7027a37f400a413d828a158c3598727027a0dfc93285db246905161f6813d0ac61acc393837f24ca176c8528187222904f62b1814b13e103be09e8372813703fc375802501de026c2bc80ff2326015475e409b81de015407f9193186a051404d81570b7e501c5b5409b828a30d4077805501fe1bac8c9851f029e47ac4fb809b14d1053e9ca8145986a03bc02a84af0d6a03fc375850b03261aec35b9193173e346404d851f1a4229c40c5911b1802086c378413d8ed604f2077c14f065e03bc07f86eb03261aec8c98c35028a376a0a7c0ef01fe1bac8c986e3186a05d2077d1bb01fe464c0c986bb0af21bac66880ef2452053a077c0ff232615e437580ef0a3a0d8457f41579a2a026c5c9414f98ee14742dd403d8e4e1b5c45b837f0b060e342c481b527a600f2009c013051105260098606828f004c6254143802648e20a0c013236904f60099172825f004c16e4129802644ba088c1111d7d046e3888040810f14e48964041823a0104043811b2536342a08dc11d0082021c08d929b0c622e3208dc11b023904860f0897c810f021c7968c350036091a043cc35003633f4608836302a62e2a020c11d1eca04a4090808702a60d740208c78810f048409780870036054c109412f8242199c1bf8727025e04ec4be8e3d213d04ee3508eb114121b541bf865f2a9e524a097c66706fe1c9c1c6918b015a30d400d821282530474090929b0fa5048694d8c13169e30d40a9801b1815047660a83651631045608a8297053639d208ace31052638d2088c4c71b5d03f638183a081c705640718fdf02b6185440040f7947e03fc3fe40c18182408c3379040818319a4335901c8017) (q (ReplayFast.packedGroup 6 0x24130802b0e161a5434887030d621c244178dbf08261054462810f1001005e0038195002d000e00881030e1200e4158801100560024003870b0d661a5438186b10d6a20bc001896f120a098449a945d172900e6358802b0022036400480070d661a5435a870904c200e402c806b020636a42e78cc702b6144449a80890af2517432d406b800e142c004870b0e061ad4384882f00d6048c713815f1bd900e6003850b00121c2c34887030d621ad43848039105e01ac9748123034a272202cc0070a16002435a8db500d6048c70e815f1bbd00e6003800904c2142c015870b0d661a5434887030d621ad438484110d02183c07188010b5a01ac08740039b5236b414d8002805718ec0158037821637ea015c7090012001c015826301ce078448482ad031e1ad400a86b3006e3ef427e8135002a27dc28e8b7e806f1c2400480070056098c07381e112120ab400a86b3006e3a947248e87051e2e5c27e8f0c806f1c2400480070056098c07381e112120ab424481ef002a1acc34a86b10b4e255c065815705a24fc495d945d087100ae003807f124e03f200bc1891b7d002600386b10d6a3a440048ec1002e104c20a8ebb1d6a3acc070866f0102151c2748cc30fe646cc8c0880b12ce11142268d9301420a341704017800e020475f8ec1000e1acc35886b50d2e0964274811125d203cc90895ab01c50046040800680133b047488ebb2b66165c00386b30d6219bc0048413082a3ad475983270002097c71c85cf021634a2004c0070e161c0c0ea85ac800f56ac03b86b5000e005c00480070d661ac40d98f04801300240038e67005600442f38103006e36ea003c00700560044004870b0e061ad4384866f0072179c7368059006f1acc35886b5006e03ec07840398022001c336866f005656dc004870b0e061ad43848e6d1e2600e43a68073006e0166092882e807345b438586910e061c246dc8489020620bc01c82ff192a3a2c166918b0cc500e635986b10d6a1ff2003c03916ce00e43588167005656dc00880090d661c0c35a8059056e0cb419a83a105be1abc1b487bf05ca1cfc7098d8500e6001c01b95cf26ae1b243e387cd060e48340928da680b356dc73386950e060cd41d0805900e61d543ab918110220b7c4c780b31ce2126c493871d1b72165ca2e92b2807300acadb801100121acc3588039065a0cd41c986af01260a3404a8e5d05720b7c3df873f00e6016601b8058812b1acc15b82df0f7e1cfc6c28073006e040c6d48db30f160c0c3d88da4812756dc38587030e120b843df873f00e600dc02c8f6f020636cc181882f1b4a043c2828f7680b31ad40928daa807300acadb80110012000415b803902aa372201cc6b102ce1c2c38187090206073c01b8363252100ae6af833500b21ac403b86b3005606cc6bc402b807201dcad780150056142c00486b30d2a1a443058d790c764bac27e8d2a805700ac21040778012570201cc011007235c202cc1031a8900ae6b88011005600e63378d788057004401580590072350403b80091aa60adc6b880e10d661ad416d87bd0eb6025411a8093088a11241b688c91ad9024e38480391ae20044070802b1a82016403b80091aa60adc16d87bd0eb61f144088095055e1e64049898b08e6429c6bd8d6d0bce4c2204ac6b102ce1acc35a8347088a0d9404a40778d660a34149823f1aad00e66bc80391ae2570c6b68473005600440048d53056e038435986b50cde1e6416d84450f7e58248d983ad1ad217b4aa540398056016400886b3051a08fc1488d5680570024134401180221ad4015812480230044015c3351d2100466d686b30d621ad407b8ea8801300240088ea1017a04ec01c828f00563a0a01cc0090d661ac40088f05017a097435a870902360ab45b08333025a005e0928dba802300440048039017a01dc00b802b865a2d8200bc28d022a04d400b83350d661ac435a8159036636a48ca804f024e3844079815d1b95005e08586b30d62005c35a822d1a5219bc0158333025a04ba015c10b0d621acc00b822d1a5219bc3348ead05a2096c01583350d661ac435a81b3293a36b209acea91c960a3c7454077817a00e400895b700121c241968b61055a046c7548e4b00ee3a2a097c6b5197e36b208dc6b30d62042c5ca40bd807209ba03bcd85056a1d548c089cc8073002401c825d1d82042c61a86b1017900e612e821500121c0c6434011802209746af4011801235e408586b10d66356c6b8866f1a52271c00b80e10e1209bc6a7811b2a0e08b415882ad2b862d846b6830f062611cc6b18d47057207640974009801235e400881350012179c3848f0500723c4c3028eed08363b0412e8076802304d4004813d002218147828f13007300e4725825d1d8100e601c866d05760a6479d4011827a56dc12881350012179c3598f051dda4f3420d84750c760f046218e811c9600e4735874d0e9e458c3cf954b1df6570c8678e8b002209e48878232827b00246bc40778562392cae180391cd63bec03b8e16826b002475440db83b20502004c0db0012097474840db81b600246ad8ea10bce38d4b1c875504ae215c0a240db8012356c75080db0bce1c243348ead0c0a3a6420d8475026a09747408e352c7200e43a78e850eb61e7c74e95c31b1e0ac486781151ab904d674880098bce04d4004866b0cde) (ReplayFast.packedGroup 6 0xce2618037040a01540198d13031a3452019c0331a5a33b46538025018500ce027863f021647fc0128c99091a00ca01bc07d0012011c664863f008e332401b8205198d01f603e80b5198a015467482ed067a0024651807f0dba0814694810b01360094443882b0112159c29b80932446001a049c4b12552445494b852d2231022600a8d110136223c41e8ce90d7a26f417f8d2b170a47fc8478eff058e192406f889901dd01fe1028d1f05da34a404d8887110a2174830915b002a34aa03ecd231cf6334a01fc6370ad200fa031c85d108616cc81291008007000c03140658006019203bc00325dd01b600188e880d7000c6f2405980061dfa02bc0030c2100fe0018ea2806b000c8ba40298006163a010c0030e1d0026a168008802f1b2c65540099bf200a40038021001200d400b8e0d007e38ba00bc017006a006c0109224806b00842b8402f95861b2c585400984f60a54004402180520f84010802f0a6e11c400489151faa3cc425a83da805f00a46fc858b00430054014802101aa036405f807d1eea17ca010c27b02aa00a41f0856b1bf200bc26f813900321ab425a8021006a0892027c7b9185100a6027802907aa0f84219801700524d240824029800637e400b80310dc2448429b83e1214a3d4437c83450052013c3a1863724be3c74158404f802e013c02b85f2809f00c41f08f51224214dc8528021216e1f0431986ab095a244402c40298006429437c804f00524b0c25487431cdd00c6001856b11d200c200bcdf9002e03fc012806b0a7e0292035cdf9002e03fc07c4069980a04345854017a38a15c46fc86fb00d201ec1f0853f1436005a034c06907c215ac035853f1ea601b4892846e80d737e40b640698c6e47142f98df9004a042c31986ff065a410c29f8068804f16dc04d888d0e8a0bfc68d863d22263734108802701c201aa039cb9917424d345d1406d87c201fc210406b84ea1e4202fc3b72681016611e940b13e101462b2800680733af44f893e722b612fa015d38317d9005e05f8f750271004e00180d6802318b43e0934907c60f640288431088500260998470800f001c1b28f650012302c0a681531825002600383650012304c89693c30a7a150429880af17d2011405b8bf88013172c00980090022006a003c007162e002e19b800a800f2c4c003801b161e3cb458a8015031a0472003c013001208145898b1700220054003811c80270d749a8401181362214830888710ba0bb40088015023a2c4c8ad9229162100467b2809b110e21743718365181600548aa811d02fa09c4a53877d0c7653dc0b34009959a0d945e240079eca026c4429061110e2174176915b015a2c441b28c0c8007001c04086b5024a001c04080030d621ad438187090cfa002400b84e9032e026428582590e163e1403f80110d66105c24280cb002606cc7898ea90cda3c1200bc0070022002428580030e161c0c38484c7022237146da809904c609846d48dab250220ba008c007000610449e680090a161c2c34887030d621ad43848697010200442748509098e048c6e28db7105e540403b4011800e02040018411279a1c24381867900121ac435a81971472045c13080c11d81002600187030e1219e40048003000e1acc34a86910d621ad40088f0d0102048c75f8dbf04c2182c0d94011800e005c1318010802f000c0038413279a05fc38586b30e061ac435a87091d8206cc09181ce8023001c20984150006005c0088f12802f000c0038413279a10540bf86b30d621ad40d982610246045c04c8da90a9636d2008c0071dda3b8472582611a9239b2004c0030e061c2433c80091bd63a940018f0f000e1acc34886b10d2e3c3433580111dd614249e685e91002020409883b4802300240088e2503c2001c07386b11e1a01b43598411090a032c0098c2d010206cc0ac8ebf02de098c3c18787002e0edc90e401380061a543488a108023000c0048f0f1d4a3c343358deb00be0aec00381d10022104476f8f0108ee051c22680131b41004678680031e1e1ac477593cd0bd202a2004c003000e1acc38186b10e12002433c93cd082a004401585970a5e169c035815900e60224335803900b23872044c6b30d62375474c813100ef17a4400403980e6001c01c8dd91bc2379c13083271b9d00e635886b302b206cc0988039100217a476b406b80063c4c6f68ea91e0a3bb4713805f03a20aec66e80e108ea20440a1402b8012000c9e680070e121c0c33c8011082a1ac435a854709d200ac0f780e70a0201ac7898ded1d523c147768ee11d82017c15d80e108ea330c1c991b301b63b42035c6b10d6a001c03686b3036630b40ac843902de1e0c3c08787076e41844488713071e34d2015c003279a1c2438186790d661ac435a802b036601cc03581251b6901ce00180071d5a3c246f88ec51c563bc4070847503a20984abc8e7080d7001c0358e9104c2098c08c406b8d621acc0ac81b3057619ac02c80dd007237842f4814903e2345a02cc0071c46387c70c8475074e17a4131811f2c5500e615d86b501ba07440a481251b6d00ae0018f131bda3aa47828eed1dc2389c15d847700be038466181d10199002620980068007001c0048263000600ac35886b5002228fa00bc7030e121a0435986b11d4a39247808edf0cde173c69440038012000c00b8103000e))) (q (ReplayFast.packedGroup 6 0x15e05980ad000200f4211951310c22284058939d28f6015a058c4350161033e02480810c6e00f40568001013a009424580ce8167199c00c4049888a02cc02480948167025401e809d015a000402180930949010e040803d0cce02b40008025003216cc00280830d86470c00380492296027409080b310de010c022404981aa00f405680010cce006400280830d8600942d98169226a012421192548093029425885630abe00dc0e080490a6e011206ac0ad000200f402a8093004a035404186c30942033428881812376029206ac0810cce0154056800101261b6c2b7840b008a123406b80d5138216042c694490766582206bc56f008a015406a8e21138103562b7804500aa00dc06a8ae1014903562d090f116f903362d984cd0d1e205c1718078815b11640b380ad007a027401280cd019f228499840cd847a18d443095112899030e01280b5818600dc05a836100b1030e0618055094600042d980cd00ae1b14a3d9145113a09c4415887d146a472c17193eb00b10336066805906c200da066c0c300aa18fc176803702f60de49ce80a528c606848c68082816b009406680b500ad0336a3d889d10ba012a061d1e10012020205fc45902cd02f6ac49159224502de1b2807e816712c448a83c1094902c60d880708137026ca74801e81374a6c22c809a80ef18dc03b40af86ca009a038c63700e1013e056809c80030004027402f800200ba034c00100d1012e000804a815300040e4408580020212052c00101b1028600081c4813b0004400409b80021eea04cc0010be50256000857081270004ae84091800229e2046c001147d0226000830c81070004602408180022f8a03fc00115d501f60008b2280e7000459f405f80022a4a02cc00117a1015e0008bba80ab00045fa403d800230fa01cc001168500de0008aac80670004585402b80022b0a013c00115f90096000803c8033000461f80eb02cd005631983dd013900462588006800300440008153002a3af403f93e680233cb4000c0010e62115c01c40018072005401586fb002200cc8dd8567007e44a4085808d054a08ec8aa80050a6e00dc627802500321b941eb88851d2641841b480012246009a000c01500022f0a019c039002a0044019800500aa0044004808d046a001400a91350b15015600880090002313c22986e9111e20f48ee80cf00b244ca019c0390056005400884c30002026c02a832d06f201f4447839b006620f40f78d0f211e339a01cc00116a500ae4f8815300024892008c03902a6000402b80730cba004400a8bc324d643ec443808129d20234114805f00550206000805700e6197400a8bc321f62214830801106ca2caca178b2880e71ccc039801100024e0a039c00100ae01cc28e8d3680e701cc35c800100ae49ac01c8011268248941148013011901ce0008011002a4caa02bc03902a6015c01c8011002a00041b28b2f0d7246ecae985190dd222148308b29285e11640894057802200041b28af502a600e602b8039002a042c75e93e729f63cb42ef403980e6026c4429061110e217400a89f105da48a401c407396a2004202bc01100022a2a01dc0810a86421a008c00100222d4c039803b00ae170c33a405780e600440008bed00761cc40859193111e1e1402b801506d2537471e8c8329ce07bc43680b124d62ecc12e851d1f320c0c0b5403b807605f202bc07302fa124401dc18d007500460a9817d13e201cc00a807f0c5a33fc008805708fe02442b6407f831a177a039c0151d7a005400081531855016600091091dfe2b8c2468b2a808f15a402c40438bf6516ca524037800233c4594402780023dc200dd011239618fc03e4001802a006c07f809b110e210c013808d0452481c01b80010962001c356849f033a49841b2933716790006013808d045200dc00085cb0216006c04d88871086175c0ce83c10bea041c27284e30e0214fc07640378036011c04d8887102a210c07f8037033e0f1c2288a6f0d060bec021403780e600dc013800100fe026c4429061002a04fc6348c6b285e31b203fc02701fe026c44388430452481c9344073808e026c443884301fe009c03980e914dd01ce013835d06c22a6a023c0ff004e026c4438843011a08a49039323033900de22c8000804f53a400080370036026c443884301fe18dc197808109e2011c1149207004d011e09f833e804f0054013836516722cf49a68b30806f0024a748015003603fc0008637006e28f47a28a8323a100de01b80270036026c44380ff0bea08a41ae80010c6e0d9409f926115062b5a01bc01b0136221c07f80270bea08a41ae801500020d9409f8ada804f000400d80ff01362234013803b002a221c421863702fa06745418229027e0c22013c6370ecd000600d875f006e006c0008027245252da013c0010036026c4438027006e00545d3885d2352529c1389155296d009e01b8ba10003000400a80370036026c443884301fe179c89d802700e50006000835d006e006c04d888520c2005425f8ebd24522db2000c01b065a005401b8b5d269a2d5412b922900022d1c0be801b013622343a2888710ba03fc17f94590efa020c3094037803600541b18037008e05f431f863d186648a45b9404786c600ea01bc3630dc6059c00d809b111a1d1499f817901c2221c1b1885d108605f40ce91a32b0d) (q (ReplayFast.packedGroup 6 0x7a000c099012a0064008836500020332001c099017e025401683650006001400880008007028c001400581260332001c00d015e029400f809501320d94001807d21b625f428d90fc800701440364001804a11641468039010a01f4003939d03420024019800502e2009c0528003002a00040098229001e585486d401585da48a40144009a2aa09c498b8015113a1914000400780fa11640428039004a00ac00b8033262e227444f884310ba006c000877d2a26108c00391e1004201fc0048026800f16cc01c800f045217541e082350476000c432849f0942009c024801d24ea03d4003401ba62e227442e803e802f01f422c8085004a005c1388d7f003500864c284a30c46008200dc025000a009c0158039000216cc00d84a3004351ec02d80c28037009422c80850072003c00085b304520004002802700561b1400182e50e26227442187c9015621f200bc03900561b1482a877d289a013c000401388b2021401c85cb004a1bec176939d22aa068413880150066004c3e587c710c220a400d944d007a027200ad15504e24e740d082ed0df6463498b800f00a6227411c885d009600d4a26809c80274554138800502e2009c052808d0a360bf4345868d235a5622007c01506fa003c3838d26801f005405980b9018e06fc356845906fa0d5c012827100060bcc355939d035a0314003801308460c4405083a10e0a0ac4007813700023a9c4308365114200e40428712802b008405d827f0f560aac04f802306f60ab418580c90116005c00a4021802200bc010801580060bb401d808312d60bcc35680430e0a1c3400a803702020102021c6ad055a0ac41a58351012e00dc38380419c7a4af201bd477000d0086011802f0d5a000c041804500860054065809f016200dc155401588b2394401286ab0d421ab40018015000200848fa82ab01ca0e840f2800708464ddc9ed804080431ab422c827106a2001c21192b31d4e00141b2886300e601f403f802101a10116386870700a240bc156809f06964692021c02f0d5a18dc028803b015a001c1a882ac80770144035863705ea01ba01bc351000d00563558037002a0fc44b540378d5604dc17982f50d5a35fc842834b06a220ec00783a10e0e001a017c459000602040018037004a00ec02180010b660d9403e9229008a00ac017803305ca01e471087d1014a45148ac90ea808b0014914802b008a2284a3d4045900621843be82710f560aac03f802108a9010e31a92c6807b0114047403b804a0a3404e8029000218d4360863f22824a544ac82ad00a609c41aa924d289900a604e85b70d8200a431f833d00f20484422884f014e350c90391130ce626b403082b7139a038423a87bf0252384c1b892fe806f020c001402990e221bc42e90610179008601383c700fd005e19a800c800b034c002401380e201dc0654011a37600366c08021017e360400980b71b020294006832d00260084014845900221ccc012801f006e010c02380571b36028400080170f8e41841b280cd28f600e200bc0250b660b941b29357019a00e40428033045e51ec92a9145113a227c450842510fa1f443a284ab002e018c30a8738806f3604006832d002600840148025003e11642138365019a00e404286c522ae44f492a401f803e0252016c36306ca017a014c3650055004e6c087330042004c04a40219b020262006cfcb1b020b24006838900b100366c080991b02029403a82c900221ccc1d185a3004a31441ae800d005201340108095148615dc0668001001a0da409580c1024a03b46b98f9b0122028403340218afa1d92008c011020e360401d808c8023004408380210cf500462b387330a6e16b401b81072be6004435486a50d3e021c845800120da14dc1e0920f0c5208041038065014a022415e8411005a00f405a84a509120106304809c806f021c0838201072641b41f483d72be6440c4b18094805b00b4043803700ba0104043856700da015202ec087006e0d9c054402d810e1bdc2b3802d0002013404c402d810e02940868107241e1bdc03d802b05ca00bc04d8089008201a406787cf21d60da404c80870082159c399806d074201fc012805d0b6600b404e40cf85ca021c083920f014a01a4253887d0b66009201ec03d021a00e2066c08102cd001600280988127116404c408386ca00e2040c36500e5016600c809880ab000c02c81a300321c9c040809b02ce1bdc026817d000216cc02a800501063d7431e809d0a6e042202ac08100aa024c251844e817f000c04a40b58a921652003c55f000d02ce0d78006816310dc00340ad886a001a03bc581000d01c62c2800680af15bc00340538362001a025c4bd000d01262b18006808f15840034045896e001a021c6f9000d00fe0a6804a8043026c0dc4003803200840018019004201dc0228007007e015402389c100a6010a023c007008600fc02a8019004201dc022803700a6480c0524043807e015400c802100ee01140418181102600da01fc0090043007c00cc0bf012a00fc0408021000e199c05680010086015401280190946490201fc021000e00f431b8095004a02d402380448043025401280cf0df2012404085650c6e00840568001007e015c05881b10df2159431b802107aa01c2058c565206200f48fd8e8f273a12a424f80a100aa060423283c10199) (ReplayFast.packedGroup 0 0x16024c00180010062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38860 : (runProg 6 (evenMask 217) (s38860,get4 s38860 0) p38860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h84 h88 h90 h96 h100 h104 h111 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s38860 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R Z7590 u28 28),(R u1 Z3 1)⟩,⟨(R u96 Z794 96),(R Z4790 u90 90),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1791,(R (R Z5386 u90 90) u117 117),Z1791,Z1791⟩,⟨Z2656,Z6260,Z2656,Z2656⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3840,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1054,(R Z4926 u78 78),Z1054,Z1054⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5570,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R (R (R Z2930 u88 88) u104 104) u116 116),Z6472,(R (R (R Z2930 u88 88) u104 104) u116 116),(R (R (R Z2930 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4119 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1355,(R Z5021 u78 78),Z1355,Z1355⟩,⟨Z2230,(R Z5828 u117 117),Z2230,Z2230⟩,⟨(R u126 Z3198 126),(R Z6674 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z582,Z4414,Z582,Z582⟩,⟨(R u96 Z1584 96),Z5278,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u111 Z2438 111),Z6032,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3432,(R Z7042 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3722,(R (R (R Z7695 u28 28) u88 88) u116 116),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z4850,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z5402 u90 90),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2735,Z6328,Z2735,Z2735⟩⟩,⟨⟨(R Z296 u69 69),Z3884,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1099 u54 54),(R (R Z4944 u78 78) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u57 Z2086 57),Z5736,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2957 121),(R (R Z6514 u88 88) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4255 u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1388,(R Z5039 u78 78),Z1388,Z1388⟩,⟨(R Z2264 u36 36),Z5856,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u126 Z3291 126),Z6744,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z599,Z4595,Z599,Z599⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),(R Z5307 u117 117),(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6086,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3491,(R Z7124 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3775,(R (R Z7762 u28 28) u104 104),(R u1 Z42 1)⟩,⟨Z909,Z4867,Z909,Z909⟩,⟨(R (R Z1922 u69 69) u117 117),Z5423,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2830,Z6376,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z328 71),Z4027,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R Z4963 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2131,Z5773,Z2131,Z2131⟩,⟨(R u57 Z3029 57),(R (R Z6562 u28 28) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z523,(R (R Z4298 u90 90) u117 117),Z523,Z523⟩,⟨(R u30 Z1450 30),(R Z5055 u78 78),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u100 Z2285 100),Z5954,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3326,Z6852,Z3326,Z3326⟩⟩,⟨⟨Z657,Z4699,Z657,Z657⟩,⟨Z1712,(R Z5330 u90 90),Z1712,Z1712⟩,⟨(R u121 Z2541 121),(R Z6162 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3548,Z7169,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3806,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1004 84),Z4889,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1968,(R Z5505 u117 117),Z1968,Z1968⟩,⟨(R Z2875 u117 117),Z6422,(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4091 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5005 u78 78),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2185,Z5799,Z2185,Z2185⟩,⟨Z3069,(R Z6622 u116 116),Z3069,Z3069⟩⟩,⟨⟨Z555,Z4343,Z555,Z555⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5218 u117 117),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2377 126),(R Z5992 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3380,(R Z6899 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4749 u78 78),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u100 Z1749 100),(R Z5370 u90 90),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2610 u116 116),Z6206,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3632,(R Z7322 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R (R Z7595 u28 28) u116 116),(R u1 Z7 1)⟩,⟨(R u96 Z804 96),(R (R Z4795 u90 90) u117 117),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1797 100),(R Z5390 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2660 u116 116),(R Z6276 u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3860,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z4930 u78 78),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5578,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u57 Z2945 57),Z6480,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z447,Z4199,Z447,Z447⟩,⟨(R Z1365 u28 28),(R Z5026 u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2239,(R Z5834 u117 117),Z2239,Z2239⟩,⟨(R u126 Z3204 126),(R Z6686 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z586,Z4531,Z586,Z586⟩,⟨(R u96 Z1589 96),Z5287,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u111 Z2446 111),Z6052,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3441,Z7064,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3733,(R (R Z7732 u88 88) u116 116),(R u65 Z27 65)⟩,⟨Z864,(R Z4855 u117 117),Z864,Z864⟩,⟨Z1885,(R Z5406 u90 90),Z1885,Z1885⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6344 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z3935,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1121,(R (R (R Z4948 u78 78) u90 90) u117 117),Z1121,Z1121⟩,⟨(R u57 Z2097 57),Z5753,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2961 121),(R (R Z6526 u88 88) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4275 u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1392,(R (R Z5043 u78 78) u117 117),Z1392,Z1392⟩,⟨(R u100 Z2270 100),Z5860,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3301 126),(R Z6754 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z621,Z4610,Z621,Z621⟩,⟨(R u1 Z1666 1),(R Z5313 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 Z2490 111),Z6114,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3503,(R (R Z7135 u28 28) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3782,(R Z7821 u116 116),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),Z4871,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1928,(R Z5477 u117 117),Z1928,Z1928⟩,⟨Z2839,Z6386,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z332 71),Z4046,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z4969 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2145,Z5778,Z2145,Z2145⟩,⟨(R u57 Z3033 57),Z6576,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z535,(R Z4303 u90 90),Z535,Z535⟩,⟨(R Z1473 u61 61),(R Z5197 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2295,Z5964,Z2295,Z2295⟩,⟨Z3339,Z6886,Z3339,Z3339⟩⟩,⟨⟨(R u30 Z669 30),(R Z4734 u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1731,(R Z5334 u90 90),Z1731,Z1731⟩,⟨(R Z2556 u117 117),Z6176,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3564,Z7220,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z4893,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R Z1973 u104 104),(R Z5538 u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2884,(R Z6432 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R (R Z386 u88 88) u104 104),(R Z4098 u78 78),(R (R Z386 u88 88) u104 104),(R (R Z386 u88 88) u104 104)⟩,⟨(R u57 Z1244 57),(R Z5009 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2189,Z5804,Z2189,Z2189⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6636 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z564,(R Z4355 u117 117),Z564,Z564⟩,⟨Z1553,Z5227,Z1553,Z1553⟩,⟨(R u126 Z2388 126),Z6002,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3386,Z6942,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z748 71),Z4774,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1753 100),(R Z5374 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2619,(R Z6216 u104 104),Z2619,Z2619⟩,⟨Z3641,(R Z7418 u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,(R Z7621 u116 116),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z4809 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1848 100),(R Z5394 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2664 u116 116),Z6294,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z269,Z3864,Z269,Z269⟩,⟨(R u30 Z1078 30),(R Z4934 u78 78),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2046,(R Z5583 u117 117),Z2046,Z2046⟩,⟨(R u121 Z2949 121),(R (R Z6494 u28 28) u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z454,Z4223,Z454,Z454⟩,⟨Z1373,(R Z5031 u78 78),Z1373,Z1373⟩,⟨Z2246,Z5840,Z2246,Z2246⟩,⟨Z3211,Z6700,Z3211,Z3211⟩⟩,⟨⟨Z590,Z4551,Z590,Z590⟩,⟨Z1605,Z5296,Z1605,Z1605⟩,⟨(R u111 Z2451 111),(R Z6060 u88 88),(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3447,(R Z7080 u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3739,(R (R Z7743 u28 28) u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z885 u20 20),Z4859,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1897,(R Z5410 u90 90),Z1897,Z1897⟩,⟨(R u126 Z2813 126),Z6354,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z315 7),Z3983,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z4952 u78 78),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u121 Z2115 121),(R Z5757 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6536 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z503,(R Z4283 u90 90),Z503,Z503⟩,⟨(R u96 Z1427 96),(R (R Z5047 u78 78) u117 117),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u100 Z2276 100),(R Z5864 u117 117),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 (R u96 Z3305 96) 126),(R Z6762 u116 116),(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨Z644,Z4627,Z644,Z644⟩,⟨(R u65 Z1694 65),(R Z5320 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),(R Z6132 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,(R Z7147 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R Z7842 u116 116),(R u65 Z67 65)⟩,⟨(R u84 Z947 84),Z4875,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5484 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2857,Z6400,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4057 u78 78) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z4973 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5782,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),(R Z6594 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z544,(R Z4311 u90 90),Z544,Z544⟩,⟨Z1490,(R Z5201 u90 90),Z1490,Z1490⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z5976,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3353,(R Z6890 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z710 7),(R Z4740 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1736 u36 36),(R Z5338 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6184,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3575,(R (R Z7255 u28 28) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3827,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1023,Z4897,Z1023,Z1023⟩,⟨Z1977,Z5545,Z1977,Z1977⟩,⟨(R (R Z2899 u54 54) u64 64),Z6446,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4105 u78 78) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z5013 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2213,Z5809,Z2213,Z2213⟩,⟨Z3120,Z6650,Z3120,Z3120⟩⟩,⟨⟨Z573,Z4367,Z573,Z573⟩,⟨Z1572,Z5233,Z1572,Z1572⟩,⟨(R u111 Z2429 111),(R Z6010 u104 104),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3413,(R (R Z6990 u88 88) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z765,Z4779,Z765,Z765⟩,⟨Z1757,(R (R Z5378 u90 90) u117 117),Z1757,Z1757⟩,⟨Z2626,Z6230,Z2626,Z2626⟩,⟨Z3647,(R Z7510 u116 116),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,(R Z7676 u116 116),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R Z4822 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5398 u90 90),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2671,(R Z6310 u28 28),Z2671,Z2671⟩⟩,⟨⟨Z289,Z3880,Z289,Z289⟩,⟨(R u30 Z1087 30),(R (R Z4938 u78 78) u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2054,Z5719,Z2054,Z2054⟩,⟨(R u121 Z2953 121),(R Z6506 u88 88),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z461,Z4243,Z461,Z461⟩,⟨Z1378,(R Z5035 u78 78),Z1378,Z1378⟩,⟨Z2254,Z5846,Z2254,Z2254⟩,⟨(R u111 Z3254 111),Z6733,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z594,Z4563,Z594,Z594⟩,⟨(R u96 Z1651 96),(R Z5303 u117 117),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2472,Z6076,Z2472,Z2472⟩,⟨Z3471,(R Z7105 u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R (R Z7754 u28 28) u104 104),(R u1 Z38 1)⟩,⟨Z897,Z4863,Z897,Z897⟩,⟨(R Z1918 u117 117),(R (R Z5414 u90 90) u117 117),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R Z2821 u117 117),(R Z6362 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4010,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z4959 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),Z5768,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3019 57),(R Z6548 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z517,(R Z4291 u90 90),Z517,Z517⟩,⟨(R u96 Z1439 96),(R (R Z5051 u78 78) u117 117),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2280,Z5868,Z2280,Z2280⟩,⟨Z3319,(R Z6808 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z651 u69 69),Z4667,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u65 Z1701 65),(R Z5324 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2522 57),Z6144,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3533,(R Z7163 u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z961,(R Z4885 u117 117),Z961,Z961⟩,⟨Z1956,Z5500,Z1956,Z1956⟩,⟨Z2869,(R Z6410 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z340 7),(R Z4079 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z4977 u78 78),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2175,Z5787,Z2175,Z2175⟩,⟨(R u121 Z3057 121),Z6604,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z548,Z4330,Z548,Z548⟩,⟨(R Z1498 u94 94),(R Z5205 u90 90),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u111 Z2332 111),Z5984,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3372,Z6894,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R Z4745 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1741 100),(R Z5366 u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2596,(R Z6194 u28 28),Z2596,Z2596⟩,⟨Z3610,Z7279,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3831,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1046,Z4903,Z1046,Z1046⟩,⟨(R u7 Z1990 7),Z5560,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2926 u88 88) u116 116),(R Z6456 u28 28),(R (R Z2926 u88 88) u116 116),(R (R Z2926 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4111 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1293 30),(R (R Z5017 u78 78) u117 117),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u111 Z2222 111),Z5815,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6660,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z578,Z4391,Z578,Z578⟩,⟨(R u96 Z1580 96),Z5270,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u111 Z2433 111),(R Z6022 u116 116),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3425,(R (R Z6999 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R Z779 u32 32),(R Z4784 u90 90),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1787 u36 36),(R Z5382 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2635,Z6244,Z2635,Z2635⟩,⟨Z3663,(R Z7568 u28 28),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R Z7591 u28 28),(R u1 Z4 1)⟩,⟨(R u96 Z801 96),(R Z4792 u90 90),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1793 100),(R Z5387 u90 90),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2657,Z6264,Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3854,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1070 u69 69),(R Z4927 u78 78),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2019 71),(R Z5573 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),(R Z6474 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4191 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,(R Z5022 u78 78),Z1358,Z1358⟩,⟨(R u111 Z2232 111),Z5829,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u126 Z3200 126),(R Z6676 u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z583,Z4419,Z583,Z583⟩,⟨(R u96 Z1585 96),Z5280,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u111 Z2439 111),Z6036,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3433,(R Z7043 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3725,(R (R Z7696 u28 28) u88 88),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z4852,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z5403 u90 90),Z1871,Z1871⟩,⟨Z2738,(R Z6330 u104 104),Z2738,Z2738⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z3885,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨Z1108,(R (R Z4945 u78 78) u90 90),Z1108,Z1108⟩,⟨(R u57 Z2089 57),Z5740,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2958 121),(R (R Z6516 u88 88) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4259 u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1389,(R Z5040 u78 78),Z1389,Z1389⟩,⟨(R Z2266 u36 36),(R Z5857 u117 117),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u126 Z3292 126),(R Z6746 u116 116),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z609,Z4598,Z609,Z609⟩,⟨(R u96 (R (R Z1658 u88 88) u94 94) 96),(R Z5309 u117 117),(R u96 (R (R Z1658 u88 88) u94 94) 96),(R u96 (R (R Z1658 u88 88) u94 94) 96)⟩,⟨(R u111 Z2484 111),Z6100,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3498,(R (R Z7126 u88 88) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3776,(R (R Z7764 u28 28) u116 116),(R u1 Z44 1)⟩,⟨(R Z915 u90 90),Z4868,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5427 u117 117),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2833,Z6380,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z329 71),Z4030,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R Z4964 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z5774,Z2136,Z2136⟩,⟨(R u57 Z3030 57),(R (R Z6564 u28 28) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z526,(R (R Z4299 u90 90) u117 117),Z526,Z526⟩,⟨(R u30 Z1455 30),(R Z5056 u78 78),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u100 Z2286 100),Z5956,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3328,(R Z6879 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u30 Z658 30),Z4702,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1718,(R Z5331 u90 90),Z1718,Z1718⟩,⟨(R u121 Z2542 121),(R Z6164 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3550,(R Z7192 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3808,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1010 84),(R Z4890 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1969,Z5506,Z1969,Z1969⟩,⟨Z2876,Z6424,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z361 71),(R Z4094 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R Z5006 u78 78),Z1235,Z1235⟩,⟨Z2186,Z5800,Z2186,Z2186⟩,⟨Z3071,Z6628,Z3071,Z3071⟩⟩,⟨⟨Z557,Z4346,Z557,Z557⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5221,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u126 Z2380 126),Z5994,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3382,Z6900,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z742 71),(R Z4750 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1750 100),(R Z5371 u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2611,Z6208,Z2611,Z2611⟩,⟨Z3633,(R (R Z7360 u28 28) u116 116),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3691,(R Z7596 u28 28),(R u1 Z9 1)⟩,⟨(R Z806 u78 78),(R Z4796 u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u100 Z1799 100),(R Z5391 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2661 u116 116),Z6280,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z4931 u78 78),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2038,Z5580,Z2038,Z2038⟩,⟨(R u57 Z2946 57),(R Z6486 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z450,Z4211,Z450,Z450⟩,⟨Z1369,(R Z5027 u78 78),Z1369,Z1369⟩,⟨Z2242,Z5835,Z2242,Z2242⟩,⟨(R u126 Z3205 126),(R Z6688 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z587,(R Z4539 u117 117),Z587,Z587⟩,⟨Z1592,Z5289,Z1592,Z1592⟩,⟨(R u111 Z2448 111),Z6054,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3443,(R Z7071 u88 88),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R Z7734 u28 28),(R u65 Z31 65)⟩,⟨Z873,Z4856,Z873,Z873⟩,⟨Z1888,(R Z5407 u90 90),Z1888,Z1888⟩,⟨(R (R Z2744 u54 54) u61 61),Z6346,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z3943,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z4949 u78 78) u90 90),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u57 Z2099 57),Z5754,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2962 121),(R (R Z6528 u88 88) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4278 u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1393,(R Z5044 u78 78),Z1393,Z1393⟩,⟨Z2271,Z5861,Z2271,Z2271⟩,⟨(R u126 Z3302 126),Z6755,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z625,Z4614,Z625,Z625⟩,⟨(R u1 Z1672 1),(R Z5316 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2493,Z6118,Z2493,Z2493⟩,⟨Z3505,(R Z7136 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,Z7822,(R u65 Z64 65)⟩,⟨(R Z942 u20 20),(R Z4872 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1931,Z5478,Z1931,Z1931⟩,⟨Z2848,(R Z6394 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4053 u78 78),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1169 71),(R Z4970 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2151,(R Z5779 u117 117),Z2151,Z2151⟩,⟨(R u57 Z3034 57),Z6580,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z540,(R Z4306 u90 90),Z540,Z540⟩,⟨Z1484,(R Z5198 u90 90),Z1484,Z1484⟩,⟨Z2313,Z5968,Z2313,Z2313⟩,⟨Z3341,Z6887,Z3341,Z3341⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4735 u78 78) u90 90),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1732,(R Z5335 u90 90),Z1732,Z1732⟩,⟨Z2560,Z6178,Z2560,Z2560⟩,⟨Z3568,(R (R Z7238 u28 28) u88 88),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3824,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4894 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1974 u104 104),Z5539,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2885,Z6436,Z2885,Z2885⟩⟩,⟨⟨Z387,(R Z4099 u78 78),Z387,Z387⟩,⟨(R u57 Z1248 57),(R Z5010 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z5805,Z2198,Z2198⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6638,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),Z4358,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1566,Z5228,Z1566,Z1566⟩,⟨(R u126 Z2391 126),Z6004,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3388,(R Z6957 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z4775,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u100 Z1754 100),(R Z5375 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2620,Z6218,Z2620,Z2620⟩,⟨Z3642,(R (R Z7451 u28 28) u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,Z7622,(R u1 Z14 1)⟩,⟨(R u1 Z823 1),Z4816,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1853 100),(R Z5395 u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2665,Z6300,Z2665,Z2665⟩⟩,⟨⟨Z270,Z3866,Z270,Z270⟩,⟨Z1079,(R Z4935 u78 78),Z1079,Z1079⟩,⟨Z2050,Z5584,Z2050,Z2050⟩,⟨(R u121 Z2950 121),(R (R Z6496 u28 28) u88 88),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z456,Z4227,Z456,Z456⟩,⟨Z1375,(R (R Z5032 u78 78) u117 117),Z1375,Z1375⟩,⟨Z2248,Z5841,Z2248,Z2248⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6710 u116 116),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z591,Z4554,Z591,Z591⟩,⟨(R u96 Z1638 96),Z5297,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u111 Z2452 111),(R Z6062 u28 28),(R u111 Z2452 111),(R u111 Z2452 111)⟩,⟨Z3454,(R Z7093 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3756,(R (R Z7746 u28 28) u116 116),Z35⟩,⟨(R Z887 u20 20),Z4860,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1899,(R Z5411 u90 90),Z1899,Z1899⟩,⟨(R u126 Z2815 126),Z6356,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3986 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,(R Z4955 u78 78),Z1129,Z1129⟩,⟨(R u121 Z2117 121),Z5758,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6538 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z512,(R Z4286 u90 90),Z512,Z512⟩,⟨(R u84 Z1428 84),(R Z5048 u78 78),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u100 Z2277 100),(R Z5865 u117 117),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z6783 u28 28),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z4643,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨(R u65 Z1695 65),(R Z5321 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),Z6134,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3521,(R Z7156 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z948 84),Z4882,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5494,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2858,Z6404,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4059 u78 78) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z4974 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5783 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),(R Z6596 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z545,Z4315,Z545,Z545⟩,⟨(R Z1495 u94 94),(R Z5202 u90 90),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5978,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3355,(R Z6891 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z713 7),(R Z4741 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1738 u36 36),(R Z5339 u90 90),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6188,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3579,(R Z7256 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3828,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1032,(R Z4900 u117 117),Z1032,Z1032⟩,⟨(R u7 Z1981 7),Z5546,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6448,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4107 u78 78) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z5014 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2214 u47 47),Z5810,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3121 u116 116),Z6652,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z574,Z4379,Z574,Z574⟩,⟨(R Z1574 u32 32),Z5234,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u111 Z2430 111),(R Z6012 u104 104),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3415,(R Z6993 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z771,(R Z4780 u117 117),Z771,Z771⟩,⟨Z1758,(R Z5379 u90 90),Z1758,Z1758⟩,⟨Z2631,Z6232,Z2631,Z2631⟩,⟨Z3649,(R (R Z7520 u88 88) u116 116),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R Z7683 u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),Z4823,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z5399 u90 90) u117 117),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2677,Z6316,Z2677,Z2677⟩⟩,⟨⟨Z292,Z3881,Z292,Z292⟩,⟨Z1088,(R (R Z4941 u78 78) u90 90),Z1088,Z1088⟩,⟨(R Z2055 u36 36),Z5722,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2954 121),(R Z6508 u88 88),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z462,Z4247,Z462,Z462⟩,⟨Z1379,(R Z5036 u78 78),Z1379,Z1379⟩,⟨Z2255,Z5850,Z2255,Z2255⟩,⟨(R u111 Z3256 111),(R Z6737 u88 88),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z596,Z4570,Z596,Z596⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),Z5304,(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6080,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3472,Z7106,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R (R Z7757 u28 28) u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z902 84),(R Z4864 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1919 u69 69),(R Z5415 u90 90),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2825,(R Z6364 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),Z4011,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R Z4960 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),Z5769,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3020 57),(R (R Z6550 u28 28) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z518,(R Z4294 u90 90),Z518,Z518⟩,⟨(R u84 Z1440 84),(R (R Z5052 u78 78) u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2281,(R Z5869 u117 117),Z2281,Z2281⟩,⟨Z3320,Z6811,Z3320,Z3320⟩⟩,⟨⟨Z653,Z4671,Z653,Z653⟩,⟨(R u65 Z1703 65),(R Z5325 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2524 57),(R Z6150 u104 104),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3545,(R (R Z7165 u104 104) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z88,Z3801,Z88,Z88⟩,⟨Z969,Z4886,Z969,Z969⟩,⟨Z1957,Z5502,Z1957,Z1957⟩,⟨(R Z2872 u117 117),(R Z6412 u28 28),(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4083 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1205 u20 20),(R Z4978 u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2177,Z5788,Z2177,Z2177⟩,⟨(R u121 Z3058 121),Z6608,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z550,Z4331,Z550,Z550⟩,⟨Z1499,(R Z5206 u90 90),Z1499,Z1499⟩,⟨(R u111 Z2334 111),(R Z5986 u88 88),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3373,Z6895,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z733 71),(R Z4746 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1743,(R Z5367 u90 90),Z1743,Z1743⟩,⟨Z2605,(R Z6196 u28 28),Z2605,Z2605⟩,⟨Z3611,(R (R Z7285 u104 104) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3833,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1047,(R (R Z4921 u78 78) u90 90),Z1047,Z1047⟩,⟨(R u7 Z1993 7),(R Z5562 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2927 u88 88) u104 104) u116 116),Z6460,(R (R (R Z2927 u88 88) u104 104) u116 116),(R (R (R Z2927 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4114 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 Z1305 30),(R Z5018 u78 78),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2224,Z5816,Z2224,Z2224⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6666 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z579,Z4399,Z579,Z579⟩,⟨(R u96 Z1581 96),Z5272,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u111 Z2434 111),Z6026,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3427,(R Z7025 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z780,(R Z4785 u90 90),Z780,Z780⟩,⟨(R Z1788 u36 36),(R Z5383 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2651,Z6248,Z2651,Z2651⟩,⟨Z3665,(R (R Z7578 u28 28) u88 88),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R (R Z7592 u28 28) u104 104),(R u1 Z5 1)⟩,⟨Z802,(R Z4793 u90 90),Z802,Z802⟩,⟨(R u100 Z1794 100),(R Z5388 u90 90),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2658,Z6268,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3858,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z4928 u78 78),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5576,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u57 Z2940 57),(R Z6476 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z436,Z4194,Z436,Z436⟩,⟨(R Z1363 u28 28),(R Z5023 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u111 Z2233 111),Z5831,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u126 Z3201 126),(R (R Z6682 u104 104) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z584,Z4515,Z584,Z584⟩,⟨(R u96 Z1586 96),Z5283,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u111 Z2440 111),Z6040,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3437,Z7044,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3727,(R (R Z7716 u88 88) u116 116),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z4853,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1877,(R (R Z5404 u90 90) u117 117),Z1877,Z1877⟩,⟨(R (R Z2740 u54 54) u61 61),Z6334,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z3911 u90 90),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1109,(R (R Z4946 u78 78) u90 90),Z1109,Z1109⟩,⟨(R u57 Z2093 57),Z5741,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2959 121),(R Z6518 u88 88),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4271 u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1390,(R Z5041 u78 78),Z1390,Z1390⟩,⟨(R Z2268 u36 36),(R Z5858 u117 117),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u126 Z3293 126),Z6749,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z615,Z4599,Z615,Z615⟩,⟨Z1659,Z5310,Z1659,Z1659⟩,⟨(R u111 Z2486 111),Z6102,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3500,(R (R Z7132 u28 28) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3778,(R Z7765 u28 28),(R u1 Z45 1)⟩,⟨Z917,Z4869,Z917,Z917⟩,⟨Z1924,Z5475,Z1924,Z1924⟩,⟨Z2834,(R Z6382 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z330 71),Z4038,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R Z4965 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2138,Z5776,Z2138,Z2138⟩,⟨(R u57 Z3031 57),(R Z6566 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z529,(R Z4301 u90 90),Z529,Z529⟩,⟨Z1461,(R Z5193 u90 90),Z1461,Z1461⟩,⟨(R u100 Z2288 100),Z5958,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3335,Z6884,Z3335,Z3335⟩⟩,⟨⟨Z663,(R Z4718 u117 117),Z663,Z663⟩,⟨Z1720,(R Z5332 u90 90),Z1720,Z1720⟩,⟨(R u121 Z2547 121),Z6166,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3551,Z7198,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3818,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1017 84) u88 88),Z4891,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R Z1971 u104 104),Z5507,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2877 u117 117),Z6428,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4095 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1239 57),(R Z5007 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,Z5802,Z2187,Z2187⟩,⟨(R (R Z3092 u58 58) u64 64),Z6632,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z559,Z4347,Z559,Z559⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5224,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u126 Z2382 126),Z5996,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3384,(R Z6915 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z745 71),(R Z4768 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1751 100),(R Z5372 u90 90),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2612 u116 116),Z6212,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3635,(R Z7413 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3692,Z7612,(R u1 Z10 1)⟩,⟨Z811,(R Z4797 u90 90),Z811,Z811⟩,⟨Z1817,(R Z5392 u90 90),Z1817,Z1817⟩,⟨(R Z2662 u116 116),(R Z6288 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z267,Z3862,Z267,Z267⟩,⟨Z1076,(R Z4932 u78 78),Z1076,Z1076⟩,⟨Z2044,(R Z5581 u117 117),Z2044,Z2044⟩,⟨(R u57 Z2947 57),(R Z6488 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z452,Z4215,Z452,Z452⟩,⟨Z1370,(R Z5028 u78 78),Z1370,Z1370⟩,⟨Z2243,Z5836,Z2243,Z2243⟩,⟨(R u126 Z3207 126),(R Z6694 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z588,Z4543,Z588,Z588⟩,⟨Z1594,Z5290,Z1594,Z1594⟩,⟨(R u111 Z2449 111),Z6056,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3445,(R Z7072 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R Z7740 u28 28),(R u65 Z32 65)⟩,⟨Z882,Z4857,Z882,Z882⟩,⟨Z1893,(R (R Z5408 u90 90) u117 117),Z1893,Z1893⟩,⟨(R u126 Z2809 126),Z6348,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z310 7),(R Z3975 u78 78),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z4950 u78 78) u90 90),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u57 Z2102 57),Z5755,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2963 121),(R Z6530 u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z493,(R Z4279 u90 90),Z493,Z493⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5045 u78 78),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2272,Z5862,Z2272,Z2272⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z6759 u104 104),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z637,Z4615,Z637,Z637⟩,⟨(R u65 Z1689 65),(R Z5317 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2506 u104 104),(R Z6126 u88 88),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3506,Z7141,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3786,(R Z7838 u116 116),(R u65 Z65 65)⟩,⟨(R u84 Z944 84),Z4873,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1937,Z5479,Z1937,Z1937⟩,⟨Z2850,(R Z6396 u116 116),Z2850,Z2850⟩⟩,⟨⟨Z334,(R Z4054 u78 78),Z334,Z334⟩,⟨(R u71 Z1171 71),(R Z4971 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5780,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3045 121),(R Z6584 u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z541,(R Z4307 u90 90),Z541,Z541⟩,⟨Z1485,(R Z5199 u90 90),Z1485,Z1485⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z5972,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3351,Z6888,Z3351,Z3351⟩⟩,⟨⟨Z705,(R Z4736 u78 78),Z705,Z705⟩,⟨(R Z1734 u36 36),(R (R Z5336 u90 90) u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2570,Z6180,Z2570,Z2570⟩,⟨Z3572,(R (R Z7252 u28 28) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z4895,(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨Z1975,Z5541,Z1975,Z1975⟩,⟨Z2888,(R Z6442 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z389 1),(R Z4102 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),(R Z5011 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2210 u47 47),Z5806,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3118 u116 116),(R Z6646 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z570 u28 28),Z4359,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1569,(R Z5231 u117 117),Z1569,Z1569⟩,⟨(R Z2396 u78 78),Z6006,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3390,(R Z6961 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z4776,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1755,(R Z5376 u90 90),Z1755,Z1755⟩,⟨Z2623,(R Z6226 u116 116),Z2623,Z2623⟩,⟨Z3644,(R Z7484 u116 116),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R (R Z7641 u88 88) u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z4817,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1859 100),(R Z5396 u90 90),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2667,Z6304,Z2667,Z2667⟩⟩,⟨⟨Z271,Z3868,Z271,Z271⟩,⟨(R u30 Z1081 30),(R Z4936 u78 78),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2052 u36 36),Z5585,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2951 121),(R Z6500 u88 88),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z459,Z4231,Z459,Z459⟩,⟨Z1376,(R Z5033 u78 78),Z1376,Z1376⟩,⟨Z2249,Z5842,Z2249,Z2249⟩,⟨(R (R Z3233 u61 61) u64 64),Z6713,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z592,Z4555,Z592,Z592⟩,⟨(R u96 Z1639 96),Z5301,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u111 Z2453 111),(R Z6064 u28 28),(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3469,(R Z7097 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R (R Z7752 u28 28) u116 116),(R u1 Z36 1)⟩,⟨(R u84 Z891 84),Z4861,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1902,(R (R Z5412 u90 90) u117 117),Z1902,Z1902⟩,⟨(R u126 Z2816 126),(R Z6358 u88 88),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z317 7),Z3990,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z4956 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z5759,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6542 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z514,(R Z4287 u90 90),Z514,Z514⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z5049 u78 78),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2278,Z5866,Z2278,Z2278⟩,⟨Z3317,Z6789,Z3317,Z3317⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4651,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R u65 Z1698 65),(R Z5322 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2516 57),Z6138,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3524,(R Z7158 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z950 84),Z4883,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5496,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2859,(R Z6406 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z338 7),(R Z4063 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1198,(R (R Z4975 u78 78) u117 117),Z1198,Z1198⟩,⟨Z2166,(R Z5785 u117 117),Z2166,Z2166⟩,⟨(R u121 Z3055 121),Z6600,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z546,Z4326,Z546,Z546⟩,⟨(R Z1496 u94 94),(R Z5203 u90 90),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2321 u47 47) u61 61),Z5980,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3357,Z6892,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z716 7),(R Z4742 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1739 100),(R Z5363 u90 90),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6190 u88 88),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3591,Z7261,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3829,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1038,Z4901,Z1038,Z1038⟩,⟨(R u7 Z1984 7),Z5548,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6450 u88 88),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4109 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5015 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2220 111),(R Z5813 u117 117),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R Z3123 u116 116),(R Z6654 u104 104),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z575,Z4383,Z575,Z575⟩,⟨(R Z1577 u32 32),Z5267,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u111 Z2431 111),Z6014,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3417,(R Z6995 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z773,Z4782,Z773,Z773⟩,⟨Z1763,(R Z5380 u90 90),Z1763,Z1763⟩,⟨Z2632,Z6236,Z2632,Z2632⟩,⟨Z3651,(R (R Z7529 u28 28) u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R (R (R Z7692 u28 28) u88 88) u104 104),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z4825,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5400 u90 90),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6318,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3882,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u30 Z1090 30),(R (R Z4942 u78 78) u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2056 u36 36),Z5724,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u121 Z2955 121),(R Z6510 u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z470,Z4251,Z470,Z470⟩,⟨Z1384,(R Z5037 u78 78),Z1384,Z1384⟩,⟨Z2258,Z5852,Z2258,Z2258⟩,⟨(R u111 Z3257 111),(R Z6738 u28 28),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z597,Z4582,Z597,Z597⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),Z5305,(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6082 u104 104),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3475,(R Z7108 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R (R Z7759 u28 28) u104 104),(R u1 Z40 1)⟩,⟨(R u84 Z903 84),Z4865,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5416 u90 90),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2826,Z6368,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z322 71),Z4023,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R Z4961 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z5771,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),(R (R Z6552 u28 28) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z519,(R Z4295 u90 90),Z519,Z519⟩,⟨Z1447,(R (R Z5053 u78 78) u117 117),Z1447,Z1447⟩,⟨(R u100 Z2282 100),(R Z5871 u117 117),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3321,(R Z6844 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z654,Z4681,Z654,Z654⟩,⟨(R u65 Z1704 65),(R Z5326 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2525 57),(R Z6152 u104 104),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3546,(R Z7166 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3803,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z998 84),Z4887,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1959,(R Z5503 u117 117),Z1959,Z1959⟩,⟨(R Z2873 u117 117),Z6414,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4086 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1206 u32 32),(R Z5002 u78 78),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2180,Z5796,Z2180,Z2180⟩,⟨(R u121 Z3059 121),(R Z6612 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z551,Z4335,Z551,Z551⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5207 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u111 Z2336 111),(R Z5988 u88 88),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3375,(R Z6896 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4747 u78 78) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1744,(R Z5368 u90 90),Z1744,Z1744⟩,⟨(R Z2607 u116 116),Z6200,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3613,(R Z7288 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3835,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1049,(R Z4922 u78 78),Z1049,Z1049⟩,⟨(R u7 Z1996 7),Z5563,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2928 u88 88) u104 104),Z6464,(R (R Z2928 u88 88) u104 104),(R (R Z2928 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4115 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5019 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u111 Z2226 111),Z5825,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u126 Z3195 126),(R Z6668 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z580,(R Z4406 u117 117),Z580,Z580⟩,⟨(R u96 Z1582 96),Z5275,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u111 Z2435 111),Z6028,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3428,(R Z7032 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R Z783 u32 32),(R Z4788 u90 90),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1789 u36 36),(R Z5384 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2652,(R Z6252 u88 88),Z2652,Z2652⟩,⟨Z3670,(R Z7588 u28 28),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R Z7593 u28 28),(R u1 Z6 1)⟩,⟨(R u96 Z803 96),(R Z4794 u90 90),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1796 100),(R Z5389 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2659,Z6272,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3859,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z4929 u78 78),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u71 Z2022 71),(R Z5577 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2941 57),Z6478,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z440,Z4195,Z440,Z440⟩,⟨(R Z1364 u28 28),(R (R Z5025 u78 78) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u111 Z2234 111),(R Z5832 u117 117),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u126 Z3202 126),(R (R Z6684 u104 104) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z585,Z4519,Z585,Z585⟩,⟨(R u96 Z1588 96),Z5284,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u111 Z2444 111),Z6046,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3439,Z7049,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3729,(R (R (R Z7725 u88 88) u104 104) u116 116),(R u65 Z26 65)⟩,⟨Z859,Z4854,Z859,Z859⟩,⟨Z1879,(R Z5405 u90 90),Z1879,Z1879⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6342 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z303 7),Z3919,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1112,(R (R Z4947 u78 78) u90 90),Z1112,Z1112⟩,⟨(R u57 Z2095 57),Z5742,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2960 121),(R Z6520 u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4274 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1391,(R Z5042 u78 78),Z1391,Z1391⟩,⟨Z2269,(R Z5859 u117 117),Z2269,Z2269⟩,⟨(R u126 (R u96 Z3294 96) 126),(R Z6753 u88 88),(R u126 (R u96 Z3294 96) 126),(R u126 (R u96 Z3294 96) 126)⟩⟩,⟨⟨Z620,Z4602,Z620,Z620⟩,⟨(R u1 Z1663 1),Z5311,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2487 111),Z6110,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3501,(R Z7133 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,(R (R Z7768 u28 28) u116 116),(R u65 Z62 65)⟩,⟨(R Z938 u20 20),Z4870,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1925,Z5476,Z1925,Z1925⟩,⟨Z2836,(R Z6384 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z331 71),Z4042,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),(R Z4968 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2140,Z5777,Z2140,Z2140⟩,⟨(R u57 Z3032 57),(R Z6568 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z532,(R Z4302 u90 90),Z532,Z532⟩,⟨Z1464,(R Z5194 u90 90),Z1464,Z1464⟩,⟨Z2291,Z5962,Z2291,Z2291⟩,⟨Z3337,Z6885,Z3337,Z3337⟩⟩,⟨⟨(R u30 Z664 30),Z4721,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1729,(R Z5333 u90 90),Z1729,Z1729⟩,⟨(R u121 Z2548 121),Z6172,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3563,(R Z7217 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3821,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z4892,(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R Z1972 u104 104),Z5508,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2878,(R Z6430 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z365 71),(R Z4097 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),(R (R Z5008 u78 78) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2188,(R Z5803 u117 117),Z2188,Z2188⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6634 u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z561,(R Z4354 u117 117),Z561,Z561⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5225,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u126 Z2386 126),Z5998,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,Z6928,Z3385,Z3385⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z4773,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u100 Z1752 100),(R Z5373 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2613,(R Z6214 u104 104),Z2613,Z2613⟩,⟨Z3637,Z7416,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3694,Z7614,(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R Z4798 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1846 100),(R (R Z5393 u90 90) u117 117),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2663 u116 116),Z6292,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z268,Z3863,Z268,Z268⟩,⟨Z1077,(R (R Z4933 u78 78) u117 117),Z1077,Z1077⟩,⟨Z2045,(R Z5582 u117 117),Z2045,Z2045⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6492,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z453,Z4219,Z453,Z453⟩,⟨Z1372,(R Z5030 u78 78),Z1372,Z1372⟩,⟨Z2245,(R Z5839 u117 117),Z2245,Z2245⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6698,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z589,Z4547,Z589,Z589⟩,⟨Z1597,Z5291,Z1597,Z1597⟩,⟨(R u111 Z2450 111),(R Z6058 u88 88),(R u111 Z2450 111),(R u111 Z2450 111)⟩,⟨Z3446,Z7078,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,(R Z7742 u28 28),(R u65 Z33 65)⟩,⟨Z884,Z4858,Z884,Z884⟩,⟨Z1894,(R Z5409 u90 90),Z1894,Z1894⟩,⟨(R u126 Z2812 126),Z6352,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z314 7),Z3982,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z4951 u78 78) u90 90),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u121 Z2112 121),Z5756,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2964 121),(R Z6532 u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z500,(R Z4282 u90 90),Z500,Z500⟩,⟨(R u96 Z1426 96),(R Z5046 u78 78),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u100 Z2273 100),(R Z5863 u117 117),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 Z3304 126),Z6760,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z641,Z4623,Z641,Z641⟩,⟨(R u65 Z1692 65),(R Z5318 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,(R Z6130 u28 28),Z2507,Z2507⟩,⟨Z3517,Z7146,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3787,Z7839,(R u65 Z66 65)⟩,⟨(R u84 Z945 84),Z4874,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5480,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2856,Z6398,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z335 7),(R Z4055 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z4972 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5781,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z6588,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z543,(R Z4310 u90 90),Z543,Z543⟩,⟨Z1487,(R Z5200 u90 90),Z1487,Z1487⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z5974,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3352,Z6889,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z707 7),(R Z4737 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1735 u36 36),(R Z5337 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2576,Z6182,Z2576,Z2576⟩,⟨Z3574,(R Z7253 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3826,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z4896,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R Z1976 u104 104),Z5542,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2897,(R Z6444 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z392 1),(R Z4103 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R Z5012 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2212 u47 47),Z5808,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3119 u116 116),(R Z6648 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z572 u28 28),Z4362,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1571,Z5232,Z1571,Z1571⟩,⟨(R u111 Z2428 111),Z6008,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3412,(R Z6980 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z758,Z4777,Z758,Z758⟩,⟨Z1756,(R Z5377 u90 90),Z1756,Z1756⟩,⟨Z2625,(R Z6228 u116 116),Z2625,Z2625⟩,⟨Z3645,(R Z7491 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R (R Z7650 u28 28) u116 116),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z4821,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z5397 u90 90),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2668,(R Z6308 u88 88),Z2668,Z2668⟩⟩,⟨⟨Z285,Z3875,Z285,Z285⟩,⟨Z1082,(R (R Z4937 u78 78) u90 90),Z1082,Z1082⟩,⟨(R Z2053 u36 36),Z5714,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2952 121),(R Z6502 u88 88),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z460,(R Z4239 u117 117),Z460,Z460⟩,⟨Z1377,(R Z5034 u78 78),Z1377,Z1377⟩,⟨Z2252,Z5844,Z2252,Z2252⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6731,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z593,Z4562,Z593,Z593⟩,⟨(R u96 Z1642 96),Z5302,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2454,Z6068,Z2454,Z2454⟩,⟨Z3470,Z7100,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R Z7753 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z894 84),Z4862,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1908,(R (R Z5413 u90 90) u117 117),Z1908,Z1908⟩,⟨(R u126 Z2818 126),(R Z6360 u88 88),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4007,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R Z4957 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),Z5760,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3018,(R Z6544 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z515,(R Z4290 u90 90),Z515,Z515⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5050 u78 78),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u100 Z2279 100),Z5867,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3318,(R Z6791 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z4666,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R u65 Z1700 65),(R (R Z5323 u90 90) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),Z6142,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3527,(R Z7161 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z952 84),Z4884,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1955,(R Z5499 u117 117),Z1955,Z1955⟩,⟨Z2860,(R Z6408 u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z339 7),(R Z4067 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z4976 u78 78),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2171,Z5786,Z2171,Z2171⟩,⟨(R u121 Z3056 121),Z6602,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z547,Z4327,Z547,Z547⟩,⟨(R Z1497 u94 94),(R (R Z5204 u90 90) u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u111 Z2323 111),Z5982,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3359,Z6893,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),(R Z4744 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1740 100),(R Z5364 u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6192 u88 88),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3609,(R Z7270 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3830,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1044,Z4902,Z1044,Z1044⟩,⟨(R u7 Z1987 7),Z5550,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z6452 u88 88),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4110 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u90 90),(R Z5016 u78 78),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u111 Z2221 111),Z5814,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6656 u104 104),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z577,Z4390,Z577,Z577⟩,⟨(R Z1578 u32 32),Z5268,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u111 Z2432 111),Z6016,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3422,(R (R Z6996 u28 28) u104 104),Z3422,Z3422⟩⟩,⟨⟨Z776,Z4783,Z776,Z776⟩,⟨Z1765,(R Z5381 u90 90),Z1765,Z1765⟩,⟨Z2634,Z6240,Z2634,Z2634⟩,⟨Z3661,(R Z7562 u116 116),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R (R Z7693 u28 28) u88 88),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z4849,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z5401 u90 90),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6322,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3883,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u30 Z1093 30),(R (R Z4943 u78 78) u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2083,Z5732,Z2083,Z2083⟩,⟨(R u121 Z2956 121),(R Z6512 u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z481,(R Z4254 u90 90),Z481,Z481⟩,⟨Z1385,(R (R Z5038 u78 78) u117 117),Z1385,Z1385⟩,⟨Z2261,Z5854,Z2261,Z2261⟩,⟨Z3259,Z6739,Z3259,Z3259⟩⟩,⟨⟨Z598,Z4594,Z598,Z598⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5306,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6084 u104 104),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3489,(R (R Z7118 u28 28) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u1 Z41 1)⟩,⟨(R u84 Z906 84),Z4866,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5417 u90 90),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2827,Z6374,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z327 71),Z4026,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),(R (R Z4962 u78 78) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z5772,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),(R Z6554 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z522,(R (R Z4297 u90 90) u117 117),Z522,Z522⟩,⟨(R u30 Z1449 30),(R Z5054 u78 78),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u100 Z2283 100),Z5872,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3322,(R (R Z6846 u28 28) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u30 Z655 30),Z4691,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1706,(R Z5329 u90 90),Z1706,Z1706⟩,⟨(R u121 Z2535 121),Z6154,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3547,(R Z7168 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3805,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z999 84),Z4888,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1960,(R Z5504 u117 117),Z1960,Z1960⟩,⟨(R Z2874 u117 117),Z6416,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4087 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5003 u78 78),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2183,(R Z5798 u117 117),Z2183,Z2183⟩,⟨(R u121 Z3060 121),Z6614,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z553,Z4339,Z553,Z553⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5213,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2346,(R Z5990 u28 28),Z2346,Z2346⟩,⟨Z3376,Z6897,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z739 71),(R Z4748 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,(R (R Z5369 u90 90) u117 117),Z1746,Z1746⟩,⟨(R Z2608 u116 116),Z6202,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3620,Z7303,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3837,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1051,(R Z4923 u78 78),Z1051,Z1051⟩,⟨(R u71 Z2016 71),Z5565,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2929 u88 88) u104 104) u116 116),Z6468,(R (R (R Z2929 u88 88) u104 104) u116 116),(R (R (R Z2929 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4117 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,(R Z5020 u78 78),Z1341,Z1341⟩,⟨(R u111 Z2228 111),Z5826,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u126 Z3197 126),Z6672,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z581,(R Z4407 u117 117),Z581,Z581⟩,⟨(R u96 Z1583 96),Z5276,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u111 Z2437 111),Z6030,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3430,Z7038,Z3430,Z3430⟩⟩,⟨⟨(R u96 Z790 96),(R Z4789 u90 90),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1790 u36 36),(R Z5385 u90 90),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2655,(R Z6256 u28 28),Z2655,Z2655⟩,⟨Z3671,(R Z7589 u28 28),Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38860 ok38860)
