import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s30542 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7822176175558769311768) (lf 90117) (lf 90117)) (node (lf 1026915284316102818) (lf 7896161325630509187124) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729259970569) (lf 7231817308207136849932) (lf 57729259970569) (lf 57729259970569)) (node (lf 129207851638955) (lf 8560199085085080240196) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695889) (lf 1026904285441196056) (lf 1695889) (lf 1695889)) (node (lf 90068884532266470469812234) (lf 981884780768084022) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 101553901350691461298454544) (lf 7969930269934786052116) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16577650871)) (node (node (lf 12282175635) (lf 8486322021404397453352) (lf 12282175635) (lf 12282175635)) (node (lf 797232803100295312) (lf 1026938369496318038) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106505241) (lf 8191291205416773091360) (lf 48934106505241) (lf 48934106505241)) (lf 3244331)) (node (node (lf 87971467575444) (lf 94564443029548) (lf 87971467575444) (lf 87971467575444)) (node (lf 34638576148511) (lf 6494001586253917896712) (lf 34638576148511) (lf 34638576148511)) (node (lf 6778806341) (lf 7969849217236121141290) (lf 6778806341) (lf 6778806341)) (lf 3457381))) (node (node (node (lf 1409392645) (lf 6862999526919656341528) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360931) (lf 8634058110177997701172) (lf 100617059360931) (lf 100617059360931)) (node (lf 128657491853515) (lf 8560036924712169029644) (lf 128657491853515) (lf 128657491853515)) (node (lf 1957999) (lf 8560289158177139441734) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 8412526031313100505116) (lf 9731940489) (lf 9731940489)) (node (lf 1053944579064422562) (lf 963872582355566650) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14698602707) (lf 8191210137324945391642) (lf 14698602707) (lf 14698602707)) (lf 3178761)) (node (node (lf 48929945329673) (lf 7896161319033439420456) (lf 48929945329673) (lf 48929945329673)) (node (lf 12550824099) (lf 126451354222688) (lf 12550824099) (lf 12550824099)) (node (lf 1558295504352788506) (lf 7305703376888051138596) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3350935)) (node (node (lf 12819095707) (lf 8634031084182186917932) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 8560081958509419560968) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616103) (lf 7969849220534656024624) (lf 61029942616103) (lf 61029942616103)) (lf 3391859))) (node (node (node (lf 10201727113) (lf 819738701508034584) (lf 10201727113) (lf 10201727113)) (node (lf 57727112241161) (lf 8043618185729653817398) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465227) (lf 7969903243938975268876) (lf 5436465227) (lf 5436465227)) (node (lf 1076488969238724782) (lf 8781695132953935151192) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12013707411) (lf 85769423945756) (lf 12013707411) (lf 12013707411)) (node (lf 95119165653132) (lf 125351037239368) (lf 95119165653132) (lf 95119165653132)) (node (lf 117112082825364) (lf 7453223284083444187168) (lf 117112082825364) (lf 117112082825364)) (lf 3326223)) (node (node (lf 1269787) (lf 1035920280117837864) (lf 1269787) (lf 1269787)) (node (lf 12819292339) (lf 5903624711100845686792) (lf 12819292339) (lf 12819292339)) (node (lf 6376087639) (lf 7010555472807673069606) (lf 6376087639) (lf 6376087639)) (lf 3244363)) (node (node (lf 88521290514576) (lf 8486529189186280128556) (lf 88521290514576) (lf 88521290514576)) (node (lf 125358554316997) (lf 7969885227341442498568) (lf 125358554316997) (lf 125358554316997)) (node (lf 131407143526599) (lf 8560262124484747264048) (lf 131407143526599) (lf 131407143526599)) (lf 756688302966505483))) (node (node (node (lf 112160656195725) (lf 8412670144302153367576) (lf 112160656195725) (lf 112160656195725)) (node (lf 128104447402121) (lf 918834385984782390) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040714443) (lf 7969714097152671875092) (lf 16040714443) (lf 16040714443)) (lf 2023603)) (node (node (lf 83418980732527781374738436) (lf 7822230227550390878248) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040468655) (lf 1053954470507790412) (lf 16040468655) (lf 16040468655)) (node (lf 14564384967) (lf 7674701306558673305632) (lf 14564384967) (lf 14564384967)) (lf 3522845)) (node (node (lf 981871590655615122) (lf 8633886968994110799916) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1414164371814629418) (lf 7231844327605877866504) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1585320401457250336) (lf 7969885243834116915238) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3277145)) (node (node (lf 8338730055520019054755) (lf 819754095744565300) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126458200178887) (lf 8560289124092278980616) (lf 126458200178887) (lf 126458200178887)) (node (lf 62129453998121) (lf 8781560010671462629438) (lf 62129453998121) (lf 62129453998121)) (lf 126450683084811)))) (node (node (node (node (lf 286731) (lf 8412471985918548705304) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 8486457135990288580660) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 7969687071156861091852) (lf 57730333745161) (lf 57730333745161)) (node (lf 129207784521898) (lf 8191327254005001420868) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 113261375897744) (lf 6715371533333206204444) (lf 113261375897744) (lf 113261375897744)) (node (lf 129204361732267) (lf 1026920777310273590) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912791199888) (lf 7305631313796454940698) (lf 114912791199888) (lf 114912791199888)) (lf 1908953)) (node (node (lf 14429905049) (lf 837761897184313384) (lf 14429905049) (lf 14429905049)) (node (lf 97318457376912) (lf 8634103164865969160278) (lf 97318457376912) (lf 97318457376912)) (node (lf 53332287234073) (lf 8781695102167609573408) (lf 53332287234073) (lf 53332287234073)) (lf 3211569)) (node (node (lf 1302559) (lf 94565516771372) (lf 1302559) (lf 1302559)) (node (lf 860289795624386718) (lf 7453232278088559411208) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13134550210374361710628) (lf 7969885246033140170794) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3178857))) (node (node (node (lf 319495) (lf 7896017195049270280216) (lf 319495) (lf 319495)) (node (lf 1035927981128999074) (lf 1053941275965521972) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5436448843) (lf 7969759128750899150860) (lf 5436448843) (lf 5436448843)) (node (lf 62129856897103) (lf 8560226109981379395658) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10805715081) (lf 819740901605031964) (lf 10805715081) (lf 10805715081)) (node (lf 3288703019) (lf 1026932871938015304) (lf 3288703019) (lf 3288703019)) (node (lf 1744981) (lf 8560172040397571784730) (lf 1744981) (lf 1744981)) (lf 3293449)) (node (node (lf 5972959257) (lf 8634031081983163662376) (lf 5972959257) (lf 5972959257)) (node (lf 3557187621) (lf 1053967664647323748) (lf 3557187621) (lf 3557187621)) (node (lf 122060489244874) (lf 7453340379872779288612) (lf 122060489244874) (lf 122060489244874)) (lf 3457347)) (node (node (lf 14966841503) (lf 8412679162496524402732) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 7674701293364533772296) (lf 1613893) (lf 1613893)) (node (lf 65427854647335) (lf 7453367408067613327408) (lf 65427854647335) (lf 65427854647335)) (lf 3252619))) (node (node (node (lf 221195) (lf 819738702581776408) (lf 221195) (lf 221195)) (node (lf 2751766537) (lf 8633913996089433210934) (lf 2751766537) (lf 2751766537)) (node (lf 5302214727) (lf 8191327223218675843084) (lf 5302214727) (lf 5302214727)) (lf 62129856716849)) (node (node (lf 1728659) (lf 774711499716657192) (lf 1728659) (lf 1728659)) (node (lf 3288719399) (lf 1053967664244621384) (lf 3288719399) (lf 3288719399)) (node (lf 52232641470535) (lf 7969741125347505913888) (lf 52232641470535) (lf 52232641470535)) (lf 3227925)) (node (node (lf 50031738740763) (lf 1026913081534218280) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989974220161190) (lf 7453151213295266594824) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610177982670) (lf 8560081975002093977638) (lf 122610177982670) (lf 122610177982670)) (lf 3293521)) (node (node (lf 2617548835) (lf 1035922479812231212) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 7674755336560062316552) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805726941351) (lf 7674728344649111994430) (lf 135805726941351) (lf 135805726941351)) (lf 1035922479140667403))) (node (node (node (lf 253969) (lf 8412679151501408124952) (lf 253969) (lf 253969)) (node (lf 128104984289417) (lf 8043735279319965663286) (lf 128104984289417) (lf 128104984289417)) (node (lf 8781650092566125297862) (lf 6494001592850987663380) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 135255098540210)) (node (node (lf 99516339626131) (lf 8412526037910170271784) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 963886876006727764) (lf 12819226791) (lf 12819226791)) (node (lf 14430134471) (lf 7453367399271520305184) (lf 14430134471) (lf 14430134471)) (lf 3277089)) (node (node (lf 18143888236565) (lf 7527091331768779194412) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276699) (lf 7969714090555602108424) (lf 105015911276699) (lf 105015911276699)) (node (lf 6913040483) (lf 8560199068592405823526) (lf 6913040483) (lf 6913040483)) (lf 3490139)) (node (node (lf 88253503491431971867082756) (lf 918833285130944564) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 40136939708425) (lf 6124985642184786214924) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257893) (lf 8191327250706466537534) (lf 15638257893) (lf 15638257893)) (lf 6198808653873847435288)))) (node (node (node (node (lf 548899) (lf 6641602569237720039448) (lf 548899) (lf 548899)) (node (lf 88859811120685952419553286) (lf 963869282746941492) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291233317385855918090) (lf 7674566187574735667212) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 876621) (lf 7969903275824812474438) (lf 876621) (lf 876621))) (node (node (lf 3288473613) (lf 756690505747988508) (lf 3288473613) (lf 3288473613)) (node (lf 102816082649251) (lf 8634103147273783115830) (lf 102816082649251) (lf 102816082649251)) (node (lf 5839167571) (lf 7453223280784909303834) (lf 5839167571) (lf 5839167571)) (lf 210014640652350)) (node (node (lf 117658348617874) (lf 1026913080728682536) (lf 117658348617874) (lf 117658348617874)) (node (lf 3959873587) (lf 1026940568519573594) (lf 3959873587) (lf 3959873587)) (node (lf 14564384921) (lf 7969741127546529169444) (lf 14564384921) (lf 14564384921)) (lf 3391797)) (node (node (lf 4228112411) (lf 8412634126500250615852) (lf 4228112411) (lf 4228112411)) (node (lf 105015575691422) (lf 6494019600652427411464) (lf 105015575691422) (lf 105015575691422)) (node (lf 128108474179749) (lf 8560199070791429079082) (lf 128108474179749) (lf 128108474179749)) (lf 3162479))) (node (node (node (lf 40133852274697) (lf 8486313005409049673752) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786663461) (lf 1026919678603984948) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082829) (lf 7969786150348663422988) (lf 114912724082829) (lf 114912724082829)) (node (lf 110620845065368920025317422) (lf 8191327260602071187536) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14027071633) (lf 918820093407363100) (lf 14027071633) (lf 14027071633)) (node (lf 26941055082509) (lf 1026937269984591944) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522515988) (lf 7969903251635556663322) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3244301)) (node (node (lf 14563877013) (lf 8486466136592473571368) (lf 14563877013) (lf 14563877013)) (node (lf 99517816152213) (lf 5903588682303826657288) (lf 99517816152213) (lf 99517816152213)) (node (lf 999919527894007962) (lf 7969885242734605287460) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227975)) (node (node (lf 53328528777241) (lf 8412697176895033917484) (lf 53328528777241) (lf 53328528777241)) (node (lf 55530505183301) (lf 7305793433487435923464) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608643271) (lf 7969885249331675054128) (lf 128108608643271) (lf 128108608643271)) (lf 3416479))) (node (node (node (lf 80999653353768227677749252) (lf 83569326751768) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7046832169) (lf 963870381587365942) (lf 7046832169) (lf 7046832169)) (node (lf 7449731143) (lf 7674539170375017906196) (lf 7449731143) (lf 7449731143)) (lf 62129454063665)) (node (node (lf 15944596496403) (lf 774711501327269928) (lf 15944596496403) (lf 15944596496403)) (node (lf 4228243499) (lf 954875278705459276) (lf 4228243499) (lf 4228243499)) (node (lf 12618104419557713788998) (lf 7305703374689027883040) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3195163)) (node (node (lf 85232590957989897410068490) (lf 6715425585324827770924) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 434217) (lf 7231817306008113594376) (lf 434217) (lf 434217)) (node (lf 122609909481630) (lf 8191210143922015158310) (lf 122609909481630) (lf 122609909481630)) (lf 3424597)) (node (node (lf 11476967587) (lf 7527091336166825705524) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 8781559980984648679432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 7969885257028256448574) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 125351037042699))) (node (node (node (lf 385035) (lf 8486484142194890063896) (lf 385035) (lf 385035)) (node (lf 1044928033423917192) (lf 8634031089679745056822) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750412361) (lf 7453277320681902964756) (lf 53331750412361) (lf 53331750412361)) (lf 974903)) (node (node (lf 117108525703317) (lf 6863008542915004121128) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288703017) (lf 116555749523540) (lf 3288703017) (lf 3288703017)) (node (lf 16577650887) (lf 7969885240535582031904) (lf 16577650887) (lf 16577650887)) (lf 3162407)) (node (node (lf 1279039888305635348) (lf 819749696624312364) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 104466155389082) (lf 6272631650169745866760) (lf 104466155389082) (lf 104466155389082)) (node (lf 15504023779) (lf 8781587019075087368230) (lf 15504023779) (lf 15504023779)) (lf 3342687)) (node (node (lf 99517145063587) (lf 98962489540660) (lf 99517145063587) (lf 99517145063587)) (node (lf 57730333745223) (lf 7231790286609372577804) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108541542568) (lf 8781695118660283990078) (lf 128108541542568) (lf 128108541542568)) (lf 8412417942723020161048)))) (node (node (node (node (lf 872488965) (lf 8412490000317058220056) (lf 872488965) (lf 872488965)) (node (lf 127004935774371) (lf 963869283820683316) (lf 127004935774371) (lf 127004935774371)) (node (lf 129207314784459) (lf 7453223273088327909388) (lf 129207314784459) (lf 129207314784459)) (node (lf 925741) (lf 8781587036667273412678) (lf 925741) (lf 925741))) (node (node (lf 5435957257) (lf 7822194192156302082076) (lf 5435957257) (lf 5435957257)) (node (lf 837765199746654370) (lf 1053942375879884854) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6107586627) (lf 7674611231267590848538) (lf 6107586627) (lf 6107586627)) (lf 3195139)) (node (node (lf 1253401) (lf 918826689403387944) (lf 1253401) (lf 1253401)) (node (lf 12148170899) (lf 1035953265466703968) (lf 12148170899) (lf 12148170899)) (node (lf 52232909840411) (lf 7453250307880231714852) (lf 52232909840411) (lf 52232909840411)) (lf 3391803)) (node (node (lf 1319071) (lf 7896161321232462676012) (lf 1319071) (lf 1319071)) (node (lf 4228259873) (lf 7305703361494888349704) (lf 4228259873) (lf 4228259873)) (node (lf 125909249589412) (lf 8191327239711350259754) (lf 125909249589412) (lf 125909249589412)) (lf 3342703))) (node (node (node (lf 79791760605869319544422404) (lf 819738699897421848) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26940786663433) (lf 837769591081353270) (lf 26940786663433) (lf 26940786663433)) (node (lf 114362968260748) (lf 7453367388276404027404) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407344877742) (lf 8781650092559614853200) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1812111379) (lf 8412679153700431380508) (lf 1812111379) (lf 1812111379)) (node (lf 97318390243469) (lf 1026938369496236104) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 7969930273233320935450) (lf 117112149942421) (lf 117112149942421)) (lf 3211535)) (node (node (lf 88520954912905) (lf 8486484150990983086120) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148048020) (lf 6493884492663606050824) (lf 12148048020) (lf 12148048020)) (node (lf 6510338139) (lf 8191291207615796346916) (lf 6510338139) (lf 6510338139)) (lf 3375433)) (node (node (lf 88521357631641) (lf 1026915279752134700) (lf 88521357631641) (lf 88521357631641)) (node (lf 125908377247941) (lf 8191237149027105013768) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777063) (lf 8560199074089963962416) (lf 131407277777063) (lf 131407277777063)) (lf 3441023))) (node (node (node (lf 112710479126669) (lf 8412634115505134338072) (lf 112710479126669) (lf 112710479126669)) (node (lf 92919941079177) (lf 100063074910262) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966989007) (lf 7231844334202947633172) (lf 14966989007) (lf 14966989007)) (lf 679987)) (node (node (lf 46732801155093) (lf 774711502401011752) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 112157703012428) (lf 7449600047) (lf 7449600047)) (node (lf 122610110881991) (lf 8560081971703559094304) (lf 122610110881991) (lf 122610110881991)) (lf 3326235)) (node (node (lf 120407060603027) (lf 8043591158634331406380) (lf 120407060603027) (lf 120407060603027)) (node (lf 1531963) (lf 8559982879317617229832) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 7674728331454972461094) (lf 53332689952801) (lf 53332689952801)) (lf 3359063)) (node (node (lf 12013854883) (lf 819754094670823476) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 8781587002582412951560) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870067985174806694) (lf 7674755366246876266558) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1035940071326973963))) (node (node (node (lf 647215) (lf 1035911484024815640) (lf 647215) (lf 647215)) (node (lf 32438747504683) (lf 8412679167994082541622) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192777) (lf 7453376399873705295892) (lf 62128917192777) (lf 62128917192777)) (lf 2023639)) (node (node (lf 954848893111279762) (lf 7896026211044618059816) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7583703081) (lf 1035944470044786772) (lf 7583703081) (lf 7583703081)) (node (lf 48934106603593) (lf 8191264183819008819232) (lf 48934106603593) (lf 48934106603593)) (lf 3309863)) (node (node (lf 88521223397517) (lf 8412553061706957799468) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228341815) (lf 7453223270889304653832) (lf 4228341815) (lf 4228341815)) (node (lf 15504007331) (lf 7453277332776530870314) (lf 15504007331) (lf 15504007331)) (lf 3490145)) (node (node (lf 125906229436579) (lf 7896125296833490157620) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874309) (lf 7969660049559096819724) (lf 57729796874309) (lf 57729796874309)) (node (lf 58830516477995) (lf 8560181070686570725444) (lf 58830516477995) (lf 58830516477995)) (lf 6715371531134182948888))))) (node (node (node (node (node (lf 155653) (lf 7895963151853741735960) (lf 155653) (lf 155653)) (node (lf 1026919682362613922) (lf 8043735278220454035508) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 57730333810761) (lf 7305604284502109274124) (lf 57730333810761) (lf 57730333810761)) (node (lf 130857656139978) (lf 7969930296323065118788) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1433759) (lf 1035911484695953432) (lf 1433759) (lf 1433759)) (node (lf 90068884532267569981440010) (lf 8412697182392592056374) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027440332) (lf 8191291198819703324692) (lf 14027440332) (lf 14027440332)) (lf 2023657)) (node (node (lf 14429659283) (lf 8633895973994342301736) (lf 14429659283) (lf 14429659283)) (node (lf 97318457409704) (lf 1053959967663194198) (lf 97318457409704) (lf 97318457409704)) (node (lf 53332287332425) (lf 8560226086891635212320) (lf 53332287332425) (lf 53332287332425)) (lf 3260715)) (node (node (lf 87971467575436) (lf 1026915279751938092) (lf 87971467575436) (lf 87971467575436)) (node (lf 4228341815) (lf 7010510420318724866056) (lf 4228341815) (lf 4228341815)) (node (lf 7047258181) (lf 8560145027595900534826) (lf 7047258181) (lf 7047258181)) (lf 3506533))) (node (node (node (lf 2483134469) (lf 810731500642664472) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 981883682330198068) (lf 127005875298467) (lf 127005875298467)) (node (lf 128657491869899) (lf 7010528436916257636364) (lf 128657491869899) (lf 128657491869899)) (node (lf 62129856929895) (lf 8781695123058330501190) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715085) (lf 810733702350274588) (lf 10805715085) (lf 10805715085)) (node (lf 1417261) (lf 1026922976333529146) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 7453367395972985421850) (lf 14430134419) (lf 14430134419)) (lf 3211529)) (node (node (lf 5972893717) (lf 954855486422417448) (lf 5972893717) (lf 5972893717)) (node (lf 12550824083) (lf 128650377511008) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066955) (lf 7453277329477995986980) (lf 122610245066955) (lf 122610245066955)) (lf 3408193)) (node (node (lf 14966579355) (lf 954857686519414828) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 7231979435594699227144) (lf 5033746499) (lf 5033746499)) (node (lf 57731273252903) (lf 8191210149419573297200) (lf 57731273252903) (lf 57731273252903)) (lf 3473779))) (node (node (node (lf 11275468937) (lf 8412535036313332006936) (lf 11275468937) (lf 11275468937)) (node (lf 3288670245) (lf 837769592691966006) (lf 3288670245) (lf 3288670245)) (node (lf 5436465223) (lf 8191264172823892541452) (lf 5436465223) (lf 5436465223)) (node (lf 7584210993) (lf 8781695136252470034526) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161191059) (lf 8486529180390187106332) (lf 14161191059) (lf 14161191059)) (node (lf 96768634421388) (lf 128649974775880) (lf 96768634421388) (lf 96768634421388)) (node (lf 118761551593620) (lf 6494001599448057430048) (lf 118761551593620) (lf 118761551593620)) (lf 3522835)) (node (node (lf 32437673631771) (lf 1053934678895755304) (lf 32437673631771) (lf 32437673631771)) (node (lf 12282388647) (lf 6124985639985762959368) (lf 12282388647) (lf 12282388647)) (node (lf 105784551419033653416149022) (lf 7305703377987562766374) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3342667)) (node (node (lf 88521290481808) (lf 8634103141776224976940) (lf 88521290481808) (lf 88521290481808)) (node (lf 125358554316997) (lf 8191246156226359771144) (lf 125358554316997) (lf 125358554316997)) (node (lf 131407143526567) (lf 8781623053369664536624) (lf 131407143526567) (lf 131407143526567)) (lf 1035911484024225803))) (node (node (node (lf 112161729937549) (lf 954846691403137048) (lf 112161729937549) (lf 112161729937549)) (node (lf 97318121808009) (lf 8412634131997808754742) (lf 97318121808009) (lf 97318121808009)) (node (lf 14966972615) (lf 8560009907512451268628) (lf 14966972615) (lf 14966972615)) (lf 1859795)) (node (node (lf 86321931657363) (lf 7896017203845363302440) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452199) (lf 963886874932985940) (lf 11745452199) (lf 11745452199)) (node (lf 16577667287) (lf 7969849211738563002400) (lf 16577667287) (lf 16577667287)) (lf 3178785)) (node (node (lf 981886983952629915) (lf 810742498443296812) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1414164371814629402) (lf 7305631303900850290696) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12986944728738332016672) (lf 7674755353052736733222) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3359067)) (node (node (lf 1351717) (lf 8043618184630142189620) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 5682263784414951669772) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807456308923179341512744) (lf 7969930293024530235454) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 1035953265466703883)))) (node (node (node (node (lf 548875) (lf 8486258962213521129496) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 8634031088580233429044) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99135754527527676485877828) (lf 7231844329804901122060) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1071985919098699946) (lf 8560262135479863541828) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187857) (lf 756690504137375772) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 1035927976699232310) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027440272) (lf 7453205266386399789082) (lf 14027440272) (lf 14027440272)) (lf 16510681304)) (node (node (lf 14429905043) (lf 918826688061177896) (lf 14429905043) (lf 14429905043)) (node (lf 97318323159184) (lf 1026938370301657174) (lf 97318323159184) (lf 97318323159184)) (node (lf 103971162662587912732344344) (lf 6494001601647080685604) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3244337)) (node (node (lf 2214846491) (lf 7822338316140471222316) (lf 2214846491) (lf 2214846491)) (node (lf 105015844192430) (lf 7674593206973476683784) (lf 105015844192430) (lf 105015844192430)) (node (lf 128108474425541) (lf 7674755355251759988778) (lf 128108474425541) (lf 128108474425541)) (lf 3228009))) (node (node (node (lf 581639) (lf 8043591147639215128600) (lf 581639) (lf 581639)) (node (lf 1035927981531660455) (lf 98963563479092) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 42336231399437) (lf 7010555458514021908492) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960551) (lf 8781587038866296668234) (lf 7449960551) (lf 7449960551))) (node (node (lf 11879456905) (lf 85768350007324) (lf 11879456905) (lf 11879456905)) (node (lf 24741897609229) (lf 112157702848584) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 7453376403172240179226) (lf 46734814781461) (lf 46734814781461)) (lf 3326217)) (node (node (lf 5972893705) (lf 954855487496159272) (lf 5972893705) (lf 5972893705)) (node (lf 3557187605) (lf 1053968764158951526) (lf 3557187605) (lf 3557187605)) (node (lf 122060489244826) (lf 7969849213937586257956) (lf 122060489244826) (lf 122060489244826)) (lf 3178821)) (node (node (lf 1318945) (lf 8634040091381441675308) (lf 1318945) (lf 1318945)) (node (lf 55530236715075) (lf 7969849198544423469064) (lf 55530236715075) (lf 55530236715075)) (node (lf 108203214782563847118798918) (lf 7674728336952530599984) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3449251))) (node (node (node (lf 352267) (lf 837753101091291160) (lf 352267) (lf 352267)) (node (lf 7046766629) (lf 837769593765707830) (lf 7046766629) (lf 7046766629)) (node (lf 6375989323) (lf 7231817312605183361044) (lf 6375989323) (lf 6375989323)) (lf 7584161873)) (node (node (lf 12013756563) (lf 7822194198753371848744) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 125351842578504) (lf 4228259887) (lf 4228259887)) (node (lf 65427317907527) (lf 8560036935707285307424) (lf 65427317907527) (lf 65427317907527)) (lf 3277077)) (node (node (lf 85231410240267290920763402) (lf 8634112146776456478760) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 450613) (lf 8559955857719852957704) (lf 450613) (lf 450613)) (node (lf 1004422578034032798) (lf 7305766428382346068006) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3342673)) (node (node (lf 2885984291) (lf 1053936878321745964) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 7969903241739952013320) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 7969876249829001691198) (lf 131407143297191) (lf 131407143297191)) (lf 1035926877187244043))) (node (node (node (lf 385041) (lf 963853890657894424) (lf 385041) (lf 385041)) (node (lf 792726454291169416) (lf 954863183003811894) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1712209) (lf 7453232284685629177876) (lf 1712209) (lf 1712209)) (lf 2023543)) (node (node (lf 117108525670547) (lf 8486313014205142695976) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 981901274516242516) (lf 16040452263) (lf 16040452263)) (node (lf 135804653068487) (lf 7969876233336327274528) (lf 135804653068487) (lf 135804653068487)) (lf 3195173)) (node (node (lf 18143888236557) (lf 7822239236948668891180) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 8191075019440519381000) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181492323) (lf 8781559997477323096102) (lf 7181492323) (lf 7181492323)) (lf 3244383)) (node (node (lf 88255274378863047984037892) (lf 954862082686779444) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852103) (lf 6272559594774731063308) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608659625) (lf 8560262132181328658494) (lf 128108608659625) (lf 128108608659625)) (lf 6346382606463792283672)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6715389545532692463640) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 8412679166894570913844) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 7969714092754625363980) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 876589) (lf 7969930297422576746566) (lf 876589) (lf 876589))) (node (node (lf 5435957261) (lf 8633832917002489233436) (lf 5435957261) (lf 5435957261)) (node (lf 129204361715875) (lf 1026920778115612726) (lf 129204361715875) (lf 129204361715875)) (node (lf 6107603027) (lf 7453232287984164061210) (lf 6107603027) (lf 6107603027)) (lf 210014640521278)) (node (node (lf 117659959230610) (lf 1035920280117641256) (lf 117659959230610) (lf 117659959230610)) (node (lf 12282405043) (lf 119854284406874) (lf 12282405043) (lf 12282405043)) (node (lf 14564368537) (lf 8560036937906308562980) (lf 14564368537) (lf 14564368537)) (lf 3522869)) (node (node (lf 6375596059) (lf 8486421102795223040044) (lf 6375596059) (lf 6375596059)) (node (lf 860289795624386718) (lf 7453250292487068925960) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 127558718603460) (lf 8781559999676346351658) (lf 127558718603460) (lf 127558718603460)) (lf 3244399))) (node (node (node (lf 79790579942186610048679940) (lf 8633886957998994522136) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2751782949) (lf 8634112153373526245428) (lf 2751782949) (lf 2751782949)) (node (lf 112713566560397) (lf 8560081960708442816524) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411994831) (lf 8560262142076933308496) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14027202705) (lf 8412670146501176623132) (lf 14027202705) (lf 14027202705)) (node (lf 97318390292645) (lf 1053958868151468104) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531270608053633044) (lf 8191264180520473935898) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260685)) (node (node (lf 10805780617) (lf 8634040089182418419752) (lf 10805780617) (lf 10805780617)) (node (lf 12148162724) (lf 6051162634893771505672) (lf 12148162724) (lf 12148162724)) (node (lf 1826911) (lf 8191246171619522560036) (lf 1826911) (lf 1826911)) (lf 3260743)) (node (node (lf 6509830173) (lf 8486484153190006341676) (lf 6509830173) (lf 6509830173)) (node (lf 55531042054213) (lf 7453367386077380771848) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643239) (lf 7674755358550294872112) (lf 128108608643239) (lf 128108608643239)) (lf 3359103))) (node (node (node (lf 81000833945388945089052676) (lf 1026904284635660312) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57727649128457) (lf 100062001168438) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449862223) (lf 7969687075554907602964) (lf 7449862223) (lf 7449862223)) (lf 13577312605488242360368)) (node (node (lf 46732801122323) (lf 8412490009113151242280) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 8412679180088710447180) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422856315822150) (lf 7453277327278972731424) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 3244315)) (node (node (lf 102815008792731) (lf 810742495758942252) (lf 102815008792731) (lf 102815008792731)) (node (lf 434201) (lf 7453178234893030866952) (lf 434201) (lf 434201)) (node (lf 1004422578034032798) (lf 8560145025396877279270) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3473749)) (node (node (lf 12013838499) (lf 7822239241346715402292) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 7969930263337716285448) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8781695141208057757862) (lf 8191246185913173721150) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 126450682888203))) (node (node (node (lf 385031) (lf 8634058094784834912280) (lf 385031) (lf 385031)) (node (lf 1044931881915957384) (lf 954863184077553718) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 53331750395977) (lf 8560081965106489327636) (lf 53331750395977) (lf 53331750395977)) (lf 7986798679)) (node (node (lf 117110136316053) (lf 819747495990444072) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288702993) (lf 8486529211176512684116) (lf 3288702993) (lf 3288702993)) (node (lf 9076798002144061571270) (lf 8560181050895361425440) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211559)) (node (node (lf 1279039888305635340) (lf 8486322023603420708908) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 102816283967642) (lf 6493992579054663139336) (lf 102816283967642) (lf 102816283967642)) (node (lf 15772459235) (lf 8191327237512327004198) (lf 15772459235) (lf 15772459235)) (lf 3375457)) (node (node (lf 125905424130211) (lf 1026919677798449204) (lf 125905424130211) (lf 125905424130211)) (node (lf 48933166964745) (lf 7305577262904345001996) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 7674737355146901635140) (lf 1925227) (lf 1925227)) (lf 702645112269930520)))) (node (node (node (node (lf 1409359877) (lf 8633850929201975492632) (lf 1409359877) (lf 1409359877)) (node (lf 100617059377319) (lf 981883681256456244) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314800843) (lf 7969732107153134878732) (lf 129207314800843) (lf 129207314800843)) (node (lf 827469) (lf 8191327255104513048646) (lf 827469) (lf 827469))) (node (node (lf 3288604689) (lf 6715425576528734748700) (lf 3288604689) (lf 3288604689)) (node (lf 1053937981860438178) (lf 102262098165818) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14430150867) (lf 7453277323980437848090) (lf 14430150867) (lf 14430150867)) (lf 3227907)) (node (node (lf 18143619751945) (lf 8412634124301227360296) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550856883) (lf 1053967664244621408) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224275530) (lf 7674611236765148987428) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3440955)) (node (node (lf 12819112095) (lf 954857685445673004) (lf 12819112095) (lf 12819112095)) (node (lf 401441) (lf 7453277314084833198088) (lf 401441) (lf 401441)) (node (lf 127558718357668) (lf 7231979457584931782704) (lf 127558718357668) (lf 127558718357668)) (lf 3375473))) (node (node (node (lf 79791760605869320014209030) (lf 7822239225953552613400) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128487) (lf 7527109351664846848054) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713499443340) (lf 7969876222341210996748) (lf 112713499443340) (lf 112713499443340)) (node (lf 1076488969238724782) (lf 8781695128555888640080) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10109185075051814354963) (lf 963856089681149980) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 792728653582860428) (lf 1053959967663112264) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307415701) (lf 8560226083593100328986) (lf 119311307415701) (lf 119311307415701)) (lf 3244303)) (node (node (lf 119307817394325) (lf 8634058103580927934504) (lf 119307817394325) (lf 119307817394325)) (node (lf 1499191) (lf 7453115184498247565320) (lf 1499191) (lf 1499191)) (node (lf 6510338135) (lf 8560262117887677497380) (lf 6510338135) (lf 6510338135)) (lf 3408201)) (node (node (lf 88521223381137) (lf 1035922479141093420) (lf 88521223381137) (lf 88521223381137)) (node (lf 14228750533) (lf 8560172030501967134728) (lf 14228750533) (lf 14228750533)) (node (lf 135805324288199) (lf 8781560002974881234992) (lf 135805324288199) (lf 135805324288199)) (lf 3473791))) (node (node (node (lf 112711552868493) (lf 918817894384107544) (lf 112711552868493) (lf 112711552868493)) (node (lf 128104447402149) (lf 7822338321638029361206) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040730831) (lf 7305631310497920057364) (lf 16040730831) (lf 16040730831)) (lf 1666396739890462770)) (node (node (lf 46732801187861) (lf 6715425583125804515368) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 8634103159368411021388) (lf 11879702699) (lf 11879702699)) (node (lf 135804653084887) (lf 7231979448788838760480) (lf 135804653084887) (lf 135804653084887)) (lf 3391773)) (node (node (lf 120409073885339) (lf 810742497369554988) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576115755) (lf 6125039683181291503624) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332287299617) (lf 7969876236634862157862) (lf 53332287299617) (lf 53332287299617)) (lf 3408215)) (node (node (lf 15235080355) (lf 8412535051706494795828) (lf 15235080355) (lf 15235080355)) (node (lf 14362984647) (lf 8191327221019652587528) (lf 14362984647) (lf 14362984647)) (node (lf 1908841) (lf 7969903271426765963326) (lf 1908841) (lf 1908841)) (lf 1035944469373550603))) (node (node (node (lf 81605370723245044590002182) (lf 83570400690200) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90067113590792198824411146) (lf 8486466144289054965814) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553310987325458780586000) (lf 7674755343157132083220) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2023607)) (node (node (lf 954862087250813074) (lf 8043600163634562908200) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 91882494582086001678942224) (lf 1053958868554301524) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106603545) (lf 8560199065293870940192) (lf 48934106603545) (lf 48934106603545)) (lf 3326247)) (node (node (lf 86322065875085) (lf 837764096207568940) (lf 86322065875085) (lf 86322065875085)) (node (lf 516155) (lf 7674584199774221926408) (lf 516155) (lf 516155)) (node (lf 15772442787) (lf 7969786166841337839658) (lf 15772442787) (lf 15772442787)) (lf 3514795)) (node (node (lf 125905692598437) (lf 8412634130898297126964) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120437257) (lf 8191020978444014092300) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962059) (lf 8781541999571487998020) (lf 131407411962059) (lf 131407411962059)) (lf 6862945483724127797272))))) (node (node (node (node (node (lf 286725) (lf 8043537104443686584344) (lf 286725) (lf 286725)) (node (lf 1026919682631049378) (lf 954862083492184116) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933703852041) (lf 7453178237092054122508) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857656139946) (lf 8191291225207982391364) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695903) (lf 1053925883205468184) (lf 1695903) (lf 1695903)) (node (lf 96218878664867) (lf 8634058111277509328950) (lf 96218878664867) (lf 96218878664867)) (node (lf 114912791199888) (lf 8781695095570539806740) (lf 114912791199888) (lf 114912791199888)) (lf 2023641)) (node (node (lf 12282224793) (lf 819747498674798632) (lf 12282224793) (lf 12282224793)) (node (lf 797232803100295312) (lf 117655261151318) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332287332377) (lf 8191327234213792120864) (lf 53332287332377) (lf 53332287332377)) (lf 3309867)) (node (node (lf 86321998758028) (lf 1035922479140896812) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015911309487) (lf 7231871349203642138632) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731139018789) (lf 7453367404769078444074) (lf 57731139018789) (lf 57731139018789)) (lf 3359079))) (node (node (node (lf 2483200005) (lf 7527082313574408159256) (lf 2483200005) (lf 2483200005)) (node (lf 819750800968704162) (lf 1026919677798645812) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1679437) (lf 7305676342096147333132) (lf 1679437) (lf 1679437)) (node (lf 7584211051) (lf 7969930299621600002122) (lf 7584211051) (lf 7584211051))) (node (node (lf 11879456909) (lf 6863008536317934354460) (lf 11879456909) (lf 11879456909)) (node (lf 26941055131685) (lf 8486529196882861523002) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 7674728324857902694426) (lf 14698569875) (lf 14698569875)) (lf 3227913)) (node (node (lf 2214797321) (lf 8412670153098246389800) (lf 2214797321) (lf 2214797321)) (node (lf 6863008549520194945170) (lf 8634112179761805312100) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610245001371) (lf 7969786163542802956324) (lf 122610245001371) (lf 122610245001371)) (lf 3522881)) (node (node (lf 1564831) (lf 8043744281021662281772) (lf 1564831) (lf 1564831)) (node (lf 5570617411) (lf 7305766411889671651336) (lf 5570617411) (lf 5570617411)) (node (lf 56631493189671) (lf 8560145030894435418160) (lf 56631493189671) (lf 56631493189671)) (lf 3506547))) (node (node (node (lf 11275534473) (lf 8486322012608304431128) (lf 11275534473) (lf 11275534473)) (node (lf 26940786647049) (lf 8412553067204515938358) (lf 26940786647049) (lf 26940786647049)) (node (lf 6376005711) (lf 8560199054298754662412) (lf 6376005711) (lf 6376005711)) (lf 62129856913489)) (node (node (lf 1269907) (lf 6641602578033813061672) (lf 1269907) (lf 1269907)) (node (lf 1433647) (lf 7516979272) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 7453232291282698944544) (lf 1761367) (lf 1761367)) (lf 3178773)) (node (node (lf 50031738724379) (lf 92366493712424) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292327) (lf 6493920521460625080328) (lf 12819292327) (lf 12819292327)) (node (lf 122610245099727) (lf 7453277330577507614758) (lf 122610245099727) (lf 122610245099727)) (lf 3178833)) (node (node (lf 88521156264080) (lf 1026915280557473836) (lf 88521156264080) (lf 88521156264080)) (node (lf 1630279) (lf 8560181037701221892104) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 7305793463174249873470) (lf 127008828350631) (lf 127008828350631)) (lf 1035913683047514123))) (node (node (node (lf 112161730035853) (lf 8043744270026546003992) (lf 112161730035853) (lf 112161730035853)) (node (lf 128104984289445) (lf 918834387058524214) (lf 128104984289445) (lf 128104984289445)) (node (lf 16040714439) (lf 8781370836397368541204) (lf 16040714439) (lf 16040714439)) (lf 1859763)) (node (node (lf 99516071190675) (lf 8043591156435308150824) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 8412679184486756958292) (lf 12819226795) (lf 12819226795)) (node (lf 122609976631495) (lf 8191210140623480274976) (lf 122609976631495) (lf 122609976631495)) (lf 3211553)) (node (node (lf 981886983952621714) (lf 6863008545114027376684) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1414164371814563866) (lf 7453205256490795139080) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1585320401054597152) (lf 7969903258232626429990) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391835)) (node (node (lf 55528357437477) (lf 8633913994989921583156) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964805) (lf 5903624713299868942348) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282128667113555558440) (lf 8191291221909447508030) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 1053968763756265483)))) (node (node (node (node (lf 286739) (lf 8633832914803465977880) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 954862084565925940) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 7305631306099873546252) (lf 1663051) (lf 1663051)) (node (lf 925803) (lf 8781623064364780814404) (lf 925803) (lf 925803))) (node (node (lf 1140957193) (lf 7822176177757792567324) (lf 1140957193) (lf 1140957193)) (node (lf 129204227498147) (lf 100063075106870) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027423888) (lf 7674566195271317061658) (lf 14027423888) (lf 14027423888)) (lf 7449862207)) (node (node (lf 14429905055) (lf 954855485617012776) (lf 14429905055) (lf 14429905055)) (node (lf 1466419) (lf 1035945569556414550) (lf 1466419) (lf 1466419)) (node (lf 14564384981) (lf 7305658340891777351716) (lf 14564384981) (lf 14564384981)) (lf 3309873)) (node (node (lf 4228128799) (lf 7896125292435443646508) (lf 4228128799) (lf 4228128799)) (node (lf 105015844192414) (lf 7969741112153366380552) (lf 105015844192414) (lf 105015844192414)) (node (lf 128108474425509) (lf 7969903260431649685546) (lf 128108474425509) (lf 128108474425509)) (lf 3309929))) (node (node (node (lf 1122313) (lf 810731502253277208) (lf 1122313) (lf 1122313)) (node (lf 1035927981531652258) (lf 8486529193584326639668) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388872717) (lf 7305703363693911605260) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960527) (lf 8191327257303536304202) (lf 7449960527) (lf 7449960527))) (node (node (lf 14026940553) (lf 1026906483658915868) (lf 14026940553) (lf 14026940553)) (node (lf 3020251173) (lf 963886874261880904) (lf 3020251173) (lf 3020251173)) (node (lf 48933972254741) (lf 7969885237237047148570) (lf 48933972254741) (lf 48933972254741)) (lf 3178765)) (node (node (lf 10805780629) (lf 963862685677174824) (lf 10805780629) (lf 10805780629)) (node (lf 3557072917) (lf 5460866824533992112136) (lf 3557072917) (lf 3557072917)) (node (lf 122060489179290) (lf 7453376408669798318116) (lf 122060489179290) (lf 122060489179290)) (lf 3162439)) (node (node (lf 18143888220177) (lf 963864885774172204) (lf 18143888220177) (lf 18143888220177)) (node (lf 46734412128323) (lf 8191210127429340741640) (lf 46734412128323) (lf 46734412128323)) (node (lf 108203214782563847118798886) (lf 7969876242132420296752) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3187075))) (node (node (node (lf 614411) (lf 954846689523990552) (lf 614411) (lf 614411)) (node (lf 57727112224777) (lf 918834384642572342) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731147) (lf 7305604288900155785236) (lf 7449731147) (lf 7449731147)) (lf 7584161841)) (node (node (lf 14161240211) (lf 7895981175048344272936) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 126451354222664) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151174) (lf 7453250305681208459296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293461)) (node (node (lf 85232590831888008332066826) (lf 1035920280788975656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 450601) (lf 5903651732698609958920) (lf 450601) (lf 450601)) (node (lf 122610177982622) (lf 7453340380972290916390) (lf 122610177982622) (lf 122610177982622)) (lf 3375445)) (node (node (lf 2886000675) (lf 6863008549512073887796) (lf 2886000675) (lf 2886000675)) (node (lf 56630151012419) (lf 8191264170624869285896) (lf 56630151012419) (lf 56630151012419)) (node (lf 135805189808295) (lf 7453376422963449479230) (lf 135805189808295) (lf 135805189808295)) (lf 1035930175722176523))) (node (node (node (lf 647185) (lf 981868288093667352) (lf 647185) (lf 647185)) (node (lf 1044931881915957412) (lf 8412670160794827784246) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 44535523156041) (lf 8560036929110215540756) (lf 44535523156041) (lf 44535523156041)) (lf 974951)) (node (node (lf 117110136283283) (lf 8633886966795087544360) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 1026937269984690260) (lf 16040583343) (lf 16040583343)) (node (lf 14967038151) (lf 7453376406470775062560) (lf 14967038151) (lf 14967038151)) (lf 3227941)) (node (node (lf 15944730714125) (lf 7896026213243641315372) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155454634) (lf 8560009900915381501960) (lf 104466155454634) (lf 104466155454634)) (node (lf 6913024067) (lf 7969930279830390702118) (lf 6913024067) (lf 6913024067)) (lf 3277151)) (node (node (lf 88255274414891845003001860) (lf 963869282075738164) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874311) (lf 6493920523659648335884) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257833) (lf 8781623061066245931070) (lf 15638257833) (lf 15638257833)) (lf 6641530511643681980440)))) (node (node (node (node (lf 1335443) (lf 774702703623634968) (lf 1335443) (lf 1335443)) (node (lf 96218610196643) (lf 8486466143189543338036) (lf 96218610196643) (lf 96218610196643)) (node (lf 120410416455883) (lf 7010501415318493364236) (lf 120410416455883) (lf 120410416455883)) (node (lf 925797) (lf 8191291226307494019142) (lf 925797) (lf 925797))) (node (node (lf 2214731785) (lf 756690506821730332) (lf 2214731785) (lf 2214731785)) (node (lf 129205167055019) (lf 8634112154473037873206) (lf 129205167055019) (lf 129205167055019)) (node (lf 5704933443) (lf 7674593216869081333786) (lf 5704933443) (lf 5704933443)) (lf 3162371)) (node (node (lf 117659959279768) (lf 92366493515816) (lf 117659959279768) (lf 117659959279768)) (node (lf 12550840499) (lf 1026940569324912730) (lf 12550840499) (lf 12550840499)) (node (lf 119311374647448) (lf 7010528450110397169700) (lf 119311374647448) (lf 119311374647448)) (lf 3277113)) (node (node (lf 6375858207) (lf 8633995055385167888428) (lf 6375858207) (lf 6375858207)) (node (lf 516145) (lf 7010555456314998652936) (lf 516145) (lf 516145)) (node (lf 127558718603428) (lf 7969930282029413957674) (lf 127558718603428) (lf 127558718603428)) (lf 3285391))) (node (node (node (lf 79791760533807327459983364) (lf 810731503327019032) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 1035926877858742324) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 7453340366678639755276) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411994799) (lf 8781623070961850581072) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7674638256168252833928) (lf 954848890426392604) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390292621) (lf 116555749425224) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522401300) (lf 8560199061995336056858) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3293453)) (node (node (lf 14563942553) (lf 963862686750916648) (lf 14563942553) (lf 14563942553)) (node (lf 12148162708) (lf 6124949611188743929864) (lf 12148162708) (lf 12148162708)) (node (lf 53332690034775) (lf 7674755351953225105444) (lf 53332690034775) (lf 53332690034775)) (lf 3293511)) (node (node (lf 6509830169) (lf 8634058105779951190060) (lf 6509830169) (lf 6509830169)) (node (lf 55531042086981) (lf 7674728314962298044424) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726957799) (lf 7969903263730184568880) (lf 135805726957799) (lf 135805726957799)) (lf 3383707))) (node (node (node (lf 81000834017446539126980612) (lf 1053925882802536472) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7046766601) (lf 1026920777310076982) (lf 7046766601) (lf 7046766601)) (node (lf 14027448523) (lf 6493974571253223391252) (lf 14027448523) (lf 14027448523)) (lf 974947)) (node (node (lf 29139004497941) (lf 8486276985408123666472) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 963882477960216652) (lf 4228243495) (lf 4228243495)) (node (lf 119311441748167) (lf 7969786161343779700768) (lf 119311441748167) (lf 119311441748167)) (lf 3277083)) (node (node (lf 120407194837147) (lf 7822230229749414133804) (lf 120407194837147) (lf 120407194837147)) (node (lf 335897) (lf 7674539163777948139528) (lf 335897) (lf 335897)) (node (lf 53332690018385) (lf 8781505954281794551846) (lf 53332690018385) (lf 53332690018385)) (lf 3490133)) (node (node (lf 15235063971) (lf 7896026217641687826484) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 8191291192222633558024) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076843046387410583718) (lf 8560181067388035842110) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 7516782599))) (node (node (node (lf 385055) (lf 981868289167409176) (lf 385055) (lf 385055)) (node (lf 1044931881915941000) (lf 8043744286519220420662) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 62127843418185) (lf 7453340371076686266388) (lf 62127843418185) (lf 62127843418185)) (lf 7986798647)) (node (node (lf 117110136348821) (lf 7527091329569755938856) (lf 117110136348821) (lf 117110136348821)) (node (lf 7583703085) (lf 1026937270790029396) (lf 7583703085) (lf 7583703085)) (node (lf 1777753) (lf 7674755349754201849888) (lf 1777753) (lf 1777753)) (lf 3227943)) (node (node (lf 1279039888305586188) (lf 8633895976193365557292) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 855786745484361882) (lf 7231862342004387381256) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15369789603) (lf 7010555475006696325162) (lf 15369789603) (lf 15369789603)) (lf 3408225)) (node (node (lf 99517413499043) (lf 1053941275965325364) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729259986953) (lf 7453151215494289850380) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181262891) (lf 7969885260326791331908) (lf 7181262891) (lf 7181262891)) (lf 6346436649659320827928)))) (node (node (node (node (lf 2483101701) (lf 774702706307989528) (lf 2483101701) (lf 2483101701)) (node (lf 127005338443943) (lf 8412697181293080428596) (lf 127005338443943) (lf 127005338443943)) (node (lf 119860593524939) (lf 6494001588452941152268) (lf 119860593524939) (lf 119860593524939)) (node (lf 827437) (lf 8560262136579375169606) (lf 827437) (lf 827437))) (node (node (lf 5436088337) (lf 8043591149838238384156) (lf 5436088337) (lf 5436088337)) (node (lf 1053944579064430763) (lf 8412670162993851039802) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14698586323) (lf 7453340374375221149722) (lf 14698586323) (lf 14698586323)) (lf 3252619)) (node (node (lf 2214797333) (lf 8633995053186144632872) (lf 2214797333) (lf 2214797333)) (node (lf 12282388643) (lf 125351842578528) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275482) (lf 7969759141945038684196) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3506491)) (node (node (lf 14966595743) (lf 8412670155297269645356) (lf 14966595743) (lf 14966595743)) (node (lf 175926021586976) (lf 7674638242969750470664) (lf 175926021586976) (lf 175926021586976)) (node (lf 1892455) (lf 7305766433879904206896) (lf 1892455) (lf 1892455)) (lf 3482023))) (node (node (node (lf 92919001391241) (lf 7896026202248525037592) (lf 92919001391241) (lf 92919001391241)) (node (lf 2751782921) (lf 7822257256844736544822) (lf 2751782921) (lf 2751782921)) (node (lf 114362968211596) (lf 7453376395475658784780) (lf 114362968211596) (lf 114362968211596)) (node (lf 131407344681134) (lf 8560289168072744091736) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1220755) (lf 8486484144393913319452) (lf 1220755) (lf 1220755)) (node (lf 96768634470564) (lf 117655261069384) (lf 96768634470564) (lf 96768634470564)) (node (lf 118761551708356) (lf 8781587012478017601562) (lf 118761551708356) (lf 118761551708356)) (lf 3260687)) (node (node (lf 119307817394313) (lf 981877085260431400) (lf 119307817394313) (lf 119307817394313)) (node (lf 4228309031) (lf 8559919828922833928200) (lf 4228309031) (lf 4228309031)) (node (lf 53332690001951) (lf 8781623046772594769956) (lf 53332690001951) (lf 53332690001951)) (lf 3162443)) (node (node (lf 725166411895472272) (lf 1053936877919010860) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 15302492357) (lf 7453376393276635529224) (lf 15302492357) (lf 15302492357)) (node (lf 135805324288167) (lf 7969930285327948841008) (lf 135805324288167) (lf 135805324288167)) (lf 3506559))) (node (node (node (lf 112711552966797) (lf 7896161310237346398232) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318121824393) (lf 7896125297933001785398) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893198023) (lf 7453205263087864905748) (lf 13893198023) (lf 13893198023)) (lf 2023651)) (node (node (lf 46732801122309) (lf 810740296735686696) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702695) (lf 1026932872743518284) (lf 11879702695) (lf 11879702695)) (node (lf 14967054551) (lf 7305766425083811184672) (lf 14967054551) (lf 14967054551)) (lf 3440925)) (node (node (lf 120409073868947) (lf 8412526040109193527340) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576050203) (lf 6493974564656153624584) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457315920) (lf 7453376409769309945894) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424599)) (node (node (lf 12013887651) (lf 8486322028001467220020) (lf 12013887651) (lf 12013887651)) (node (lf 15436726471) (lf 8560262102494514708488) (lf 15436726471) (lf 15436726471)) (node (lf 57731273498697) (lf 8191264200311683235902) (lf 57731273498697) (lf 57731273498697)) (lf 1035945568885194763))) (node (node (node (lf 1302673) (lf 8486529178191163850776) (lf 1302673) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 8634040096878999814198) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901283135817486237712) (lf 7969903248337021779988) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16577781975)) (node (node (lf 954862087519248530) (lf 819747497601056808) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 97318524526761) (lf 8412697199984778100822) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332287348809) (lf 8781559994178788212768) (lf 53332287348809) (lf 53332287348809)) (lf 3162411)) (node (node (lf 88521223348365) (lf 954857684640268332) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228309023) (lf 7969732104954111623176) (lf 4228309023) (lf 4228309023)) (node (lf 1053968771944571042) (lf 7305766430581369323562) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3539297)) (node (node (lf 125906229502117) (lf 8633995059783214399540) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745221) (lf 8559955859918876213260) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407411962027) (lf 7674755369545411149892) (lf 131407411962027) (lf 131407411962027)) (lf 756688305114120216))))) (node (node (node (node (node (lf 548869) (lf 756688306724732952) (lf 548869) (lf 548869)) (node (lf 1026919682631073957) (lf 8412670159695316156468) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729796874249) (lf 7674539165976971395084) (lf 57729796874249) (lf 57729796874249)) (node (lf 130857655943338) (lf 8560226106682844512324) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695919) (lf 6641584557038233780252) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 981884781841825846) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912791199888) (lf 7231844337501482516506) (lf 114912791199888) (lf 114912791199888)) (lf 16577798361)) (node (node (lf 14429708441) (lf 8633913988392851816488) (lf 14429708441) (lf 14429708441)) (node (lf 97318457409680) (lf 8486529212276024311894) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972287513) (lf 8781623044573571514400) (lf 48933972287513) (lf 48933972287513)) (lf 3178801)) (node (node (lf 87971467526284) (lf 1053936877918814252) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015911309471) (lf 7305658325498614562824) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778560549) (lf 7453376411968333201450) (lf 6778560549) (lf 6778560549)) (lf 3457383))) (node (node (node (lf 73735) (lf 7822230218754297856024) (lf 73735) (lf 73735)) (node (lf 1035923583082487970) (lf 1035926877187604532) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 44535388921925) (lf 7453250294686092181516) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211047) (lf 8191291228506517274698) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940557) (lf 8043600157037493141532) (lf 14026940557) (lf 14026940557)) (node (lf 26941055131661) (lf 1026922977138868282) (lf 26941055131661) (lf 26941055131661)) (node (lf 981902380739747986) (lf 7969876230037792391194) (lf 981902380739747986) (lf 981902380739747986)) (lf 3260681)) (node (node (lf 48930482233353) (lf 8486457129393218813992) (lf 48930482233353) (lf 48930482233353)) (node (lf 1482805) (lf 1035953266137808996) (lf 1482805) (lf 1482805)) (node (lf 120410684874907) (lf 8560081973902582349860) (lf 120410684874907) (lf 120410684874907)) (lf 3547567)) (node (node (lf 1826975) (lf 963864884700430380) (lf 1826975) (lf 1826975)) (node (lf 97322144410151951708749891) (lf 7453340364479616499720) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 61029808136231) (lf 7305793455477668479024) (lf 61029808136231) (lf 61029808136231)) (lf 3539315))) (node (node (node (lf 106507) (lf 8633895965198249279512) (lf 106507) (lf 106507)) (node (lf 57727649128485) (lf 8486340043499488362550) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449747535) (lf 7969930265536739541004) (lf 7449747535) (lf 7449747535)) (lf 62129856913457)) (node (node (lf 1466515) (lf 6715389554328785485864) (lf 1466515) (lf 1466515)) (node (lf 3288719403) (lf 1035953265466703944) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721031) (lf 7674593220167616217120) (lf 52232775721031) (lf 52232775721031)) (lf 3195157)) (node (node (lf 32437673615379) (lf 8634103139577201721384) (lf 32437673615379) (lf 32437673615379)) (node (lf 16577454263) (lf 7010429355525432049672) (lf 16577454263) (lf 16577454263)) (node (lf 122610245099679) (lf 7969786164642314584102) (lf 122610245099679) (lf 122610245099679)) (lf 3244369)) (node (node (lf 1335331) (lf 8634112148975479734316) (lf 1335331) (lf 1335331)) (node (lf 56629748359235) (lf 8781541966586139164680) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805726941383) (lf 7453367415764194721854) (lf 135805726941383) (lf 135805726941383)) (lf 1035920280117379083))) (node (node (node (lf 139275) (lf 963853889584152600) (lf 139275) (lf 139275)) (node (lf 128104447385737) (lf 7896161326730020814902) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040845519) (lf 7453223277486374420500) (lf 16040845519) (lf 16040845519)) (lf 1728691)) (node (node (lf 117108257235091) (lf 810740298346299432) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 8634040113371674230868) (lf 16040452267) (lf 16040452267)) (node (lf 14967038163) (lf 8781505950983259668512) (lf 14967038163) (lf 14967038163)) (lf 3244321)) (node (node (lf 1286173) (lf 819749695013699628) (lf 1286173) (lf 1286173)) (node (lf 105015911276715) (lf 7674566185375712411656) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859683) (lf 8191264187117543702566) (lf 1859683) (lf 1859683)) (lf 3440987)) (node (node (lf 55528894275589) (lf 837768494254080052) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729259987013) (lf 6051198665889813790732) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960348811304) (lf 8560226103384309628990) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 126451354222603)))) (node (node (node (node (lf 548883) (lf 756688307798474776) (lf 548883) (lf 548883)) (node (lf 88859811120682653817520134) (lf 8043744285419708792884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291179273090748661770) (lf 7453205258689818394636) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 876645) (lf 8560289157077627813956) (lf 876645) (lf 876645))) (node (node (lf 2214731789) (lf 7895963154052764991516) (lf 2214731789) (lf 2214731789)) (node (lf 129205167038635) (lf 8486529194683838267446) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728595) (lf 7969714100451206758426) (lf 1728595) (lf 1728595)) (lf 210014640652382)) (node (node (lf 100066162573458) (lf 963862685005971496) (lf 100066162573458) (lf 100066162573458)) (node (lf 3959857203) (lf 1053959968065929302) (lf 3959857203) (lf 3959857203)) (node (lf 119311441764505) (lf 7453232293481722200100) (lf 119311441764505) (lf 119311441764505)) (lf 3326257)) (node (node (lf 6375612447) (lf 918828888426643500) (lf 6375612447) (lf 6375612447)) (node (lf 105015844126878) (lf 8560036922513145774088) (lf 105015844126878) (lf 105015844126878)) (node (lf 125909316706469) (lf 8191264189316566958122) (lf 125909316706469) (lf 125909316706469)) (lf 3342697))) (node (node (node (lf 22541666230281) (lf 8412526029114077249560) (lf 22541666230281) (lf 22541666230281)) (node (lf 1384489) (lf 8634103146174271488052) (lf 1384489) (lf 1384489)) (node (lf 114912724082885) (lf 7453277316283856453644) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927759) (lf 8781623067663315697738) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879587985) (lf 918820092333621276) (lf 11879587985) (lf 11879587985)) (node (lf 3020251149) (lf 116554675683400) (lf 3020251149) (lf 3020251149)) (node (lf 1531272257522516036) (lf 7674755346455666966554) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195149)) (node (node (lf 10268876937) (lf 8412679160297501147176) (lf 10268876937) (lf 10268876937)) (node (lf 1387137825643986964) (lf 5682227753418909384712) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 120410617757850) (lf 7674737337554715590692) (lf 120410617757850) (lf 120410617757850)) (lf 3211591)) (node (node (lf 2214830105) (lf 981879283209945132) (lf 2214830105) (lf 2214830105)) (node (lf 46734412161093) (lf 8560145008904202862600) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777123) (lf 7453376415266868084784) (lf 131407277777123) (lf 131407277777123)) (lf 3219847))) (node (node (node (lf 1155085) (lf 963853888912949272) (lf 1155085) (lf 1155085)) (node (lf 3288670217) (lf 954863182198407222) (lf 3288670217) (lf 3288670217)) (node (lf 6375989319) (lf 7453178241490100633620) (lf 6375989319) (lf 6375989319)) (lf 7583965233)) (node (node (lf 1220629) (lf 8043555127638289121320) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 128650377510984) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856315822162) (lf 7010555469509138186272) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3162395)) (node (node (lf 85232590957989897477251082) (lf 1053934679298490408) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 450585) (lf 7010456377123196321800) (lf 450585) (lf 450585)) (node (lf 122610177917086) (lf 7969849215037097885734) (lf 122610177917086) (lf 122610177917086)) (lf 3391829)) (node (node (lf 11208532131) (lf 819754093060210740) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 8560199052099731406856) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 7674737351848366751806) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 125351037042695))) (node (node (node (lf 253963) (lf 8412697165899917639704) (lf 253963) (lf 253963)) (node (lf 8560081976655523119240) (lf 8486457137089800208438) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 53331750412365) (lf 7453250299084138692628) (lf 53331750412365) (lf 53331750412365)) (lf 974935)) (node (node (lf 99516339658901) (lf 810740299420041256) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 1053958868151566420) (lf 1450033) (lf 1450033)) (node (lf 16577716439) (lf 7674737335355692335136) (lf 16577716439) (lf 16577716439)) (lf 3309861)) (node (node (lf 18143888187405) (lf 8043600165833586163756) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466155454618) (lf 6125057697579801018376) (lf 104466155454618) (lf 104466155454618)) (node (lf 6913024035) (lf 8560226090190170095654) (lf 6913024035) (lf 6913024035)) (lf 3318163)) (node (node (lf 95119098552483) (lf 981883680853655604) (lf 95119098552483) (lf 95119098552483)) (node (lf 44535120453641) (lf 7010429357724455305228) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241449) (lf 8560289153779092930622) (lf 15638241449) (lf 15638241449)) (lf 6715317487938654404632)))) (node (node (node (node (lf 1327250) (lf 7822194189957278826520) (lf 1327250) (lf 1327250)) (node (lf 100616656707747) (lf 8634040095779488186420) (lf 100616656707747) (lf 100616656707747)) (node (lf 129206509478091) (lf 7305649320498383061004) (lf 129206509478091) (lf 129206509478091)) (node (lf 925773) (lf 8560226107782356140102) (lf 925773) (lf 925773))) (node (node (lf 3288473609) (lf 6641602571436743295004) (lf 3288473609) (lf 3288473609)) (node (lf 129205167022243) (lf 1035927977370370102) (lf 129205167022243) (lf 129205167022243)) (node (lf 6107619411) (lf 7453250302382673575962) (lf 6107619411) (lf 6107619411)) (lf 3187075)) (node (node (lf 117659959279762) (lf 7822338313941447966760) (lf 117659959279762) (lf 117659959279762)) (node (lf 12148170915) (lf 1053962167089184858) (lf 12148170915) (lf 12148170915)) (node (lf 1794139) (lf 7305676355290286866468) (lf 1794139) (lf 1794139)) (lf 3359035)) (node (node (lf 10805829787) (lf 918828889500385324) (lf 10805829787) (lf 10805829787)) (node (lf 516129) (lf 7231916385199915925512) (lf 516129) (lf 516129)) (node (lf 1044961022799544484) (lf 8191291210914331230250) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3309935))) (node (node (node (lf 79791760605864921497911300) (lf 6863008534118911098904) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288670247) (lf 1053941276368257076) (lf 3288670247) (lf 3288670247)) (node (lf 114362968260804) (lf 7969849200743446724620) (lf 114362968260804) (lf 114362968260804)) (node (lf 131407344877774) (lf 8560289163674697580624) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1204243) (lf 963856088607408156) (lf 1204243) (lf 1204243)) (node (lf 95119232770189) (lf 117654187327560) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530437) (lf 8781559990880253329434) (lf 119311307530437) (lf 119311307530437)) (lf 3162383)) (node (node (lf 14563877001) (lf 8412697174696010661928) (lf 14563877001) (lf 14563877001)) (node (lf 99517749035156) (lf 6272523563778688778248) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332690034767) (lf 7969930278730879074340) (lf 53332690034767) (lf 53332690034767)) (lf 3342663)) (node (node (lf 87046200935750735069642768) (lf 981879284283686956) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 97926681079912863791333380) (lf 7969876220142187741192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777095) (lf 8191264192615101841456) (lf 131407277777095) (lf 131407277777095)) (lf 3408255))) (node (node (node (lf 95118293082253) (lf 83570400493592) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318121824421) (lf 1035927976699035702) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027448519) (lf 7010483405318030360596) (lf 14027448519) (lf 14027448519)) (lf 811091)) (node (node (lf 46731190542357) (lf 8633850937998068514856) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 1026932871938179148) (lf 7449468967) (lf 7449468967)) (node (lf 14564384979) (lf 8191147090228696973344) (lf 14564384979) (lf 14564384979)) (lf 3293467)) (node (node (lf 102814874558611) (lf 7896017206044386557996) (lf 102814874558611) (lf 102814874558611)) (node (lf 1405152774043533336) (lf 7969687068957837836296) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 53332690018337) (lf 7453367402570055188518) (lf 53332690018337) (lf 53332690018337)) (lf 3539285)) (node (node (lf 11476983971) (lf 8043600170231632674868) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 8560226073697495678984) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 8781541996272953114686) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 7516782603))) (node (node (node (lf 647199) (lf 1026904284635856920) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 963870382258569270) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 7453367392674450538516) (lf 62128917192781) (lf 62128917192781)) (lf 2023655)) (node (node (lf 810733705035423890) (lf 7822239234749645635624) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 62125695672337) (lf 8634112170965712289876) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287348821) (lf 7969903254934091546656) (lf 53332287348821) (lf 53332287348821)) (lf 3260711)) (node (node (lf 88521223397525) (lf 819749697698054188) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 7305649318299359805448) (lf 1564735) (lf 1564735)) (node (lf 15772475619) (lf 7305703380186586021930) (lf 15772475619) (lf 15772475619)) (lf 3440993)) (node (node (lf 125905692565667) (lf 98963563282484) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852101) (lf 7674512144379207122956) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 8191246189211708604484) (lf 61030076604459) (lf 61030076604459)) (lf 6641584554839210524696)))) (node (node (node (node (lf 4630585349) (lf 6715425574329711493144) (lf 4630585349) (lf 4630585349)) (node (lf 127005875314855) (lf 8486484157588052852788) (lf 127005875314855) (lf 127005875314855)) (node (lf 128656686547147) (lf 7453232280287582666764) (lf 128656686547147) (lf 128656686547147)) (node (lf 630829) (lf 8781623065464292442182) (lf 630829) (lf 630829))) (node (node (lf 5436219409) (lf 810733701276532764) (lf 5436219409) (lf 5436219409)) (node (lf 1053944578930204834) (lf 954865383100809274) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14295916691) (lf 7969849208440028119066) (lf 14295916691) (lf 14295916691)) (lf 3318163)) (node (node (lf 1677893641) (lf 918826690477129768) (lf 1677893641) (lf 1677893641)) (node (lf 12282388627) (lf 1053968763756265568) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224209946) (lf 7010555471708161441828) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3522875)) (node (node (lf 1302683) (lf 8486457131592242069548) (lf 1302683) (lf 1302683)) (node (lf 4765294659) (lf 7969786148149640167432) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616135) (lf 7453340386469849055280) (lf 61029942616135) (lf 61029942616135)) (lf 3506545))) (node (node (node (lf 92369178460297) (lf 8043600154838469885976) (lf 92369178460297) (lf 92369178460297)) (node (lf 7046766631) (lf 7896044233139708969014) (lf 7046766631) (lf 7046766631)) (node (lf 1695823) (lf 7674755338759085572108) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 8781650096957661364312) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10403094675) (lf 1026906483659112476) (lf 10403094675) (lf 10403094675)) (node (lf 96768634470540) (lf 1035947767908483144) (lf 96768634470540) (lf 96768634470540)) (node (lf 118761551708308) (lf 8191327230915257237530) (lf 118761551708308) (lf 118761551708308)) (lf 3293455)) (node (node (lf 972865490711117960) (lf 1026913080728879144) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 7986405415) (lf 5682263782215928414216) (lf 7986405415) (lf 7986405415)) (node (lf 6510338079) (lf 7453250308979743342630) (lf 6510338079) (lf 6510338079)) (lf 3195211)) (node (node (lf 88521290514584) (lf 94565516967980) (lf 88521290514584) (lf 88521290514584)) (node (lf 15302557893) (lf 7674737322161552801800) (lf 15302557893) (lf 15302557893)) (node (lf 128108608413863) (lf 8191327243009885143088) (lf 128108608413863) (lf 128108608413863)) (lf 3539327))) (node (node (node (lf 94568470151309) (lf 954846690329395224) (lf 94568470151309) (lf 94568470151309)) (node (lf 128104984289447) (lf 8043699250522946633782) (lf 128104984289447) (lf 128104984289447)) (node (lf 14966972619) (lf 7674566191972782178324) (lf 14966972619) (lf 14966972619)) (lf 2023635)) (node (node (lf 83417800140907063963435012) (lf 7527082322370501181480) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819243183) (lf 1035940071998275660) (lf 12819243183) (lf 12819243183)) (node (lf 135804250415303) (lf 7453340377673756033056) (lf 135804250415303) (lf 135804250415303)) (lf 3490077)) (node (node (lf 837756402579759250) (lf 8486313016404165951532) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 32439015923739) (lf 7010483398720960593928) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585320401457315872) (lf 7674737338654227218470) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3490135)) (node (node (lf 15235113123) (lf 8633895980591412068404) (lf 15235113123) (lf 15235113123)) (node (lf 15436792007) (lf 8781623031379431981064) (lf 15436792007) (lf 15436792007)) (node (lf 62129454243913) (lf 8560199081786545356862) (lf 62129454243913) (lf 62129454243913)) (lf 1035947767908483083))) (node (node (node (lf 1433745) (lf 8634103130781108699160) (lf 1433745) (lf 1433745)) (node (lf 90068884532267570048622602) (lf 963870383332311094) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 101553901350691461298487312) (lf 8781559987581718446100) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16577781943)) (node (node (lf 954862087519273109) (lf 8412535045109425029160) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 97318390276241) (lf 981902374027870294) (lf 97318390276241) (lf 97318390276241)) (node (lf 53332287348761) (lf 7969930276531855818784) (lf 53332287348761) (lf 53332287348761)) (lf 3195179)) (node (node (lf 720662262378037388) (lf 963864884029227052) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 516151) (lf 8560027915313891016712) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 7453340383171314171946) (lf 1876069) (lf 1876069)) (lf 3391845)) (node (node (lf 810742502202319010) (lf 918833287546896436) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 48933166948361) (lf 8781316788803793485836) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411765419) (lf 7969903274725300846660) (lf 131407411765419) (lf 131407411765419)) (lf 7527028270378879615000))))))
set_option maxRecDepth 524288 in
private def p30542 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f647e78fd71fa53f3e7eb8fce9fc70244153816b1fb93f8605b80bd1f963f7e7ef816b02d22fd27efcc0f02da31727eec04b06ba0a0c382876f0d6a3f2c00180509f9f3f440e6804b00520b2c1ae82830e021ea437a833d1f9d3e4e38087a90dea00a41658f929fb709f4382876f0d6a3e940284fcb809606441ae8fcb02953f667eb8f9187323312372c5591acd1b4602586e90dca1e543d787030da23e427abcf5704fd3f5e0998fb89fab0e6c66f4fd3873233327e8c39919153f3e11b8ef288ff025c019801f1b8e00ec1518063084a10d46ec847f07de10146ee8dcd1bb63ede23184d907b511fe7db84450ab21adc3d6874505ea11fa7e6c04b04fe0a8c02f4fcb8daa0a0a7aec54f0aa2128429746d59eba1b5237cc3951a891b5e36b86f89f8f08dc7e34fc9872a35e27e3c23d17353f161ca839719a5269629d89a48e871c843a14fc38f5a1b3a7e0c0bf002d3efe0cc80889f7b073c1004f039e060a0a7ddc4630bb13e660148f989f7302a40204fb7813e111403d46bd8d7a01ea7dac0b31f67115c0444fb181663ebe22c8088914b0dfc4524fad84d2010a7d5c12f007d1b2e3ca86ca9f53192423e4fa78e5a1a827d2c16703793e8e25d80f89f030e8c7c04f0f9e1e01ea7d0c2cf1de53e7e0598f9a9f3b1cbc39fc7af0e7d3e6e16d80889f330cf41094731804e01ec35b87ad0d4200dc0028ef48d7701ec35b86bb0f5a1ea43508731006a001c1e74f97929a18ac4a74f9585ba02227c9c33d1de53e46141800d02953e3e04083089f1b006402a4f8b9e561c027c3c441004e0e8c7c34f89804e3e1e1f783d09eff025c22785a31efd3e0e7c1807a9f0b1d1423e4ef99df201ea7c1c6bb1e5600da360c6c100f53e062fb84129eff094c1fa869d804e1a727bec6b700f53bd677a820c8f431ec43d0865a91e30dec4784f7b804e08d400e80329ef315642404f0f9e1e08427bbc2a306013dd63b787049ee7021c2454f71834e13740884f6f84063db60e882be8e6f1c8439b46d78ede1b5a7b5c2b71ed307440ff4f678d7201ea7b2c027011a014401a8f639e561ac27b0c4970a6a14727afc2df071d09ee025827a8e331ec438c4f5d8f2a1c0a7adc0ab00853d6613e8f5780a23d56382876f0d693d4e0528f5185720c027a7c0a50572017a7a6c2dd04493d2e03e803e9e930b747734f478f6e1d963d887648d7f1afc03d4f458ebe1dec3de474f8f621d3a7a1c66f0a761a4a7a0c1a107253cfe0508f1687070c441c183629e1b028c7864f3d8266011279dc45b01113ce6050805e9e6f01f402f4f3584fa3c0e03d8f030dfd3cce3d686fc9e6307342d382129e5f01ec7878ef29e5b1ea437a46e78dce3cae3d486a49e4b00a411c8f248e2f1ed438b4f298162070a793c08507253c5637f8f1505f53c9600d80328d5f1ebc3574eef9dde0bea791c6b70dfa01ec0a482829e43012c01481cd1e3209f43798f118f5e1bfa787cf110de91a7e0148f188d2f1bc437c86970d3e1a8439a8f0e9e3f1aec03d469d80f61adc35d86970d3a1a843988f0f9e1e00da78ec7a90e613c6e37c876f0e693c660e6820c9e2f04640204f158f5e1c22789c45501113c463d486ba8e1b1a7c3864f0f800e0f42786c17d00bd3bb6019807b1dda1a82785c7950da93bfe77f86f09e131eb43784f078f5e1b42396c7ad0e593c1603d86d11e071ebc35c4ef99df21afa780c0bd021d3bfe3d686a09dfb1ebc3634efb8266010277cc20b1def1a7c37c4ef58df201ec34f86be9de707341054ef1818a0592777c07b0e0e3bb63d686b69dd701fc1c94ee985d23b9e0e78224871b073c113438b871a020c1c54ee583b2076c3344ee38362157a770c05908793b7e0a281708e231ec43884edd81de3b6276dc6730796133276cc31306693b5e0d4838f010e154276ac31d002d3b4e1a8895c9da33b142af4ecf9d16005a766c6710d253b2e0778ec9862a0cd2763c55d1d8b1d3c3d887749d87126c28780f1097d3b0618a80f306693afe27e83cb1c3d3af636e87518f561d4275dc74d0ec71ed43b14eb9899a1d343acc7b50eb13ade1b7837106420a6a75ac1df05ce0a6a3d9c2e5053112363d987b50f35120e241808109193ace27c8eb1892212ba757c1d303a20dca756c36f06e60744755c2e505353aa60558263007d3a9e13380449d4b0cc406080f69d4711742114ea1817a03da74fce9f17a60fb45e04e9f9d322f5c1f88bbe9d3b0bec37887ad0e0d3a6e23181a709da152a74cc40307d62f1274bc3dd0cfa0f6a74ac0a902720102749c45d1d230f74747c5b10b7619a2746c31506653a2e0e981d50cd13a2622e83dc9d0f11741ed4e8588be108a739c0b11ce53a0e0548199026606f2740c467011139fe06184a69cfb116473dc19d0a9539e633b868a9cef14e42b04e75815239ce09e80409ce304b40e2c0bd01f106fe0e2807d037d39be22c848a9cdb020c0e04e6b8be219dc3344e698156098c0214e6784ce010a732c0af060d398e07281f5002d3986170863e9cbf117420e454d88b2122c03e854e8a93153404285489cbb02b40214e5b833a11642a74e5988ae0f7272bc0ad0081395622b83da9ca7128c33383331ca307e400b4e4f83ae0a623bfc7b10efd39362e58e449c971ed43d94e49819a0582723c49f002d0de6188837906c139160eb82e30459) (ReplayFast.packedGroup 6 0x10d46b184051e1e35ac78cc649088e11f2787c2ed07213bce163812104fd0e063508f3301460b1c1c04d9f8336043c063837307151be6090814a8d9f0b1c15280250237072c196827d03d21bb4380407b80f61be408d86cf1b3e326c6bc8c2f039a3bcc669816b011e3bd615787ac9de7367c0e68e9f18e20b441ae833b05061c04796820b045e3f1c752c0a9027200fa74fc16d10e51b3e3678fc91afd3a6605884849cdf06640b3816d18de04b405e8e988f6b059c74146cf8df20b2408d807b067607343678c05054e1ed413e46cf839a0b2436787b58e023cb411b820a8f5f3cb437e46cf850609f41ae82a71869046e37c87b50236367c3678c9a8237046c3d7447f996631bc238c17d1fb1046e37c82c90f6a00a403d833b009607347378ea5174e327466f8239012e062c08d86fd18ea1bcc37b8ef71e221ba435486bf04fa10fc1528d2908e20464084813100760f6c6ed83f31b9911c61518e9f02ce049404b847f007606dc05384711bb13a96752823907322d92752c1cd05920cec37e86f31e220a0c1ae8fd09d3f02f479b8e999d4a044434083489cdf0734164833b1d322e9c11c86fd0de63bdc78886a904fa0a8c7868e6f18e93a6619d8fc7039a0b2437e86f31dee3c44354828304fa0d741518b531e1a313c737c11f19651ed61be87b51f8a367a3dac37d0df201ec19d87b5199a0e646bf47b58f6a3f4464e47b5846e1ed2439c0b90f491ed60e682c90dfa1bcc788828306ba3f523d8c22f1e791ebe1ca8d7e8df31be46a6447f804e11fa3d6c2d11fb91eae0148ef48f5300a478747a785923dfa34bc02b0d2d1e961688fca8f4711147bc479d809a3e023ccc02b1e611e5e0238f648f2b176c74f479188863e223c7c0471f191e361678f208f17101474c4037804e00da019c027006500e60138038806b009c01a403b804e00ea0a5c0490295082e014820a80ab011c02a428180960a0213ec04b04f90536024814c82a301240a843d380560f4a1e8c02b07a101460238050881f013420743cf80560f3a1ebc02b07ad0f5601583d4829f01240a7420f8052083a109c02904250836014820c842300a41084411809a1042029c04700a50a0e025828288270134209427f809609fa3aec7ab0eb91b6e3d886da80271ea400947878f521e2a376c7a90dd91b263d486c88ef71eb47be46958f5a1a5239ec7ad0f211c9e3d6873c81771c9c05d47258e4e1c9238fc7270e3d1c4e39387128dc31c9c37047798ef61de23b4c77b0ed11d7e3bd875e8eab1dec3aa46df8ef61b7a1d3c79d074d1e163ce87868f031e743c047718f6a1e12390c7210f311dbe390878e8edb1c843b8474b8e421d2a3b0c76f0f2d1ca63b7878c8ddf1dbc37747158f2a1db2382c7950ec11bfe3ca87148dd31e5437446998f5e1a62375c7af0dd5196e3d3865a8d871e9432d469b8f46196a1d3c729074d02ee36180ba80271a6c00946998d32004a34ac69500251bf60148fa08deb062c78c46c7814200fa35cc0b11cdd1a960568e6687033f34090c35907150346050804080f7034403d8d4c8237026c0e680490592046c1c0407b9b3e3f546bf81cd193a01246cf82c91f4a31d403d8c3501220a9c010816d1eb101ee64e8fa518ea35fc0e680491b3e0b241be8ba7012e01ec08c838080f73e9463a8c9d06fa2e9c00d8d9f012e02e40cc8d7f039a01241648029021e045400a80c9018e3f640b3852f00f601dc0c98ddd09ba13bc6ed866902423c9435086a30f5a1ebc37e8f230d8e09f443980df05460a942b98327040a34a203dc01b0472025c05c81cd00920b2401486a50242376c27084dd1b9a01ec6ee46a5812e073402482c907033c9435087ad0dfa0aa413e437d81463bea068cfcf07023e440688fd106fa3f4c02482cb06ba073414186a504723e4a35bcc4109c230f2352c2cb16ca3f8c59d437d80920b2c69f8b89198a307c1ae809702d600641538f5681a303447e4407b889e01ec77a86b70d721eb43d786a10d3200dc1e3801281a33e94165804b1fce313c6498b53180a006c01481cd012e08e4153827d0e021c143d4876f0d4a1bd435a8cb31de60144068837d0dfd3f9e0258fa5059606441ae8fe9039a0a0c38087a91fcd3fae5a4816d16753fa60258c1f18d60a9c05c816d04fe1b540a54fa5833204b478043819f9e0e047c8cc9b1a8a1b3e6bc804906ba0b540e686ce9e33012405c816902950e067e48fcf07023e447e881cd00960b2c1ae86cf85061c043d48fa48703012c1658fcf0d9e07341c08119025a3f9c3d4870105060d745a98c4f19663bfc78c4fe785963e9637a8f1980520cf47e38ef29967025c7924381839a066402582cb021e045400a80b7018e02f47d28b53189e025c11c801b07021bfc13e833505460a9419e811f1922211c10286f18ae618221c0c1cd0052012c0ca8cb309da13746558cb107e600dc35087ad0de21bf4779838105051bfe0e6802900961c0437f87a90f5e1a6c35286f50d72004c01b8f1900f60f1c2ce843f07ba32aa7d2c0a31f4a3f2a367c0a300960b2c7e78b891926009c04b819106ba3f9c08c812d18d6093c00d80b900661a843d686cf0dfa052c0b38fcc9fcf028c0cc81c29fb3028c0de4fcf9f9e326c7ec8d449fcb0664099810e9fb335e416a81cd1f8a06640998e83021e059c05b8fca9f9f)) (q (ReplayFast.packedGroup 6 0x154163807b03361ebc03f80b105ee046463e86a1025a30e217bc097039a0b1c35b8fa305ee310c153801904fa3c543808f751e561ad401b84750f1d310e014804b025631047d280bd06763dc437e8c431e5a3bca7d1c1cd058e3fa41538fa31e6609f27d1c6a10d5a025c15380190f1e014478a803702da11d463d46b78336025c0e682c71f461adc3508f0904163f4e19d8fa48d6f00cc01d8019187e02f420283ef0d6e04427d1c19b058e30e47c0c6a118fb07347d14c39812e32cc019801917e91ebe09082f300aa01ec3d7812d0336025c0e68029058e012c7ed8c39025631047d280bd067604447b886fd09c2310c77b8f81187930e60e6819b1fb6025c7e98c191f4a02f41a383410676044437e8ef70d5200cc01d801f187231f462084d7097619a42c783be98fb102420283f3188a30fc61e845709d23a423d7c2f300aa1ebc1548c7c9fdb13b41f04c7d82320734163878d04fa16743808f2b18f91ebe09087ae9fb7025c163804b054e00647ed4fe9823e2fd23d7c07b033606140de412185e6025c02a82c700f61ebc77581208c53145c3144eeb8096047c62e8119005204ac67b81a5017a043c0888f710676138467c86fd19da064c77b8f7e8c53059c0a641218f5e0bcc04b8055039a0b1c03d8fd319823bac0d2812100fe029c67a8629026233dc202803b0d423e8e7848f331e33082c7ac82828c53029c67a80bd021e0cec37e8ef70d5200cc01d8fe9003e101402c8ce91f4633da090c0bd1fa6330404b82c71fde04c467b86290546018c090833b0dfa3bdc35480330076007c2028fec824318a41518063084a069404b81cd058e3c6467a843519d2007c09080329e33025c163840500761a843558f330e960a0c78c83591efa33f2314c1a5012e073401482c700961e3413e8f150e023dd43148f2b1e5a1afc01d820b03260fcc19d8cf919da13b408b4fef834a0734087811106760d1c37e86f31dee3c44354827d006600ec151801f00c633a421a8cf5002e10141f78e8b19ee13546764fed99ea10d46744fe9806600ec00f8405080e33a467b8cfb0b2212ec1e146d582961b541414eeb8f5e0bcc02a81cd058e01ec62e8cb30d423c24799820b04fa0a0c19d82a306b206947758f238302017a3d7c2f300aa01ec79187ae9fcf3a2c1024f2382323c8a7f1cf2b006d31de23283dc8f5f3c8c0968f230146025c0e682c71fc61bcc77b8f110d5209f4659803b18ee0a8c031843518f604d43d74fe39e460734163820b0d3e0cec2ce8c7d02431a84799812105053c6604b84051e3131f609a8097196600ec63e840507e631ec72c8c7898ef025c6598033003e31da7eec34b01bd3f562c882729fa7025c16382a50f611ebe2028c7c8e1304647dc42f7839a0b1c61f82a705ed1be63d787008d9f168c22187aa85ef09f43808f2d069e082a179c709013e01b40458055058e01ec1798b6519ea1b3c66086f90f1a1a7c17b86fb0e4218c467e8fcf85da116c7e4c1a501111be63528cfb0b3a168c2d08ced19fa115c176804107c2041c04446cf839a0b1c152827d0e023cb4105833b0d9e3f3c62e42f385e601ec02a8fc9033601a404581cd058e09f438087031e5a3c2c105833b1f4a2d2405c81c102ce1be27e8c19b03853f260998f9181160102384c055039a0b1c03d87091f92303c5b282a704fa1c047ba8f2d0d6a082c19d8f911f9f04bc7e5c1a51e013e466078fdf1f2231727e4c1cd058e3f5c59d82a704fa1c047ba8f2d0d6a082c19d8fa516763fac7c88b489f8b0bb47d0c46501113e4601080508e1301ec3848f9116ca02847c9c12f00813e460cd8d9e9f1b05f47c5c12d03791c2602a81cd00f61c245b28f8b0d623c561638f1504f93e2e1c081cd058e0a8c3c6827d0e023cb410581a506763c3c3138cfc8c5310fc314808905da33f2384c05500f60df415487089f130bb41c7470983360734163827d0e023c44796870904160bec19d8f0f0c862f427c0c1931eff113c35f4f7d85da0e227bcc75f0d853d9605080429eb30cec7abc35907113d5621a80629acb10142038d651ad212ec798c591077d1ec60e5801d04fa3e2c019405580aa1ec276bc023039639c60288f5504f91ec61cd8cc48d630a8c1c0c1811e71015603d838100aa1ec476b4055983e0244153805518d605b401080510d623cac7eb8b89023e00ca02acc1f01220a9c1638e9517120064738811900661a8c35486af0e1a015430b82fa9ce300647988d0f01220a9c0cd81c30162358c05e8fa502220d1c738816700a21ac47958033006e04ac1f78d6509c23572738c0bd1ce2126c7674f3786760e42798c091054e0b1c01181cb04fa1c047ba8f2b0dda1ad40f4805102ce0d4c0198e8317110e061c0822f049e2e2409986c69daf093c5c44381870201ec0cd8d9f18d61b3c6878f231dae025c0998b889daf046405c81331712006c01986a31dfa0d1c1a0810902020464798816701c20dcc25480171d16129c76b852c9e63028c792c19b03813c8e0cd8f218146070a779c193088a3c7a6cfc12d08e10e061be8b89049e0df45c48097014601ec0cd8d9f18d605f423880610702046409d80330076359400f84051aae10d46b14d9f812e028c0cd80b90036047c01986a10d461aac7998efd0e96367c1c0816701c204d46b284ad1aae3bcc1518063084a) (ReplayFast.packedGroup 6 0x2e40b6869501c2014c2548425075a0eec6d44f7d834a0734167802901463df42ce8fd51b6e30e438e8dbb0b4e36ba7eac0a30092064c7ea843f08a63fa27eacf670ef63c44350827d00660a8c00d8f0d18e13df6167878d0d3e0a8c77b8f0d0d5231c400d80329b1f0b3c03b84531ffa36dc019871d0d421674621cf090d3d1b8e77f803881a301546a28d79059e326c7eb8cd301a208bc11f82331b72348c3528db30086011404080a1185e05ac3718443188636ba371c09d03160124014877b0dc606dc2ad81371b69310e2238dbb111716dc1ee40d180aa3f5c6698d451af2073464d8049059e00a403d81a501a2022c036808f013a30bc6d98041025e04dc6388db5017205a44458daf1b1e348c3528db91fb60fc43c6869f05461bec0318737086a310c1e84d8f804a046c04882a30d8a018c34a843518870e7c6d4488b9936334c6388169017235e40d284571116348c3528db91fb6310c3c6488b859e02443628f090d3e1e9e2ce83dc81a3351464d8cd30316073402482cf00520344097813718e236d405c81690daa0d643d38c2f02fe3b5c6918d8f026e36d404080ad007a36cc445855b07d606dc6d786e30ef611fc1ed4d8f834a0734167804304ce36e47be8d8f0d9e36ba7becfdb0f551e9e0d281cd059e00a405087a71b5e363c3bd87ab0dc616740db871d0aae36da6c7c1a5087e3fbc0448db305da36ec2298db7196713b472a47a7839a0b3c01486cf0d7e1eac77b85a70dfa36ec19d8f7c8d9f10fc2288fe881a3351464d8cd30316073402482cf00520344617816b1dae348c0208081015a36cc02282671b721e9c3678dae8f4f0f6c23f84ed09c21dec6db8db50dc6155c0db4629845e010a256c2ab023511fe22184451b5e13b46db4091804a0cb406f405580f6015401482c90122325c024823708fe04642568b93012e0494095811f199a3634637819b08e23e9405e8c2706760d1c1a081111ee2006426b84e11b1e19a46c38193089e1e9c35f877b1b223bdc350820b006e07241f48d191b0a163425d83be895b046411b8c9700920b240148709199a026c0c5811d025231bc6c680bd034a04440878f7109c20cec6c78d87089e1afc3d48ef70b46082c6c881c91d4e346223fc09108fe0e6c666447f812211fc04580971df62e4a23fc07b033601540488237192e0b247eb8b9308fe309c00c80330d421a8c78486af1dfa32cc03b81931b1e18a409a812d1b1a31bc05c816d01be03840288327065a12b41518d191b0a0d2c10581c703fe3f541024855841a00441e84629846e2e4c00c80330d463bf435786a11e121cb416486290416071c008800d0392346442a8c6f017a04447b884c509da36346c383f3079d21565c9801902da037c0288327054607fc10282730b221ae435b8d851b160fec42a4cb3846e2e4c00c80330d461abc7ec8cb29fdb0cec1084fd9825a31bc73ec16d1b3f014c30f8050996700a41648049046e2e4c00c80330d421dec21f8f091f86066c314820b042200342ce8cb3022202f41f08c6f1b0e05b4221844f029a362c6c785171cf932ce2ce8cb31b1e11142278d8b1cb2361a659c59d087e13b46c384511e46364a314cb93003200cc3518efd0676043c7d280b718de05b47ee447f8122015464b8fd7172601ec0cd80a30c5201dc0c98d8f1872364c23f812d18de32cc350873d0592367c31886491b1611647ae4e818592168432386309ce30e9c34d447f83360b2411b8b93014618a40c98d8f1872364c23f84711fb21a843518c6f02ce3c2477e80b90036037c1a582111b3f16742d3871d1b0d30e61768e808e3b118c7f6462981460b240cd804900521c740968c6f017232cc3508fc30ef610fc04482ed1b26114c2288d8f1b0e13b43148e7a8e3b028c164819b009200a41bb847f08e23f6435086a318de059c7e1877b1dfa02e400d814d029610fc06f80e10926022419582ed06c2364c38e84531fed0bde78d83d485530c9c0e381fe824315dc2ea409180aa0b240e68121054e09f43808f2d012208dc1a786fc812301540e682c902420a9c13e87011e5a3cac048804f05ee08dc37e839b0676322c7d28c4f187200845a987b51ce1048602a807b05ee301411b82a90232367c090812501a22d4a6cfc1190336028c2388c4f023e0df60208b5285530e6c17b8c0500f6322c0cd8d9f05ee3014645805506fa2d4c0e682c9189e32cc3508f33055209f2801c4590aa11b9e202855b00761b9c0db4ed785563b5a800c58d0cd139c61538e7080ab324c02a8d3e9fff13b41ed4ffd814e0b3c0e68029003e36a421a8063054609f43c687011e2216747958f671cb200ec1e48dae9ff3006c04a818b00920b3c01986a11ff201fc63e4ffb8146122a7fcc099059e00a401986a11fde1dea7fbc7690a3518a631481c09f0310147c0803a9fe31dec36086a10e6e3fc2090c12119153fd6202803a9fe73a2c1004ff1806e001c1e74e9d859216843238e9d04193fbe2228fef035236da7f7c43f088e3fa604482ed1b753f6e2d085a31b763f146d74f858ef63e127d1c71f0cb53c8e176863e9de707c400b42f787360bda621c2a31e451ebe75781fe8d6f18242b9857b04090bde02a823702410bce60c86a51889048602a81cd058e01ec179809702420bdc60782a7003209f43808f2b1dd600ca17bc12105e6))) (q (q (ReplayFast.packedGroup 6 0x3cb419d8280920f09fc13c82cf009600a402a89071d0605f41578c750f1e066409980891d5210fc19c8d291e3e0cb40c988331bba119c303490780aa09fc13c82cf05c239b40be82af1bc231d405c81331e7a3aa4117888b84d234a46ef80910b42310c362478f81721b2404886b580f634a2157c2cf039a0d7414187011e5a1ad479e4281845e1bf213fc279059e0734025802904fe0a0415482af174e0d741418f111ece10fc04481a7179a114c3848bd0855f1e3c15747978d6a3eaa3c7c78f19be05a47c98c748f1f059c79c82a300861b960e682cf04fa1c0479686b5845e11b619e86fc850309fc0b38279059e073402580291d062e9c1ae819105063c447b3843f1f7d09fe0b3827900aa0b84736827f174e2cec1ae8f4f05022de417e83710c0e08cc483427f84fe0abe7c98fde84ff059c13f42a98322062c66f428182ce017a13fcf3905fa010a13cc055192634fc13c8b890502307c00c827f05be1ad423682d31ad60aa404080b31ac61b9415787968dcb101c1f78d6911163572154c08d003230e4154446d80aa324c69f827917120a0460f827f0f1e33140c586b505be023400c802700923b5c68786e500fa02cc6b1846d006a1a8435186a70ef61abc374805308de06da236c08d003211b420383fb18d635a46ab80b90b2211c41de86ad084a014a372c055192609e45c48281183e09fc35a808d0f1e33140c58019004e012437286a10d461a9c3bd86af0dd210fc02981b7084a11bc6b346e585be0234372478f80aa34fc13c8281183e09fc6498b890d6a023400c878f18731a8c35782af00a111c67e184708f1f023405782df0dcb006415446b582ce05ac0b68cc518d602bc0cd8f8a855300cc117830884ff09e45c48281183e023400c8d3f192601546a682d104fe3b5c6c78da91a1e1ab4350822f00a2014c01a82a3084a0aa4635846d1ac602cc1808087090911b61fd8d651aad0aa66c786c501723a7c15480de84ff324c6a681911a7e0d74168827917120a0460f808d0032009c024805502ce05ac66280af0dca00cc01a822f18720c04151827f1e223dd47b386b5087e1e3c212846d1acf12146b14c39815e39b2372c16b198a02bc6a6819106ba0b44046802700921a847e18f330ef60a0c13f800d0546054428b830705c235ac22384531ac6396c6b3428184f22e2402a8281045e1b9416f82491ea6343a372c6e5198a0e5c6a646e58dca0a04117805504f22e2469f8c93187205f4635801b1b7202e46c787a50d8a071c0e580df1a1e0c9c6d746e58502015413c8b8902ce1b9261cc27917120a0402a86e59e9e0924687428180aa029413c8b89192634fc6bc8cc5012a0a046d48d4d05be1b9400e8d0f05720c1a372c0950316009c02480330d4e3cac37481b7034a022421f8f1f05a635ac7e78c390dca358a6d4cd8f0d4200cc00180050f49363e1ae82d11f863ccc6d4800d05050a0604a80a502ce3d3c68781cb003a017c01982a30d421ec479982d105a60a046a68d6b06b206947c44d7980aa09e469f8c931b1e35e46dccd4d1b6f066c6d9c2df173535e60528b891af205f463580b900361e946d481c703961b4c6878f2b0d920ae4019803901be018c04c83271ac607fc21a82651aae10046b44daf857207fa6d4c35d0322052a6c7c055014a09e469f8c9302ce35e47928d4c9af32e247a78d0f003a0294168835d1f9a1c0479580330132358c05281c1010a3fea5cdc38f095b0e4418d837288e311c40a5427984f208bc7ad8054855b182433281d50ae60cd41014279992634fc2568cc5055a307c02a80d11736023c0b582791dad0ab602a8c931a7e12b466283971a9a0ab40684d45804a334e358811a99370b7c0d48fb0855b348c6878cd3055a09e664d81cb0172009419680910d8a1b347e186ef0dea09e40f44d2385be1b3a156cc9b004a0ab408d4cd382d2326e0978c6a98e306a461c4c2f81f203fc06083328e1318fc31e85770c1112b63848054804300842564b9b9cd2343a384c13301a11b3e1318f5288e30d641c740d18156010203dc2631e79015603d80551a8a326c6bc8029059e012406881190d9e2e6c7e381250256047c6698db518e2066c2388fa5017a30bc19d8f710222023437e8db709c23bdc0c98f7f1b5d1b3e08c8d450d9e08fc1198db91d4e348a367c1191f2204646a28d79039a01241678f3f185e1c24669818b023a04a40b58c711b6a3b5c05e8f71034a348c0888db71d4e13846dc8daf0b46113c3d5447f8e421bea068c055193601246bc8d45059e00a403d80d117363f1c0d28da919a6062c04a847f185e00640b580330d421a8c353877b0d5e1ba463e843f00a606dc03f842508de12146d9447f812a062c0d28049059e00a4367807f014e36cc7fc8f8118e236d405e8131021e044419d847f1e5d1b3e04a818b034a012416780291b1e36bc367877b0d4200cc01d8ffd07de36ca6c7c0950316012416780291fb636cc7fe8fcf006636ec3508d8f0ef53f6e04a818b034a012416780291ff23fbc63886bf0ef602f477b86a10dfa00ec19d8405022e13846da4f7d817a045a6d4cd79059e36a4045806d013202346d98c2f1f9e36ec7be8daf1fb3169c3c6869f1fab1bec39086190c613df622b8ffa9b53073402480291efa30bc00c80330d421a8c78486af1dfa1bf419d8fa518e2) (ReplayFast.packedGroup 6 0x23c5fa42af84f2073402a8003011601ac01182af04fd11c61e68c75186a008469443cd839a037a157c1cd055e31d405c878f0e0209f41518f3d11160f3213fcba710e62d22011c167004609fc7ef8f4f08de05a4356446f8466319a13fc023045e059c13f83c11e7a2cea1e0c22f1e9e3cf41198b7880470f040e680df00450f063da82ad839a2e9c06fc35d067a1be414140538546046a011cc7502d2337a001c0550d9e008c0018c9704f201546bf82d5047a0cf40298d19055a3644132846f05aa08f419e80531a32006c01986a10d463c24357820b038e0f0411e801b00661a8c77e80b905723d3c0ff8167064e037a156cd7f05aa08f419e80531a320ab4237cc6f08de309c00c80330d461abc6cf816b199a39bc7d2446f85aa08f419e80531a320ae47868494855b0b5411e833d03220124014801b00661a843518f090ef61abc108843f0b42364c17082ad078339f461342ad814a02240cc849480a707247bd8eff0415008e001827900aa2e4c373846f05be2e4c0558c9708e2309c011830105823eac7548c97184e014c1568893026605fa029c16d02d631bc7528ccc804702ac13182691a3236441e0802303920cb40b683c90d9a1b2c37786b303da014c2bf8585084a0ef46c24471972602ac64b8471031619d2238cb931a46346405581a50f2e0f0416f80b9012211c4362479782ce3a0c666816918de04bc05e80f7021e1ba6189833288df08cc23746e7800635fc02a8b9301560e5c33acefb199912561cb8ccc88df39a468c43c9817202421e0cf9318dd000e02a86cf00050eb60598308874f118c1f042a9855231141afc26506090aa61fa8409080e30f46208c3f01c3138472a40038006038413c82a9193a08f4602801900661a84784846c855332743648c9d059e073411e833d0dfa1bcc77b8f110d5209f401982a300363c3462740e1800609e4167804b0052015407080a5015e02cc154835f186a337c6ec801902d608f461c86e7006631d46ed86a1017a04c47b8877b088a37721afc2a9059e07341ae8283047a0f22070c00304f208f407041b78d561d2c240414798323a7c6334143834e043a070c00304f20b3c0e6804b005201540db8191055211bc61a801900661a843518f091e661abc77e86fd0d3e0a0c13e833b0cea0d7c0a1814705563e9402986951a5231d4212856d01c212a424a83ad0d36371c1d383c10b4616446ef446f83220aa40c982cf039a012c01487971e1a31d405c801b00661a843518f091e661a5477e86fd0d3e0a0c2b6867506be050c07084950f421edc76643cd98d637820dbc27900060b3c0e6804b00520f341e4828306ba0d7c61a801900661a8435186a71e121dec3578efd0dd21bf434f843f067619d43d68c751f4a337c0b58053036e109423784891bb11eb67e187ac87930b3c02580290e023c447958f2d1ece00cc01d869f087e00641e4859d07ba30f21e6c05504f2000c167804b00521ec43cb83cd19be017c031816718861a84784877b0d3e16746358de108a611446ee871d1b9931ae1708306988700cc01d801f1b8e10d46ec84070dce377c3448dda987302e400d816900661a843518f091dfa3f7437e43cd859e0734025802903323c3463a80b9003600cc3508f090ef61a5434f843f079a02246e682e107b6378427684531bb91ec616781cd009600a41ae8da90506059c3808f111e9e3cac7968f671ef600ec34f843f079216741ee8d2c8f5b02e40b68695029a014c070856d079a12641d68e708f2f0a8c15c87b11a51000e02a86cf00051bb61318fab02fe0ab444946d18ae6164a367c1a51b651ab61198cc08503066c1c48fe5018e0dca0a7c2cf039a012c0148f1f0d7e3cb47ba8f18800709e416781cd009600a402a814f0156029405780b316a62e9c5b28b3b05522f241ae816b0da21b541418d8f036e000c78886ad1ece11bc029414f84f201540a78c9d16a60a04364c39719150a06167828102ce1ac46028ed70d6b01ec64846b182fa313c19e81331e7a3aa41178c910dfa0cb4317c6f70dfe0d5a140c2cf039a14dc60281331d52324415582808a6f0b3c0e68f4f1e7232441518281846609f419e86f8829f09e40e68055029e0a0429b862f1dea2e9a317c2cf1dae18bc7348d288c5f0b3c76b81cd1d3e307c0978ea9072e330229bc04f059e07340b3816b1fbe2d9466f835d05061c043768fe1025e3eac75480f7045e33041938023055607a2140c2cf039a012c014827f05022e9c1ae81911d3e1eb41418b4905461c047888fa51e5a3d9c19d82130dfa18bc117853717a10a061678ed705021ad229bc2e106090a0616781cd06ba1e9474f8283016e1c0479681331fca3aa419d8c670dfa08bc752427f809e059c7418feb03323e2a0a7c279059e0734025802900aa09fc14082a90d622e9c5b2835d0da20a0c0db87031e223c2c7b3814f087e145c29b8bcd034e3a6c0448bbd05c211445e846b18d6230d41cb8c0e8d6309e402a8f930f2e0b3c0e68c75017230e46f082e10d921ac413e46c98e021b2404886cf1a5130e63cb8c750172010c445c2cf045e098c4454797859e07341ae87a5050602e43808f2d0f2e307e1cb8c5c850309fc13c81cd05022e9c59d87a501722d24483c1991f190a0613f8279059e07344838c3506ba1e9414180b701721c047f28bf51f56)) (q (ReplayFast.packedGroup 6 0xc01080670552049464542a980ce008403d80030552000c03d802100ce04940948cde855b15ec00b42a9859e08f40928eea850317042e3866884ff047c0928c5c84f302bc0dec1990232070a094c23d0379008603d82cf039a00a4025800302320154033802116a62d940c581ed04f202cc0a5812905be2f2c05e81a51ee2043c0888bcd067613845de844f1ece1afc7888ef704fa1bf4151822f060909e60c582cf0052012c08c8bc904f22e9c0948bcb017a06947b8810f179a0cec22286bf1dee0d5437e4279831607340148119004611142218bcd177a02f40d384ed022107b65b2811d169106f616783cc829b0b7c18340b9891202e43d281238246376a0a5c2cf06aa0ab20a3cc4f024639d4658411b80060464363822f00f60b3c0e6848901721e940918e751bb5037e0e68233028d02465e48c7b024639d4712407b800600845c48067024a3312033c003023201540cc8053815e070a012c737079d008e02582d106ba3c0a010c0550006006e08c80d08007015413c8003011601ac034802100462e4c04a8099011a33346c58c27120e325c637801b004a34647a782b91b6e35fc031827f18d610d411782651b2636146c885a108020cf43718210804b31bc11a802505be066c02981670381009611a81c918de35fc196833d0c5e082a011c0210006019c034806b04f2015401182af199a325c0148c6f1cd202e40b48d19039200941e486c51f863c2434a86f5029a126411981c9041608342b68311067a0cfc7d1836080473a540114053817207241e486c51f863c240a58f590415008e3568e9500aa09e4001808b0042014c64b806b18de008c16f8d231a320724741816707921b14784820b06760a02029c233047e34647338d90804735fc19e8c6f1d06059c03d8d1903920f241058f090d890086001806b011609e402a8021012a02640468023191632bc6028053120e313a029c23d0036014c16f819b1f6a31f465586a100720fa465184350905014e64e81cd067a1bf43798f1104fa0a8c0de4023800600840468099012a01a4035808b04f201540118c0f187e014c0488db7186902460e6835d05061c047968fa5067608f437e405380a630d416f82f317ea02e40298c3503360b7c00d81cd18fa1a8436280391e4a059c36a809106b230641c4833b0dfa1bcc788827d05460aa2029c23d0799008e001802101320254045827900aa008c11e805305be125467a81a51f9e3ed467e862919d9014e01180030042025413c81cd00d6014c06f8cde80a7073478682a3078209f2011c003004209e402a8023047a0b7c04c8095039a019c035808b005236dc62e8cf50172006c0d28fcf1f6a33f467685a70d3e1e3437982a30d320e7c7aa8ce88047000c0108099012a09e40e6806700d201ac01480550046337c62e8cf506ba02e400d82830daa1c040b38f2b1e5a004c7a78cc1046a00e434f83c70b3a39646764023804209e411e800300420264033806b011609e402a8023091202e400d83cd023601ac045827f1e9e017c0298d288237006c0e680290d5e0994694832d02360a8c02f806302ce10d40488dc70d8a1b3477e86950dde1a8c0f683ab00711abe0168271057206f60de83068913073406f8c7484ff0c24185808700ba12220dec0871ff5008e0e680df1bb10086001806b04f201540118b5304fe327416f81bd180a024c0478caf19160bcc0108e95189d0bce11783ac837b09fc64e82df0116348c64882f3046606f4645809d195e0c241838269054632d43c6859d0b4232dc29bc45b0c7d06f60cd817d027206f2179c27f193a36dc179827f193a348c6488c4f004a01ac669427f8a6e09fc602808f191604e47528ea919220aac372453780d6313c13f8c050126023c6578c8b004208cc11f8c910d4a32d2010c0210d6909fe36486b10a6d008e001827900aa008c13f86af055e2cec04786b28d97126c25e46af84fe0b7c04582af07021aba359cdb716c91abe16f808b034a12545b2809d17923f3c7da8bd1177a18a62d3878d05460c1a24ac1a51f190bce045862884ff0b7c0e6806900d609fc1798b491fd62cec05c808f0daa2d941ac819b071d0bce16f806b01161ab47ef849505e6069437686af011e30641e48c7d0d891abe607802119810bce35786b3011e08cc11f82f28d6708cc11f8cc10d4a33ea357c6af011e027461f46af981e024c67a46ad830a3a0a13fc2df00da01ac045827f1b6e2d9404e8bc9070206947e78fb517a23f645de46759faa1e321c0c22f04663d445bc427f811618a4045806b1b6e0b7c0e681a504fe02743568fcf1f6a0e04151827d0f1a1c043818f2d1e161bf419d838906b21bd433a46ad80d631ec6918d451a6919d663f85a718f109fe62e8d231a8a3302011c27f0046000c1578ba7072e2d9213fc02300aa09e4001806b04fe19d45d382ad06ba02f40cc812d1f4a0444340834906260c6c1a888208ceb01ac09c8675186a024c72b8dd88ceb3a9411781cd06ba0a0c1e0c7011e5a3f4c37e427f82fa3a0c13f42af81163e4a13fc3c10559008e13c81cd0006019c035808b00aa008c13f82af0cea1ab463a8cdf017202746ec8e691a5208cc0e68029004a046c04882a30d8a018c7848695086a1a7c6e3859d1cb20e7c6e646ad839a1e9405c8c1e8ceb125405c87a5186a023c66f449598ba) (ReplayFast.packedGroup 6 0xb1c35f47cd839e096c11347cb88920e8c1eb8f9d08251f2601481c90d291f1e22683a30b4e0f5a3e2c5a707a91f0e17b84228f6b0134225877a8f630b540ca8f1e83d308d40e481e88f5b1e94716855919ed1e962aa855b19f11e5e0d0836b02bd1e3e33686908f1b02bc0cd80888efb02bc0ce80888e4711941f0471f85b60acc0e882988e331c645d0823d1a911c6e054803e8e33094411b824f171d048e09183ce8df302c40518bf6837b110c1f781bd07a91bd62fb801a8ddb0fbc1ea40519ec60142373c2e501111b963028ea28dc719fc33446dd858e072c152827c8db711442cf83d08dab067c062811686170dac3d94303861601fc18146cf80ba061a366c4671cc11b26725868e8d8f124427b84b08d33124434c46c58a763d0c358c55f0d371de43de469989ee3d0c25887510f710f361bf8ecc867f03bc19a42f7894214aa15bc0bf02bd011e02387db056e1f8417b87c5067e13d417b87c50dba1b843a8875d0efa1a640d887c30a221f4c3ee853b09223acc1e6855c8d331b843be84f50aca1b143e9404785ee1f140248047056e13d428685130fc21f743e1853b03623b8c0b9851f8db61dd217bc2f7056d0cc6331859285ef0bdc19887de879b13d433784cd07c61f4a198c3310fc10d963ae84ce866313d4024804d0a720f343b387650ea21d743ba855f0aba06d43e185130a221f6c3e987dd09263acc33783e309990bde3f382f70c2a1f8a17bc7e705ee033c1b283310f990d963f0804900960dec1b2871b0e3e1d443df860d1e861f943ee8573056e13d4344850d0b261f6c1d484b48663056c3f382f70092013402383310a3e301224ac2e5072110c624e84bc8793159c30142f78fce0124025861905ee1f843e48185030e056c0ac81ab0f9a0dec1b2871f0e321efc3918f43073a1f74177867909423b3c16142f78c321f2402e82f6866305ec34d8049009a012c21884190a5e14b464b86630c060b9c233863e85ef185c3ec42b78fa60adc06786990fc21f9c23c83c90fb6140c24a82f70fbe1ac43ba874f096212d4306849107660ebc3f287dd0fc61f642b986790b32164c20c86690bde10ec37883311ed51ac63f083c90fb60adc06787d30a060bdc3ef87e708f2125402385650aba06cc299853b0f8a14ac29487dd02f619e462384f308aa0f721e4c7d30fc21f9c23c8699097a127424d83c90fbe1f743b2853909fa11c234cc4310d621f6c1dc86990fc51ad602e82c28d6310c415b80cf0fa61f8428182f70d8e1f7c20c869b8fca18343f344318fb2185c3f342b78d6a1f4c35887db0fc21b24281804d00961b341d983af0fc61f642188d8d08760adc15a859b1b6a1f9c2f782f90f8d10c63e986b10fb61f8428186c90d9a1b141d787d9008e10c421e8455091602c40c38c1303661f12218c05d08621f140258d9519020adc06d869a8d9b1f4c35887db0fc2140c02680471bfe30ec3f384791c0610c424146c98f9218643f346b58fa61ac43ed87e10a06011c35a86c7086610bc3628c468d8f01340238c41086a3894362c4790fcd1ad63e986b107751ace33285988d631ab43ef804d008e130c25f849b07921f743b285410eea1ac43f085490aba38b4624847308661f62358c4fd0fc11abe29c855e8d5b127425f469b86721f2a34cc6150fcd19d61dd85928c5f126c25f4629883214ba2e3c3b90b31170614783728a3f185c306851e8b5b016c21c45218ae6180a28fc7d908321f9224cc4190a51125617b87df091e128425887dd09131d3c29d84718eea1572237c15b0a550f3629c851e87930124026848f093a14843ef42f78092013417b84930ece1d4425843c785ca0e3a1e0c575002d0eae24e852887130a3c30243818ae616521bec28f06d90d8618a836c8537074414d433f8092011c0d9817285ef124c29042f385ca0dac7a042b980521cd478e8ef71e3e002410642af809a11343bd42a98146022213fc5ad0f0a1a6a13cc3a307ea07b61e881bd9f4e00da0b3c19d01623eba0b1c01f012e094c2008036829715dc3014147803e0fa41e881239f4e00d208dc11b1b620ffc6d3411b87d20fcc6d640df818a3f92068c545094214a205cc19f018a057a049c6450b3e18c2048c0ab1f59023e2c883bc80f7043c08b84dd027d019e05f819702ee057a02ac20704020c5c19a402182be058c066852880370a940e58f1480070154001802100362e4c13c8125199900c63508036805f012401482d503223be2010c0030232015403d8021011601b4033802f0062025404c81bd191633d413f812919be02f416f8fcf1f92069467e8457021e0444676833b098a169c17b86fc80cf0084045800302320df4033802100da022c03d82cf0006046402a8093012202e45b2814b011e0b7c59d8381017a06947e7810f1f6a2f4419d8bbd0dfa169c33a40b98042022c78b80028127019c0108003023201540688b65013a2f22048c08b023201040f640678122019c74a8b5280cf024403d800300aa36dc0334091800602440a38b5281230084045807b0006015404886cf01260b3c08c814b1d5202e423880df024611ba05cc2cf039a04643638e83045e059c05c409382323f44739814a812301540cc8db300420154001807b0122024c167811902963aa408d8c19046611c208dc00300f6052c74181670235019e74a814a8043)))) (q (q (q (ReplayFast.packedGroup 6 0xf042ca4ed186a62182739c7790ebe1d5433784910a7639ca6b1ced1082a056c6b1852b0cc6199c756836f0b3210cc0c18efb16a53f0e29386689df701640c18efb03093eb61a888d68cb319641974fa3821220ca7cec37706d93e4e0d981af10593e4633f8d3e873b0ddc177839c99f709d467d82c29da312940ae852a8d8f14ec76886c69f1b117420f4dd982b614ac6ec8d5c9f170db47c0c3211eff0c8c00b44ad82c212b2534c37f14d12bf6249849115f93de61b681a102c13dae06680169ec711542454f598cee17627aac1b3035e21da7a9ce47097e3d4607580169e93055c0c24f418846115421e4f3f81ce005a79cc08507213cbe04084229e3314ec57e4f1785b60a82238c76508e12b26567861515913c0e2358b308d2319c41bf86909dfb06e40444efb837603ea77cc67d09e53bd60ef81d10b293bae331865d09e53b8e0cf8ed7818a0582766c37f13bd196632c84b09d7b02c42454ebb8bd215c474f4eb58bde07ec2cd4c938bd2324a754c66d0c4e1a3a57bcaf715f53a9e13982b304e13a7e33b85ce9d3b080c1614af78c4e2bda74dc35106962412741c6250c562c8273ec6250c562be2427c505109d363e3128d8e9ce712bc26683e30ab939c600b83230f2b128c334478b8f2a1e2a59dcb3b1d7612ba737c34b1511396e1a889489c9f0d444a74e2d879616aa6f0c37b154137761d98eb29bb70f6c2ec4cb589ee036c0d98cb50d8d37662528d909b8f140c27b8aba9b7717ac1844db986962a4a6dbc6270f1d36d60cb80889b6713d43454daf86a224926d4cae509fa2ac2573c4fd15cd367e28184f713d9147e0da87ec82e306cc2b2851f02e1213e28184f7109d36563158ebe9b2706840444d918516005a6c7c62b14693616173863c9917322c517860d1461322e30a860f146d31060cb81c0982b026460a407b834e01ea011c1910045301e3368c8a8d4f026435349079882301a445c90711151ec601487b0837b02640de409388a2024a63fc23b1d3931e663c8c7e9743064c5d041e9803a07a23e2c4510f891e3616f878c86bf02cc1af47a3813a1e8a3cec4490f391e661698798827b04f438d454f8346153a6bfc1a91e1d35e62fe8eb49ad70b8c7274d69877a12f26b3c5a70d2d35960ad852c9ac7056c6aec52b0cce0dca6abc4671a9b0b9c0444d4588ee15726a1c15b19d934fe18d83488d770b7411541238d76000400581229a6b02f431783be9a5b073c11441ed83da083a694c6650ba9348e04b86969a3f0c541b74d1984ae3d22687c1151efa04fa686c46105ce17fc31d469783da1a5a604c1c90466082a5c4c1cd17112b6e6048d0d0c2e185456d4d0d98122ca430d8ae098131834308860f15b926864d0861915f51f8e60487e3191d242e33f85710b9d1e56485879498eb0dcc1598eac8f17242c5eb878b17b930364f98ab101b622b2485cc75181901461da83b31215006600c805099fb072416a820a99f702840304cf9817a04bc07c4cf783a20802676c49d0a5533a63348cdf8af2005a66cc373072516de2db8c76811b0b5419e87a880a302340288032993b03342938164988b311411c8c9c99a7049404a80328a9f117c292854e999b3b9400b4ccb834a0e4231cc1cf045918de31b80870c71331614782bc9833169c60c4cc387c62f52660c17900c132de24984ae996b1d3c3ba856498bb072462e454b8a2e152a658c27b1eea1f4a655c4a70cd130260b781691811328e1d984f91be9327611a8d20992f164c33184c0992715c42c94c9188660182645c6270b553226313837f0f1d32061f883fd176131fe63f8df5081237e263fc3ff0802387263cc3e907ea0fcc7054c7587e60fbc1fa8e3298e707343d5469f859e1a7a637cbc507ca2eea633cf2d041931761188c388cab19542d54c0d981a10142038e1c981b384c2048e168baf15c42ca45d38bae19742e94c0380160f5a5a0cb41191205b46064b4182de05a46014b3f8832180a598c05d08792cbe5978b41165a05ac59f4b2f965e2cc40b68b4c965f05bc0b48b2e989f0cb42c441ed802200140f64c4989223b6a623c3ef07da2f820a3c39f028d311668682451a85310e1188235173d1b26364877296bb1ef43bc855c96b72d6c11d8b5c988309041298cc286030acc1804b4598e62d141208c688d6707f43598332987f15c42ea4c3d8ce63de476d4c3b8eb21dca353c6a70e660fbc1e78007006930e616487aa8d2f1a5c1064c358cc6199c0f04c2b819603040c04c27873e0f941e74c1f8392306616b820c982b11ec609cfe30e8d303e2df87cc980f336411c8cca980b0214040813503852f3631985770b9d1906040807f0c812ef6219841c974f3b941124ba18a3205425c4c2cf04252de606484e9022d22ce20a80d086c705041b148a191422de43f880d911652de606a80db10c1228641788a101ae281a5b2c49b0d0219a25a9c19b0dcd2d2634084f2967714e428d44b380ba0afa0bac1751d7a12ca48bc6c30eaa12ba486c6650665241e15582a51855222e60a82a71a3d21ce24984b08e271c4c3ab45af8b5e19a213cc44904f1147629c851c8fcf327c671816b186d1f960b78169180d1f8e0b68c128fc30b8c0eb82268fbf0b740e78257044d1f7649289170762243232ac6550cae13323edc1dd03be19a23ecc3210cd2077c1b947d38096) (ReplayFast.packedGroup 6 0x15cc3048dbb0b2616540fd81f7207a3574230863f0106005c0ac852b0aa219e433480c11c9e3c8281ec461083a2ef425982e1061202bc00b86cf017e060a6ddc5730c1211846dd8591192615cc30484610c7e07dc2b9860908c20b8481e8017094a1a0c81fc0c70cd140f62598573083a182281dc37b1b6d40de252852a9b770b042ca82bd00ae0b846dd8e609abb129400b4b9b8ae60a3c302903702b635741b882ed03522e6a81bd0370ae60a3c302860908c2107281bc573051e181402e84b305820b840fd81f7061202bc00b8157030540c633e85d08287050c2795029842e30d2804c4b91e813f6603f807d07212bfe249849115fd3f4e16f83909f5b19fc2e84ef39de60cca347c66f1e8a1a3a7b5c579043217527a2cf45099d33a633e8ce899630b1c6584f69813e19241668eee876b0ed41d98aaa9e8f0d4449f4ef588d610e2768c35310f53b1e28a868a9d6f2a341a58a2a9d5b143431746b18d621a4a727c5110d15054e0a989c29b673b44503486f9b6621ba4e1c9c30c1a184c30789c49b670d4c50e46c98d92157a6cac5390a762bfa4d2c539134935960788d3d8a2612fa432c5390a7621923fcc35306960d443fc4aad86a622024dac34b14c52186492835510c1256642983551221217607d818086630bac5d3415382a60cc44d0484d89fa27aa17ac85d155a13fc426415382a60bd44ac89b49443359455b84fb10a10bd60a982f512b2258430c8a368f5f02042a842f585ea056c0a98959208e17a434485ef0c6e36cc3d785031b1e412c69e82430c2623124f7c72b0a5d256617a815b1b291d8e28389f08b1b0324089454d875210da17ac7630bd217bc0a983310b1a1a244da89a1060618dc2a689ef1442256451185031b1e0bd46e1454d860618dc29c854d12c227d451b8a330a060bd43138dc28a9b0c0c31b8d8f1b66140c6e18e3f0a9a38d423c896305e223ba6d9c61312a516363b183150d060ccc2c681f91d5a3dac3344d95862a3ab4746476382a636543b189b5a02a28a23b1c33113423adc6ca83a9136a124c6d98503095e1d343b1851d0282411a6d9c15312a6184c4fa4d959dea0c541b981571ca23a326b2c4f90a0e219a42ec4fd0a1221726b1c50309123aca0a9c32702a5350e7638cb68ed314ec75441539ac6054c0ad90468ea30ea465b41539ac6054c3a8476786962a1a3a8c7511ac640241988769208d1d466b190090ea2054e3b386770ae2411c2ca81531aca40a47b481cf1e1e17423b3c677066215c42ca90371aca3bd48148f69039e0e1482247518ea20cc48238141134226d429c851d1e8e40c23a8c31b2092050433d8331134226d428e87671a861d442c983a91b6632da6b1c9951c9e17a431b900906621a243418fad02b6358c820903b09420e9c3068613131226b46ca89c8892b0dcc24a836e9f5b393c2f4900906623eb47e9876982821da27e9c683208240fc81e866720753eb672785e920120cc43b4814120823f623b4c9a1136a1834309851d0a7227243b48fd29c9f17bc7278faca0630f3454c8ea915293f6618d8eab1fb200548188109094d393e30c8e4ea0134054804504b8bde17a434483030c6e370a395c45f083d1a562509018876f1a5439583b6a093410475685948dc715c4371451d89261472823d0410b2a3abc8144d658bd635942ca49a19342183430989a2a08b19f42ea85d11d460f643844f699ed207fc821c32106d9410633285751d5540fe1b78321205140f61b982e5199540ee7c08668a06303ec8184d6583e640a26b1cd631ac940e622f85509deb3bd48145037a052005425389b6852307841488088a06b0f6c2e94f61802a0442770c0b11dc13ade2c98d438aea40a2198c331077226524f4c47708f227a226dcf610a6a11c2198c331093a350c0ad84bd0a5e3adc22f855109b626dc7c08eaaa06740cc41184ff13d940ce28484fd10510cc61988994a05b14ec29c8a0e86630cc481684bd0d123d442c950319e420dbc817c19b030140b633186670b8e3ab40bd8f40a0573e041b750299f02005c0ab8eaaa04f409c6f2855b19c9409e2ab855519c140966718de30ab237a2811c57503c13c860c08f2103093d067a0843aa04310ec053848a962f0ee420f49b7864215d43344995932a1844309860d132d26d64da8b170c2626da4dac60d1369407e2f4868a9ea3198c2ba8f510981407633d85130d150cc626184c10d120cc280dc49b0a1a12f280cc5d50ba2405e23283da9d6f020c0d48eb6a02b184c30689bea0270d2c546501186960d4c42050058a26401243cc35310f1403e288900d8bda39e2805c5ef0d152cee2498b3a8d8f13dc3634ae1802e0c84674499595c2185c30c899495c32b8430f89ca936b18644da5009964618644de49c3a012186430a89c2a0132ca430e89caa00f381470a83e917a9401607884c29e3314e478c4ffd86fe3d0a7fdc67f0af219a27fcc0a500bd1766331865f0bb13aae1b98eab06dd3fde0ab80168bb3088c2ec4fef88060ff41f88df29fd715045804fe98cca0db26b4c49d1ad13f8e2ba81f30b293f8614582c09fbf07dc00b4fdd8cfa19a27edc67f19d13f6618d867b0cd13f5628183b3095d3f4e3de8fcc9fa30e5c2af4fcd8c5619b43474f91843e3e42256c161095a0dc27e3c53b0d1d38b633d83488ad715ac3158e2c9df7)) (q (ReplayFast.packedGroup 6 0x13b4609c68d17f516d62238099049e19240db803a8b5f16d42d74b8f80ae061a54eca9d176e0fbc7014a9d87c60fa45e9487d945a0d4c43e4a4786f62a724aac37f06f6291244cc37f06f6291a26fc4df09aa19a2275c4e509d63b9244bc09f1e291fae115863904e910b62788668885710ac216889901b2225a216c0d501ae2552215c8170fd6036c4084427884e31ec2158bf6884f10b42138bf496b70b2c7c14b3d8132304c59e45cb88ca172c1f04b4b8886156c1f58480967b109c85e424b8496344c12a8b6e849709241258b8e96730dcc0d0836c966b2cf45a58b3904762cd25a5c24104a6307259ecc3318422cf2483c90716b62db25a2c8911689290e1bd837f148522460da81af11212d1640381b30fd12d0e5a28b43169608e46364b4398d208ec5a14a3986fe28e288fc3f91c2544762ff8438a2372f541fa8e149cef126c7ee4c538d3639da2e7c3db0b9d1f8e3f18c5298d309041298c68a233198433285ce989b081413847098e12181a5a0c67b0d152cde5a08c4c96672cdc88c8b33054a2ce288cc2a705562dca694c6611a5116165f3858517e12e4610f85d50cca0d2259bcb3716e20ac45c84d93856a0b7c6c98372a22f0a2c7c55115851e3314889c2c1014a0182888c57503ee171a887c2ed0c0944362308f22a217286423c89eca213072411a820ea20f1a840194fa79f4e00e2882c43500c1440e116826a95a7185430b8ad29daf3b5c24a5101821e005411650ff81b622ea87ec0a5030d43ee2bb8604a1f30bfc16150f7844a076419950f589b23a1a879c3c51acd34be5bd83f31a5d43c60fd8594a1df0fec6d650ed877212f2875cd9f002d43a6233845f02953f0e250841c9e8b232c17c89a29d7319bc7a286929acf3ac42488eb89a933f0c1b94d27867a3352650c18b031e06346504cd585aa0842643c65f19a931860e7834505d2089262dc4511acd316622b83e09817302c128824b047e342a605cc0b0466090c6a44c0b9a4e08dc6894c01980205b40b48c0a980330040b78c86989b31345f941218c7a048431f4c5397f2314c0b58c609897312c0b58c58989b316c0b58c4c984308e461050df803a437a873c2ed0c79439600a80f6a1c7117c20e50e18a2e058286fc2450065437630c86151305436e0648116a1b3069c08a50d78b1e081286acf2d183d409e416853b105140968139024a1a715c42f4859485c7075c1718224a1a302f47a5810e9e433c840cc8180a0ff031483f50cf8152070a866c11500fa0102865c45d07c143262d08c1f0df61dbc2f150c785720f44862c00b00221eaa861c6190c2618c22f5c5710bd5044e05e8112a1830bac11550bf8a6a157a85ec44108f942ee828801701ca0cd285cc0e5002d42de33189ef0a5542d672384bc8f771e143dd45eb8bd61652691c2c91a45247630b891c852b059c22b84f2850f0a5414381529f53027c7d44f83804e3e0a859cee5045142c61718088a15f11241d183ce83bf0a7414c81df0c0536162ff8d84a15b15cc302473b8e9e1cea855c097006d1f262bb8388899b12442664031803a1f2401850a98e9e3ac2853c389051e3fa2852ced904051a9e22186a6a147017421d4c7d859e31f278dc5a70f8e3c6c10850a187f6007c01a509f826241ea84ec55d0d361a4a84dc319066942660d9855ea12f020c042863ca0d731e45db906b17b942561dc8592a127016421c50918cfe087c80c40638142018a847ce75030d21964328da10736338a846c21703c1422e082838e8b931724334483786f620da844c5290a5e03440d18088a10f19fc2ea5085818a0612841c017210315d40fb8594a06f065c0b24d7b830602fc07d4d7582b2038c0c24d1d802e055c8154d1583361252618c5330d2530a61dc843c8f2b19f43ca4c23a06e372a445c88b1aea308c1588d149837306c6bd8c310556349260dcc1b054a0ac46144c1b98360a9c68e496586fe0dec4b250379c121a3470646958cbe1a5281ac159206d40c68189034a0ff067c088507d83a607fa83dc19f018a043a83cc01503fd41de2fb827c898303d426090758cce0cd2839c349034a0442065c573019541c682a8e50a0df0ba4113506d8a56069c81cd0390a5d41ae1f38bc082ab02242a381550a5541a633f9067a09a19a2832d0510cd1418e0fc9057a0a2415c00b4a3986f628e2830d051066923c61bf88f09b03368469582a51b01417e0648668a0bb01fc03e838ea0b71a0482cd04d0691415e0748334a0ab1a043ca490d921a1652829c0e9002d414618b8319002d413618e904c9dab042c76a8b6489c7138c26b86688197032c302504f8202005a826c31f002d36966d28baf0472354a0bdc17902f604fa825c4730ac906e60aa81b90301367e34084a3063e19a2426cd9f109a2802824c4970a823b6a823c05d08713396077833899ab199c1a44a3f86f60dfc51f486d808209aa432c395072e3352427c86510da150443342f5909e0bd266bccd7072a0e6c6724cd79b460e5c66b41238056048a38cc71904aa094411f8b80a08b1fe446d834f0fed3bf633d8efca08303040618668a07b020404281c29dfb0c7c1a44dbb833a1542615c1bb1df904ee0c1813b03090aa623c8d62819715cc6dd859503ee07ec2c9860908c240f46ae90410ae619dc31a8669002e030461580cb030a14ac0ce82a8a083) (ReplayFast.packedGroup 6 0xb241678bed1f3e2faa755c1351ee139d65f38e5f839e005a689c11902563dc45fc41898312062c5f1813709ba03140884c7f97f204dc7b84c73868a2fa2633c4670c79027e29e8be507da344a00dc23103920b2404f846708c22fec5fa876b009a110c015853d00361cd478e8ef71e3e082c0c9833b01be2f8a00dc3a300362d6e1e885a317f91ece29e802b17da027c122801d006e1a843968f090f662fa416481c90a4a082c5ff833b08ce11845fd8bf50f6a42bc0c984c50daa2f8a3d9c53d17da027c122801d006e1aac3a586a90e1a1a84396843f0f6616743e58bff08ce11845fd8bf5009a42bc26284c717f204d4880907f068a2f8c5f7819116b51f2e5f68245013e0b347f286490fc20bec1528bea8f6710fc04f8f8717ea11845ff8649001f003c240479d803a09e23cbcc6d17c91e4e0e78259044d00fe2f986dd17d5006e1d18449215e0f4400d8bff0b4e2fa41308f3c8037131400d8199015204cc83f811501122f8c19d82e105da0b9c1758e57007e2fb45f78beb17d22fdc117809f039a00ba00dc46717f6131c00d4789813200da3c3c09f0ca2120229ec3ef07d62cb400dce7517f1003e1f784510f223e1c1ea800f17ea14f400d8bfa8e93097402147418b3e0e8c2fb879d0f961d042638f1d17f21b6c1fa8b2d026e395a3a2c0290d821eac3a1801108251cae0258c7285e70bcc5f1470f8312063c6338bfa8d4b08443d48f090002441a2a7c6a5015a2ff42a783f10e170104383c13717f1153e3528bfd0c8e178c2d384510bce1e243968f090a9d178e11d823104722ff45f38b2d0a7e1a945fb454f87a2004460c453f81262ff42928b2d1cce02a43b54525813e0b5c11c852387de316a237c09b031e0d9a1a0c0ad18e1059e2178bf080d301a42d0823b0d3e1bec39081670be617dc5fa83411d45059e740844708a62fdc5fd846f039a2fac17281670ed511be32385a104760b2410686fb0ede179a1b3c6470b4208ec164830b009601240048beb17c631fc106836b05ca0a8c37d829d0e4217cc318430b859200a43d586bf1dde071c0e6876105462fac318830b0f6617cc1b38eaa868308ec0c4807708de11ac0b186f917ca062c0c7852482c7117432385a10c4208ec16486e717d61a7c37d8f090e421a8431885f31f1a10bc5f8816306822cb2237c6470b4201dc0c482c917ee024c5f9845d0a4614fc5f7846f0dce2fac34f86fb0e961c847d48631084a17cc20f453f832a0644292cbfb0a4a2f8a291c45d0c8e397c21184250be611f474087610e9111be5fb809317e6176c32385a100ee0624164846f17c6062c0c98be517f613b429190cb0a7e045419d9069042215dc37d90b70e9610947d4453f826a39e2237c5a100ee14942938bfb018a11bc3cb8beb0d3e1bec3a5847f8a7e1202237c46f20b90e7e02684410e610946176808f872a2fba00dc443011e1e4c39e8f1d0e8a0f447d48011073e109400d8bf0811f0b3432484430c6217cc0c48e850a4a2f8c0c88bef05d20d141c8401b88be024c5fe82cd0c92110c871872b0a4a17cc5f1808f0322062c5f38bef17ca006c5f485a7046218c423f820c803706240498bfd0c92027c1748345011202a4596824f1e2a006c1718bea801f0e8c5fa839f17e2003c003800b01262ff41668649013e110c01586c10d7a1afc7c2874b0e423c2c7ba84250c2218c42ce85a717d209445fd90e30a9e145c5f1808f02a22f9c1ac86dd17d635ac3f082a3045e3da2128c09f0c92120416685550f461a345fc8be517de39d41748b2d0f9a3e0c1228be68127094432482cd013e024c17d859f0886178c3c990c28bc71924166809f01260bec2cf83ed0f0e18742f140938b3e0fb41668649013e110c38587070e1e3c7439e874b0db60f540498fa909020e8c29d85f3084a2fd43958bfa9fcb2fb41668649045e027c1f78f1517fa3f94864870d05f60a8c1ca839b17de2f940cd90bca1931cd435486db000e00da85ecc5b17d20ba40e7859f0e52178c2bf838f1d9208127f2cbed1e2a00b413a4f15859a027c11783ef18b62fa4324844304b62f9c00e80370d521aac386874b05f6187c7d44c69834a31a408a84dd17f20fac1f98bf71cae2cb2634cc69165a04dc0998bf917ca0fc4689cbfd18f70244636c39b17d931a60d283f307de2fe45fb8c6789ba400a619ce6904662f9a372c1cd0dca2fcc11b8c188dcb073416b8e6717ce08c4152820d0b3a3a245fa85f70dca225e72c8bf68ed70e6c5f246e58c92225a2d8cc1d07b50d065ff8e5509da2fec1a085858d1a2fba1a0cbff1caa13b45fd845309c22fe472c859d09d2131422b80ad034a1b9c5f582d30b62145c2c285bf0d4a3a445f48be70682031c0e68fe517ca063c2ab85430466319c3b5458597fe069405684570dce2fac1698e5509da2fec22984e117f239642ce84e91d2e2ff404482e905be2fa48188bed039a15dc11d820d0df61c8431885f717ea1f0c7c680c5085e3b3c5f88be70b0a0ff486445b197fe069405684570dce2fac1698e5509da2fec2298e590b3a16c45fe808905d20b7c5f4903117da07342bb823b084608345fa86fb0bee1c8474045b197fe069405684570dce2fac1698e5509da2fec2298e590b3a16fc35285b117d22f9c3728bf50bee18c411990d50f253086322864717ee2fb416f8fb4983b))) (q (q (ReplayFast.packedGroup 6 0x1c41b5801305ae2ffc00a90f50bfa01cc5fd807909de39c203cc7b5094a154a039cbe9059e2fac16b8bff0bfe2fd42f982d517de01c41b58be306b20b245f680130f1a2f9478a8bf700f201d405b85590a322e8436c87430eda104c2a183a3098a405c5f9407197d243d416a8bef059e0f1c5f5401397d20b545f782c521ea0e3c16b8bff08c22fd42328bf30746119c5fd8f1517ee0b3c5f582c917da0b545f7807900e601c405b83591f020dac5f1851917421b4c36c8f1d0e86104c2f98c7517ce0724009801d165a024404f8b5a9e2b0b5c5ff90f508b63c52818c4c50aaa15645fc8be509c23f5c5f98b2d07de42ba305c4610bf61f0a26fc12b17f1076e1ef84eb17f607640ed84df17f2075c1ee8bff17d6020422e8bf50c1617dc5bc90e316592de62aa8405158511fe2d082d70482083437d874b08fd084e31081c7002a43d42ce857916f20cec18e8ffb0cfe088c27485d117d2044404882d7042604645968f090d4239545fb809921423dec5f88be70b220ef4743843896f3005487a83d9022e2fdc2768fb520ee2fea1ecc5790b3a188400a90f50132045c0878b7907b219f408c87db1d163b948188beb17ce2fa40488b2d03963c243508f7a9d5708bc87a825f17fa3aac7ca80af17ca3efc1a28fd89f0b0e5c0578be49d5711942148bf29a27111c16c8f1e805f00a40e6804b013208f419e802f0dfa2f8c79687b11f0a2fec0c68be5018a3aac6898ff517f142ae11c90aaa26f119487a90b185c20e92383cbe903922fcc60c86fb1e5a3bdc39b90b1226e2fec2638706a26f08745fb8707169702645f48bf30392306437d874b1fae2f945a586490c8a2fb40488bfca163114416b85a700523f5c5f283d707aa002c8588bfb043a2fdc04c83eb0d7e06245fc50b19fae2f940c78f1f0116026c09b804317da2fe413483f117f941de16f85849e770b8479d4035812a049c01a435f9fae2cb45f4823d0c420f142e98be90b3a3f5c59683f308a204ac7778d27183e1a7c5f78be717d60b7c1af4eef8df63c2439b86a107a2001c01c4c9b826a3ca2380c26904ba174a1ccc25f068a1aea169c2d320ed09f604c90f50b3a31ec59683ef07322fa416e825f0fbe1f840448227060a2f9c5f5846708be071c151801d17fe2fd416985f704fa1c047958249006d0e6687a85a717fe119c17080888683012c1528eee843b116487a821d17f213742a8421d88b202745f98fd717ca31ec5fe83f119362fb410e834107310876056804317fa2fcc5ff859f17da02b487a8089226e42c412c821d17d60aec5f382a5130944de5f98bff17da2fa42a7826c99373f5c5f28c9b1f7d02762318ffe8133026404e9136a28708f434b5141a2462cb289fc5b717fd0d7e159835ea27b1f6c150513b810a01f424551398136025c89bcbe51fae2cb2883d10717f544d67eb8796a1eb06645f281a51f7d41562df82269d0304945f24c3988a2114c2268bf317f643d45fa416382c62f921ccc39917dd1c8600b904d0b8a41541ed416387322fb2034c0890dce0b1417482df17d62fa45f6804b039a3f14106809718721bec0348721080e3a045fb85f702c62fd223fc2d7048210fc231845708ba2fec5fb8bf5080e026423f839e9f4f167c1fa8fa707a944ce8998bef226a2fac03582c501663e547da845b08aa2fcc5ff8bf50b3e1d24596834505c63464117879d17cd44ce16582d9226544d616382d322672fb45ff80b308b63e52898c3f50482168c0f6512f97ca44b61a28fbf872e2fba23ec0af1f7d10a6221801d080e1e24355874b0d421cb404c842917fe19142cf8481037a3e1c5fa845f0a762fea214c443003a101c3c486ab0e9602642308bf50c9610a423e512b85d6098412f825b0b722cb45f68be722522fcc89580850f661daa895c2eb0c7d129e1a186690192391c25351298b7231da893c6450c922ff412f8beca24b09741308bed01262ff2890d12122473f5c3b5512197da1d26055874898f73f5c63d8be4a20f1a345ff425184a20222871c26100853f162d185a117e63f145ff45b197fe021c2d850d5845e08e40218b2ca1870d145f750bd868a045c85bc0c720bd3ea655b83da8397072c167823504193e7e0598bf7088611142238bf317f62ffc27690169dff3bfc01b4e4d8232043a13dc2c7054a3d5c13d4c73898a045a06fc193031e2f8c5f280df0f662cb2636ce4d1c8a2fcc2ce85b907aa309e1fa8bfc956f13b45fd47b5835217fc382c52f0aa51a9e2f982a08a170fbc0f6847b8b3a18fa1d2c0ab011105d61d28bfb02ea131c5fc813517ca063c7848f6906760464013808b072e2fbc1a28be9047a00ec355874b08f61dec004820a88f7022c040807d1e2a2fdc2ac87a30c2e11ea1d2cbfb02ea131c5fc81350a1505d65fd8f69004e022c0ba83ef17ee1be40598be5074a2fb40c78bf5009a1ed47cf82c918e62fba285cbe507de142a1d2c17507d20fbc5f88bf7085e120a0bac1091ed21cb40ba8be5074a142e5fb80b318d90e962ac8ab682eb04640d586f9037604d41f78bf90aaa131c45b86a7184e0f3c38283a502ea142a7cfc18d05961dea7c6cbed049e06ac01680b5027e0464045807f19a6437c0028be70e1e164461c8be9039e096c85282249f0b012c1688f1e9ee30f6c5f94f69887e042408283db17e6113c2a88bfa9e2b) (ReplayFast.packedGroup 6 0x2fbc04f8be9018a2f8c00980b708920b2c5fd82d903162f947eb86f90a7a1a5c59642d980921ea4863833b18d10b2e014804903261ea435e833b1e160e4c1ac8ba08137025c04f8be90192031c2fe8bfd01363a445f9409ba1ea025c04f8be905962ffc2f18bed074a026a165c0c70192025c04f8be90bfa2ff42d7863e835b0d1c66c4097812e08bc04f8be90102010c04dc23d1659025e04f8be9012e0b2c5f581cd087e00a40628be300920324009809b17e6118c22e846517f614c45fa8bff032614642fb86c10f56137c3a185a112760dd42f78bfc8137026c5fb809f17d2025c1658beb087e00a40628be30092004c0d68bff08ce11845fd8bf5032614641d186c10e8617d420941ad839a10fc0628be3002630642d386fb0e561cdc0c985c517f60e8c22f8bf48137025c1658beb087e02040b18bef013e2fa40628be30026115c7e7845917e62ffc5fd85a703261caa04bc09f17d203145f180c921ea026416c8bf717fe115c22c845517e62fec2988bf50b4e14642a9809b165a025c04a8bed17ca326c5fc83f306be2afa04dcbe301322fdc22a8bf508b22fec28c845717fe3f5c5f2817f01362fb40d680910ba506b67eb8be501362fb45f4809917ee115c5f985a7117a24e40d6826310e21c1c5f345538bc62fb411e8c3316590b2e21f809f17d203145f180130596064c0c58bfb17ca119c23184591fae2ffc5f98bf7165a169c29e9142859710fc040809f17d200a40628be30092004c35e86bf1e3e1b047858ef71e3a1d0c1658bff0aa6117422a8bf317ee169c2e28011183208bc2f1830917d9171621f808107a21e441f5870b1659154e0628be30092004c21f809f17d200a435e8f0b0d821d0c1658bff1e3e3c74040816317de02dc00a8bf509be0a841ac8ba117f6118c22c8bf317ee169c1d18f8707a22cb463481010081137e5fa8bff087e012400980290d821d0c78f8f1d0d7e1d842f9852106ea14645fd846308b22fcc5fb85a7074618c41e88475081d0dd621f841308220e8421283bd17e10b2e21f80b7002a1194233846117e62fec5fa851917420e8c26f4163813e2fa401480c517c601240638013016e00541bb819105960b640b18f0b06ea10fc232846708c21b045f98bfb17ea1d0c28c8ba107460d742e2841286eb058c78582cb05b203145f1819106ee027c5f480490192031c009801521ea182c2ce82810b5e2fcc5fe85fd0d4e2fac1ba85530be617fc5fd8bf5089e14643a246a78322004c05b81cd06ba1cac34f815108921bcc28b8bf51e22108c2f982828bfb43d411d824117da0e94596455386ea17f42ff86690a5e13bc2a9460b8c7e0b2a216c7230c1610b2316c4ed0e45058e16582d9018a2f8c0c8809f17d200a402480c9018e004c35e862d17f6058c221844117e62fd427682812195058e06380c9059603145f181910092004c04f8be900520b6435e90f5087e02243168bfb17ee1be47d881628c5b113c5f9828118ed0b6687a808b0132022422d8bf6859743d45ff82d90116026416580888b8b17cc1ba8bea85b32ffc0628be30322027c5f480290092004c16c85c50d7e3c7c77b8f1d0c5a131460e8bf30b4e0f5c0088f988c5b304c04f8be9005203145f18049002606442e286bf1dee0e9c5f985a7067a023460485e3047a2f9c5f68e69165917162298451089a2fec5f98bf509da432a16ccbff013e2fa401480c50b3a171433e867f05b218b4223845117ee39545f9462d97fe2f8c0c8804900261af4785868d17f643a40c880b721ea154c28b837b02a10b660628be306ee027c5f480c7002600541ba8beb067a0b622e2cbff018a2f8c0c88377013e2fa401480490192031c00980b7002a19a42bb837517d607341ae85c5050617dc5fa85cd0d7a3c2c0a885171d0a304a2e6c453088e11445fd85c997ee32cc5f945c58092004c05b87031e223c2c7b3815108a2113428b8bf31d462fd21bac36f05410b660c883770052012413b835d17120dd45248f2d0c5a3c7a04fd0f5013e04041a28bef072a0e5c5f6805317c90b2e5fb84591825027e06480c7002a08b404f8bf30b8a1734334409f8192031c00a822d00e22ffc2ce8225018a2f8c00983c50596172459686a7013e064c5fd845f08b22fd45fb82d91fc91a9e22880b7002a026404b8bf717da115422c825f17ea2fec5fe83a30a320fd41e887410e5e2fac783873f1742137e20983590d4d027e03885c9165a2ffc228802b045e1674024809f09bd17261e28fd70e021e5a165c0c9018e0054116807117fe089487a808905962cb489280ad17ed0b2e87a8089011603240638015045a01c45ff845100560894117859d018a2f8c0248013013e0b2c26fc69d1dda0fd400e8bfd04b62f9a165d0f50112064c0c58bfb17ca1be43be8fe4813f01c45ff84510b3a012487a8119022a19f433485b317fa0fd434e819317f6137426f4013802a0b14009809f17fe0b2c11680c70b910b2e04f8bff00260c7c16585c9819201c2165c09f17fe004c1628015044e17245f682cb2185172687a87df04ba097c5f38b2d17fa3aac8998bf685b32fcc11682251a321674117870104be2f9c596879d17f9027e16c8bef058a43d41c882d917de0d14009407986d62f8a039c3ef013e2cb2038c5c30b91004e1628be905ae2ffc009863d17d20b3c5f582d517de)) (q (ReplayFast.packedGroup 6 0x11f406f424797da194489c846508ba2ffc5fa8481039e075c5f38beb048e1bd2240c013002d11f60ca90c288db1c745fd844501321f7c5f3801d089a11945ff846d17fa101c1268645006e1aac3a584810aaa2fe427083de88db097c0ed9054889b43d42168f94889709541248bfd17ce16e43ef442d815e2f9409287df17ce00740578be501662fdc016808b00260dd435d822f04be3aac0198bfd17fe1aac20391270e961e8c1ccc07b17f50dd6057912e84f7071c13d8bea807f2f9c040807f17da18ec686803e806b00740458035006e2f9412280af17d90d9e11c82c92272004c87a8f2b1e5a00ec046835f82320d7619d810e86af44e41a3c78709022ff4324913e84af15cc2cc425184ae0944235830b8df21e5a128cbed08b643d41284257a1ea058a036c3450b0901ae04a8be5005a44e45f6809917ee01b4035808b21ea079c79d8fb51f620b445ff8bf317f61cd42cf83f51dee1ca410982551f4e1794002801d0afe08345f38be9039e095c8528d188427004c87a84c5098e044409a8bf883cf2cb489c8bed00da004c87a82e105ba0b6c5ff8be917d61684120869f0df61cdc0f38bf307ea1f1477784c5023204420f3cb2d22722fb416e8be904820b845ff85a105b62fac34f8f090d421bec3b786f70dfe0b7c5f7809517ca02645fb82d9023204d45fc833d059610241ab85e500720c9c2bf81e717ce084c10142d9802643d460e811085972cb404a8be50bb60b2c1388be9067a44e45f6809917ee01b4045822f21ea3cec5ff85a11a4e1bdc37d86ff0e6e1dbc16882fd19362fe4095840906ae179477783270afe2fcc102821384263962168d0f5011602645fb913917da3cec5ff8fb501122fcc22a819107462fd2165d13917da02645fb808b21ea0b7479d8fb1220d0ae60138e450c722fac5f3804b05a2007477642819e66188487a82e905722fac2fb828117e616fc6078be70dba2fb412f822703b63ed45fb42b9889a0ae41a28e4485731cb487a859d0b7e16cc2de8bf307460f5c26290bc85033ccc2fb82810dba2f9c12d8c608503113439383a30bee103c39e8bed0732167430b8630835b05945f1419187ea1b6a0b1c0b31e7503262ce8c02816f169c2f1809f857243141eb409b88ae2fda04bcf9517d101a60348036811b08e48558069800a082a024c46308ba2fec28c8bf48027004c05b80c5018e03245f18049012e026c0348bff05c20bb417382eb17da2fbc5f58be922720d74014809f011a2fcc3168bfb085a2fd45d0844b1e09023604b806917fe0b845f682eb17d208dc1768bef05ce2fac236809700d22ffc1758be9005203145f182ed17de0b9c5f5835d039a0b845f691390136021c0248013016e1bcc7968f111e0e3c7c1418151089217cc046409f812e01a45ff82eb17d20b9c5f581cd05c22fb489c82ed17de021c0628be30192031c009859d050216bc5f98bfd04761a9c36b820c80d3025c0348bed05be0b6c16e8bef17d62fa404f86f302c6167419e8b8882c7027c379809700d22fb416e8be905be2fbc16d8beb02c62fcc19e879882c7025c04383dc813f03145f1809700d22fb416f8bef05b62fac1ae82dd17d2073404d8087002602dc7888f07050605442f985f7011b145c2118bf480d3025c0348be905d2023a034c09700fe435489c809b012e021c0628be30092004c0348bfb08a6027c596816317e61e9c89c872b17d60b940468bee82c744e42d38c5d17ce14fc2a78bf6813f026c01480c517c601240098f1f1e3a1afc77b90f5013e2fcc2d38c190f520044002833b07ae3bb426281190229027e04d80c517c601240098097010e0324063809f1d220f6c5fe84e108122fe204fc7a70e6101a6034844708a21722034c0292272026c04b80c517c6012406480c700261afc77b806917de026c0628be30092025c0438fff17e6169c0464069a272021c03f82e506ce2fac5fe81cd0dca3064596806917e5026e04b808700fe03145f180c9018e01dc0c9818b03222fec5f28bef18e23f5c3c682e917fe2cb45f68be9047201a45f9852509162fda034d0f500d213b45fe8e8f07c1025e0628be3012e0b645f9809b03263ea204dd0f5012e02241658be50df206b45ff847d17da1924223809b0116058c5f7809f17d203145f18049068e0c2a165c1ad17fe1734165434785b22fcc04b87a6859703145f1818b012e0b645f987a7013e2fa401480c517c6012400990f5012e022404586bf0ec21af478582d917e60b2c5fa81ad17fe026c0b18bef0192031c05b87a90e560cec5f5839306b2054428b84230be618043188669184213c45fe85bb07c10b660d68bff013643d404b80890116058c5f7809f17d200a40628be30092004c05b85a708a20d1c5f2818b0d7a0b643d482b90f563c2c5fd833b00220f5c2a08f5702a10d1e0458fd70df214f462d8b2c859706b45ff844d21ea025c044808b02c62fbc04f8be9005203145f18049002602dc1a38bf30596042c276839317f60d640c98f0517410b2e1a38bf3035a2ffc226840d013643d404b80890116058c5f7809f17d203145f180c9002602dc1f0859d05961c145fd4347835a2ffc04f8be90b4e0d1a0d6c0970c7e43d406280c70192058c5f7835f035a2fd42ce8281068e2fca0d6c5fb0bfe06b4334435f812e18f21a3c09b21ea025c044808b02c6) (ReplayFast.packedGroup 6 0x26604c86a11e12072c60f8beb17fe11947cd409980522cb400e8099002643d43c48f7b080a0464068c27f17f1025e5f6803708ae122a035c42f090d00de0358037091501ae01b806b01a22faa035c06b17ea2fcc5fb803721ea025c0188029165a3e1c39a8ef7047a1a7a035c06b17ed034687a8f9a80d700dc87a8f9517d22fcc018806b17fe03446c28bea81a3110c0148b2d07de0264167914281770b6c180406b80522cb416b823d00522cb404c8522808f0b8c68c82c0806f2fcc018802b006e021c1844037810e2ff40148b2d21ea08bc132825f17ce2fa400e803717fe307c37d8f090e6e1a846698be500722fdc7d8845517f62fd410987c680730fbc3c4403780522cb400e801321ea09445fb8099037a0fbc639833b007100c60158bfd00522cb401b8be9008e08bc1328be7003a03445f985a70b5216945ff825118d62fdc151809907de110c13e806b0f122fec35086a30e5a1c9c37581e9065206442308bf5009a0e8c85780310992196c0c480ba8323169c5ff82e108f503462ce889700522cb40158bfd008e09945f3801d045e00dc5f4859d0f4e10fc231845d08ca2fec5fa8bff05ae06445f883df01a2064c20280748327013404c8029165a004c87a87891f061a840c981950e5a2f8c5f784f109d240c4270816506d212fc60a8669084a162c1e1419188d60fec2138b3d07421e2431186a10e4e103a0c4c60f0a32104a04dc11904fd011e01b8be90b3a011c5ff85a717e6225c04d816385b60c2204ec4050aaa06dc3c4409b808e2ffc01b8be90b4e2fcc2ce8e8917ea00a45968beb0bee0f7c38e8bfb0c0e2de403ac4e117f101ae11a81c9003a1e240f580698dde1aa201bc59d00562ff412f82dd0fbe1f841608304805700a459690f50056167401b806917d211343ef8be700d62fcc2cf8bff02c60272035c2dd00522cb4236809a80d300ac87a85a10b462ffc5f982e11f4100e6884801d1dfd00ae0148b2d04aa00ac5ff85db00522cb487a806b00722fa42e980691f3602245f581e705be012c34f8bef1e5a3c2435080750076046416c407580522cb42048bf91f6e30e43d88bfa807301ac0158bff00522cb400990f51f2a01d45f983f503122fdc22a845917ea2fec1d181910e6e1aac0368d1917ce007472680388313004c04c81891ce901d616e801321ea3ed45fb801704460f62035c029165a43d403a8be9089a0b743ef8be700d606245f98fb508da2fda035c029165a004c87a806b02324404088812b068a1a045fc8bef09ae0b2c7728226831300a4596801d04f22fd422a809d88522fda03ac02b17fe00a459690f505ae01a404481e707ba2fcc228807280d30b5c0148b2d21ea021c21f806900e62fcc7da846308ba2fdc5fd8bf50c8a101c1cf847f032606540e68be317de2fac1b5871f03922f9a039c3f50d2d01a60148b2d002643d4168806b0e6a046477b8fed021d00ae87a82e10056022201bc029165a09041268be90fbe2f9a015d0f502c62fdc0148b2d08c22fd42328bf31f0e1cdc35587351dee3c74026846717f610fc203809905c200ac5f48069089600da034c029165a004c00e8e74805700a459690f50f6244c479b8bee805300a45f98c7b17fa44845f4806900fe020405580ad0bfa2fb45fb802b00e5011e1708308805300a45ff9137226900a60238bf700523972023c04717e631ec5fe809317da02ac0344047808e0204034c0290085011e87a804717d2448c5f680ab1f29011e04e8bfb0b0a114c63d8bfd1fae2f9487a846f17da0b7c1d24029a1ea448c5f6802901322fdc0b18bff008e3ed416f8bef0d1a0872023d12317da43d47eb8be5008e0e9416f8fbe808f2fcc117912317da098c5f3825d17d243d463d8bfd005202645fb816317fe168460f86fb0e6e004c22a8bf50f8e131438381108053448c5f6826317ce09745f481c9015608bc63d8bfd1fae2f9400990f5058a0e9421f802900ea3c5416b82d5059e2fdc5ff8bef17d644dc03484671f8a2fcc5fa8bfb07da0e8c2ac83d10e661cd438a8ef7041e0cec63985430a320bca014cc7b17fa43d48918bed058a0e9421f825d17d208bc7eb8be500522ffc0b1913708ce2fdc5f98bfb07da168c0c790c6805331ec5fe90f522462fb416283a5087e09745f4802904c62f9c1178fd717ca168460f8f2d008e3c7c0c78bfb08b206242318bf716962fe2023cbfd17d21684310804d008e2fd422e85d2858b448c5f6825d17d208bc63d8bfd1fae2f9416282e105be0b6c5ff8bef17d616840c6872b088e114c5fb821d843a2fea13fc4e1022101ce164844307da168c3c387471e3a3cb442a406988c242c2015cfd717ca004c2ac855b18fe2fea00dcbf317d200ac5f3801b17fe14948a0402b859200ac04c843f0102004c87a853f17fe11842338bf517f601341d1807304fe431c35f877b1e3e168c77b86a11e3a2ff41e78c73067601a47338b2c84ff004c87a818f17ca3f5c1098b2d215e1cd439b8ef70d5600ec1af806880370b24177846117ea119c5fd8073009a026421f808721ea006c596801d0f663e0c104c18f17c9037e1778bff08c22fd42338bfb00e60e8c02681c70056026421f801321ea08240e781d717ce2fac16382a501be0d0435f8f1f196219447ba8f1d0dba0f3c1e885f918e6132c264827f06b6430a06fc08721ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c5f682c900522cb411c800d17e6004c87a811702223da408c833b000a022c0a3869704221a940398bf107de3c240378bfd0df21a847c68be4801f00345f9801321ea045c0888f6902320cec002808b00522cb40598bf707de003c5f7834517d208f401d86a11e1207b4002808100fe169c23d8bfe801f3e14002400d800a02041ed400580522cb400990f50056006c5f9800517ee0034007846308ca2fec5ff818f17ca007c017809917f210142aa85b4803f006c5f98029165a004c87a811902560342007c00f00363dc2007c00517ee006c5f98029165a00ac0078be9047244e487a801f17de1b9c5f580330b3a1a7c78486a109c22fe40958ff48067006c1ee8bf2805f00145fb803300362fcc0078be9005600a459684e109da2fe45fd84050aaa0d9c3a38356803f003400d8bf3032a2ada006c01f17d600cc00d8bf30056003c5f482c900522cb489c802721ea003478f804d17ea1174017400d803e2fac00d8bf321ea0034017c6e701122fbc17385b0801b3cb40148b2d004e00ac89c8033001e2fa4164801b17e611745fa804d1ece3c1c11c8087003e2fac87a802f17de0e441e3833b06b20dac1058be3001a01240a8401f8066006c5f9802b001e2fa41648029165a08e489c802721ea073439587d30b3a3dd47448c7707ba2fd45ff80870bee0a0c1bd814f17dd0016019801b17e600ac0078be9059200a45968239227243d422b800501120b9c5f5801f00ea1caa00fc00500362fcc22b90f501120bb4035400580362fcc22b87a7003e2fd45ff801b17e6115c87a800500d61b9c5f585f7001e2fa40e6803300560b240148b2d0472004c34f86f31e221cfc1418359090e10942088517029206b2002c01f17ea0134002801b17e601d62ce8e58800b00cc015800f17d20b240148b2d047244e4013801321ea1eac3d4800506763934776406b97de115c87a819517f613b42a8401f97fe007c5f7801b17e630747434037805204ac596401f80362fcc22b8029165a00ac0078be9047243d43738beb1caa3a242ce806b0d3e2fc4784801f0d4242ac1ff80748067006c5f9801321ea00cc087811109d213b45fd844517ee41347ed8e588067006c5f9801321ea3da408b84ed17f61114229803717ed006e00990f5003601dc04784c502223da408b401b801e2fa400d8bf7012600ac1648029165a08e489c801321ea1a5c1f98bf9012e00cc19d8117021e137409a820917f500ce00d8bf700522cb40159139001e2fa41648239012609445ff869707d22fc4019809b1e362fd405bc45500d5026e08c801321ea13140884033801e2fa400d8bf7012600a4596802b04720b241088f090d421bec39b809722721a5c1f98bf9002643d401980070e1e0f5c5f284c5013304d40884097801e2fa400d8bf7012600ac1648029165a08e489c801321ea023c262811702220cec08c86a48127169c01b408f812611242278bf5011e2fea049c01b17ee00ac0078be9059244e405b8036811f006c5fb845900522cb404783e902ce1212047c01b17ee00ac0078be9059200a459682392272316c01bc25117fd006e1e2802b001e2fa40148b2d047243d4292801b17fe00dc6a68bea806f003c5f48029165a00ac11c852517fe0f1400d803717de01b61768fc8806f003c5f481cd088600a459683ef0056003c5f482c9047244e400990f5006e082c37d8f090d4242ac01d8007023204442628024806f003c19e8be8801f003c1748bef005f0e54015400f805600a459690f5001e2fdc7898bf5006e2fcc127802e806f003c5fb90f51f6500be0078bf721ea00bc7d78bfa805f003c5fb802b00522cb400990f5005e0fd41f98bfd04a22fe45ff803708fa063c5f28135021d00de16683a30892013489c8029165a009c00990f51e3e3c7401b83d700da31ca01bc2cd227200a45968027055e1a8487a859d0f9a2f9c86f81191e523a02017c449009a003c5fb802b227200a4596802f17fa09445ff82cd006e1a747c1859d003a1f345f3403780522cb400990f508fa06545f78281021e1a8408c803a805f00ac89c8029165a43d4044845b17fe167c32390c90e52179a007c02b05de00a459690f5001e2ff41298089005e091c5f9809301be08b4018c345011d00be0148b2d17fa101c015865104a6004c48a8219002d003e01582ef00522cb40178bf3006216742dc8bff1fca0b34324800f049e44e40148b2d0072001c00f801d0f222fc45f387350b22073c386820105460bea007c649088600a459683ef22721a84355872d0e96003a018c02f17e600ac1778029165a43d43e68be7003a091401c86a90e1a1f2c018822701be0222018c02f17e600ac17787cd17ce00a45968245003a00e4354870d0f9644ac5ff402f805644e40148b2d004e004c87a85bf181e1c745f38bfb003a0914222912917fe076c1668649045a027423e8bf91d122fd4026809b1dd900ae0148b2d17da00ac5fe8037012e2fdc0178be905ba16fc236402f80522cb411e809717ee2fb40188029165a43d404c8be703222fac34f86f31e123c44350818901120b8416f8bff17de111c0174189839a06245f68037010e11742328bf517fe3ddc1694191831202ec5f64099812e2fdc5f68037006200a459690f50131062604b8bf717da00dc018802b17fa00a459690f5045e099412f8be717d2) (ReplayFast.packedGroup 6 0x28cc17c84791d52189c2468652835b28dc5148833035a28cc75487bd0ef227d423c85090ab906de33c868a835b19e42f481ad09b239e20d6c5710bd230fc74f82eb18cd06a630a8a36832b088c0f04193a1b63df425f41918bde23b20c7cf91146500fe0f9803e831b19fc5c8418b8ad217742d54189869a277a017c02f1c2505fe06d84b482eb116c2454155a112106c0aa4167818e0c920b0c7bb180d0546304860305ce18fa0a7c2f514422abc42f850115c5012e0258f34829315c47ee4143817a050a0a3c6791c9d04ae171822b05d20db2093c29703c1048e25d83ba81b30c4c83840d581aa036409185ef21b9048e27b850512fe20544648109069a259a07cc4a1093103664be80d58a0603547a285ef0c2a267206ac50309fa2664284881708f2176c06c899f201e232c1a680d481bf3ef437440d98c4e194c3cd8e4b0d220356084896a81a313dc36240c98026198c314409f942e279404ec37b1e85026e156860880d70e5c5b0404d80d6013204bc3b5156a0ec4568409389ba4362047c5b9218101e633987590ee21952028c05100f2246a046c355069a20e2045c01501f101ee00a8efb077d01e63ee8051075e2442028c0510fb901de05f816080eb14e43644073a2162842037c609058211845de406b847e092a026c24b047a08cc5bf4049802a080201fc3c10b2d00ee14782c08073042c00b4037806e035c06c88a2806f22d406a8a0c806b36545894033810e181421140318106089a017ca9d07f62f02015c49b21d900a64598e60804b143c317401f8352154200dc28f0c11004e20c8608802310dc007c43b001b029c02f400b8cca19741a4400983f617aa003c37f106d001631b863f08c21822000c00500522cb400080af17ca049400d800b1e12001400080b317ee0034045808100fe00a4596800f06761a040088be9000e08bc17f86fd00262fac18d800905ae2ffc6bc86690a1613a45f9400980222fa40058f09001e0cec003822f0dfa2fac002800100260034340801b015e2f940458029165a009c10580090ef634fc0c58078800f00445f48029165a08f4003401b800a3e7c000400780222fa4006800f02120cec0058f09000a00040578be501662fdc0458029165a009c00387c10dfa3cac5f5801300362fbc0c68cd505aa344c2ce877b17fe190422085ff17e9006e0068109000a00040578be506d605fc5a2401380222fa40058f09001e0cec37e8beb000a000438f8be719fa41745f74011801e00141ba8000801f0004006800500522cb40078be9085a19f4008400fa1ea004c0878005000202bc0068029001e002c3968005000202bc5f280b317ee0034262808b00522cb400983ef08861f1485783d517fe2fd42ce8d0d17d60b3c091818f0731004687a8013021e002c3968005000202cc5fb800d098a01fc0148b2d085a34642ce8be7003a00445d384e917e63e7c3764011800a00a45968001085a16740598bf7015e0034262822f037a003e09f84e117e5002e002800101662fdc006808b00522cb400990f50d42002c5f4842d0cfa003c5fc84e109ae2fcc77283ef00223d34726822f007500460028001015e2f94005912d17d1003e0028029165a00040058be90d4202cc5fb8013080a00d473a400b8d4200a4596823d000f001400080af17ca02cc5fb800d011600a4596800717f213845f983ef024a00ea003c405024e00ea000c00d00022fcc2708bf900522cb40058405000e2fda005c00d00022fcc2768bfb09c22fe40148b2d17da003c5f4800501160d9c3a3800717ee11142aa8346800f2fb400280b10ed500065f6800f17d20b240148b2d0472003426280010d421cb4784801b000e024c106801107a5001e0058bf9001a131400086a10e5a006c8578bf517da003c5f482c900522cb4002808b0472316c5ff8f091e6601fc00990f517ee110c69183cf0b3a001c008820b007e0cec00b81d117d60cf45f78d7f18fa2fec306809c8017006c00086a11e121cb45f6800f17d20b240148b2d047200342628005002643d426e8bfb089e002c1e78093002202d4105813506b9006e00086a117da003c5f482c9001a13140148b2d07de0fcc5fb8bf9012613740058bfa800300a45968bed001e2fa411c80050116004c87a8001021e046401d83ef061500060148b2d17da003c5f48239001a1314002808b067600045fd84dd17f20fcc01b803a80030b240148b2d047200142278001031e2f9437c853d0072023400380250df50006002808b00522cb4013809f01262fdc1f78ff1000200e2007cbed001e43d40098031021d003e0068013001e2fcc27484f11999003e006810902322fb4002808b00fe00a4596800f0d42437c5f381cf044a08bc12d8c270075003e396800d021204645f684c500522cb40078bfb089e006c16682c717fe31b45f5401b80522cb45f6824f1e66001403f90f500362fbc005859d0fd61f34722822d04f62f9a005c44f0e5a00140458029165a009c1ea83d707de002c37c82090ef5006e227872d000a022c03f8029165a009c0ca877b01920ae2007c00d098a001403f80290026139c277807b1dca1be429e822d088616741ea400d802643d408b800f17da00340188be8801b003c5f6800d17e6004c87a811702220464002808b010200a459682390036024c5fb83ef00761a842a881748037)) (q (ReplayFast.packedGroup 6 0x3b2234ec69703e2415a34bd051066516ce2bc85b28d2b25dc30f8a64862f0c5c2cb468d918e187c47a467da0a2165c19a465b8cb62b3c30989888cb7183430c89868cab32dc5114651875e2b72323ccdf0ba119160408306844f1f8411346419856061a319c5712031180631986008c77127c31146398c32185c4c946338c1a18644e34631910a184c40e462d8bb617f61c085fd0c4707cc00b460b8a82359a2fdc593082602f40888083034a17ea113c22705ba0af2303c8d90c26253a300cb2b0c26272206cc57101b21ba22ffc5710b8517f62b98d9e8bf715d4113800a8bf336fc1ca8de88beb040477d45f39ac624c22f5c3b90826164c2f3c5751e7d179604080850381178e03280b48ba70dec358410d821a0e3a2e6c28f1f3917267f58b1083bf077c30345c780fa1eba228c15308a117160d9888e8b87391c83445bda1521eda2ddc3a91d6116d61c28387011116ce3318597097d16ae72385aa8b6315e433185ab9e7e12fa2d4c31b20fe0dba2d2c2030579165e0768016892f150424b834906ee3ae22c2c1eb20e515be1898ed90adb398c1994563877e2cc2291c05d0305142e285805d0a45155624390dd1595154e3198635011111763198bcd08ba052a2a7ce8b0405120624088dd06aa208a2a1c35113e514fe076849b19d114f60798ed88a6301fc736452583320452291c6ad097e127c228c4510309142e1de84c289e313c41a58353107113c64e7834f1045013e0278ef489bf0af416084dd814a0c2226cd07f1e41133e83d8f208997198c6ed44c9834240ba263c35313e1129e1568388891b183c30a8ace890f187430a8988890b10642964021804214b2240c35306a21ff223fc05d05810f2631083c886d7383c70085191951026e314815d08320dac04d447d851e3fa400d447b86420a5c1b6446f819e3b22236ce890a51114e02b837485ef41ec17b4451a06e061a0b1c0af02c5113e1118fac889b02f4088444b83fa2432224cb8b16f608c45ce416f920e05bc59a441d8a2e1072223cdf11aaa168c6eb40d186fe0342222c23716e5110659f86630931072e2b681ca885b18140a94245848a2e32214c29706e5109e24e8e488663199433086670baa0cc488c441b91a20d444ad44138772325a207ce870a410f9e71d87231c2d0f66288867920150f5e6f88ddf0bee360a1e9c9b71ce105b682084b91d9d05ae2ba81cf0b2905a60b4816d02d6317a0b4c00102d230421add02d06b6286a1a3c5111cf10d0e22e8fc31d0d09660e7825900860d1c03f80810f261c841a143cf87ce447a1dbce0b1c3a0f8c719424b82fe036c1254343839e09641a38043008a01fc3c9867f076e170c1a18109079e129a1dbc1cf04b20d1c021807f0f2601141e983b687ab341c1cd8dc287a70964021807f0f26073c1a38045025e17a485243d185d608921e7cd5d0cd10ede0e7890b2176080a1dac12f017a3d2c08843b18492334a1d2c3ad010e0c92164c2c902a10e8e11a87bd0ed10e8658e853b16150e7e5568a30873315ec146860486eb0a3c15f43679d062c8a1afc3ef1a450d765298a8b079629da1adc54114210d5e2bd8f3e868f010c03f8224868b3b2476c838a868300dc3f980db10690cf61c58f8109290cbe25c83be864b02cc245431f851e42b2185c05f08710c1602e8f4086030a342bd908c85f743b433185c685eb13f424b853518790bce33685390d250b8617982e10ec62812179c823105a140c41342e18a1214144f542d98a1a00aa169cec50d5d0b4679f8024859b413400b857b16c90b2e306809e859318d40a542c786f62292162c1ef002d0ae630a89fe855f246c30a891e85230a0430a824685030a04407835311dd0a061a88355106907260e483cc84ff15cc13ec5ef21e109ee549860f153109e613c88810c1e221213cc6150c1a21fa131c85904bf185442d425d85fa0bfc04442519c8a08b417590ac849b0dec618424b8e260cba123c24711d20d4c404424786aa0d44417423f815a09aa11ac4f91ce508763378fc6838706740e142138cc61a52108c57f138505d605981748133066404c420f825e3a82106c1d521ad082609790d0833f067c7784201814e44120f6c321052107ae18f905e83cf19dc6ed41db863a3fea0dece871caa10e20d6c6030c1211946a64191814633020c4c433077900be0178a9d07e60fac1f28bb4805f00bc0c483ff07ee2efa0c4cdf3080a2ec2017c02f1be9027e51b86170c32322c4fe896113ea28dc5148479031228cc31b85df0c4e19b40c88a170a76027c0de8e42832328dc3138191035a194c17782f911da17bc0fd8e411c7609d42888e56835b28a43cd879f1c961de43c781ad0ac9062651b8a2908f217a42b88c93001242041d483b911da005c5058d63142e128c8348188839b14ec84e41c98d3642620c8c1c9142e19e427a8a2913ea1424419868b0212277c51b8615069a064451741cb8ad215bc1db41a98a72427204fc09f0351063e24784ce813f072451b8a2913ea11e404f8833031e282c2898615213a28bc76681bd1681063e51484790c2a39cc6b18a2f0f7a0ea43b48c931465027e2628a29036a0d3c1aa856313be23b43b98e4b1e861da404f8377031d072651484fd13e906b676681b51f4506a650b81a9145e28dc33c81ad0a221a2c0deca290bb617bc2f488ed13ea) (ReplayFast.packedGroup 6 0xa36146847e8d6f08140e886b68e971d2c301490d80ba1bac23f86cf03060a347e0490b83a209aa483c087082e23a40ef48ed852e0012474c41708b610da45ec605052e005a3efc47b1a39147614b8604828b051428e46919baa169c6a945538c2a187404d896280770a3c662803b1f023e2c34e8552879b1a443ef83cc8f930a3c3e9447d8c2a18744b1409b8832006c23e8663013518d614787c90c6a1f4a457c321024d0e76135839d069122962bb906890b70ddc85347f38c2a1fca37ac2b91462185c4fd41278af6049a1afc23906bd06562bc8194868307c41a045fb877217ea221c85b1fcd0d7e221835e839b19bc0e64553814a364a15cc61b0571089e14783891672154c00242218442089a2f3c6690bce12fa0aec15d0de9228e10b8126846331141188b768dfb03f409f446982161bf2210c3df084211a244fc28b0b85065618e8194912f03ac37e462f8c5e042c07b488f834e33b234ac88f0d29195632a8a0c911f186430b8968910b185c30c898e8043106459f801b02a2119c042802080df0a3c0374881947e28e41e5889890ff04fc3f8c199022d1f8620c87f1167d137e57c8ae907962ad2110c7e10442137a438c223032a217e6438105078d1c360fa90528c6318c4306870c8e6b04c476c46ed8e6a1bb242dc1f11fe508c66228b8704622e6242ac7f31073185c56b481d903a2b4430f89a2903b186430b898a855f20741578948906f2b7c30d8b26855f185c15748338c321854469467d866607d433e481d8c360aba3a3c7c70e8d1b6623a86d8903719bc3368b0690330ef480d48178626071240ac47908ea22ba000cc01189600023f9cb1d0c362b62006cf41001a017c79784368fe305443d3845b06151d2e23381508707185430e89c886f31d2c30a861d12f503261c180c906f11d2e4bc8619154d1d1e58e8619137109de3a3874a82ab10648498154819309dc0a080c88fbf14cc31084408fbb41ec24a81a506dd0a6e14d87d386da2ce41c847cd99d633fc1fd8b688f973f8c266411d823a2d1c0928c56823b047c08e8b5e8f8f187430a89be8f8b06640c947478e8e185440c47c199ba0e6c6ce47b586fe0dec51d47b38bca3af23d8cf630875001e1c580068d3b021c79c41f18d3a07c2031c063211d1ebe73e8af68f5716842cf8d4a8f5317b474f47a780fe020431f47a3805e099c1db47998f320fac2028bc68f332f641f98e18879f446c2038c4717850ede1db8fef0f32381c1f58df8876f0f3c1db479d9552187c4c143cf879e380c1f68df48f330fdc1f28e168f2f02cc18347959636183458e479384d221923c8cbaf1bce0fbc6ea478fa2260af2364c37b06fe28f2266c2750d9209c214cc6090532180a0f8c4cd03e11e261df843c8f0f1854424426384c6185c30d88808efb186c30a8a648c8b378c5d583ef1ba10c5e043864483e307c482881c483e30c5c0f8867c8edb13f44204007800e1db23bdc08300fa0c1a3b7d07b1f960dba18bc339062e30ba3b6c549109e37a218bc333062e0ce23b5cccf19ce19246704763855a270a3b0d0390a551d663ac86190c2e18544c847598eb2271430f8adc8eb3186c30e89968e9720743a3c6190c3a22023a2cc770f1519463288af48e6f1cdc1ee472d826213ca11bc71f046e1cb238fc71f0e8a0ffc2028daa8e8b2e741fb8b968e3f1c7c5cf473d91020ecc43147278a322f3a1fec73d0e4e10241fe840317691c168358c7919021c123a1c5770e8105be0b78b428e831e5400b473d8e4e1cf41ff83f717ad1cf65dd84051c0d1cde0428f008e6b183c30689488e671ccc2398479123d1cce4a2847512311cc65cf8dbd07de36c2393c7270e620fe41fd8bdc8e632f4c2008e328e5f3a1c39185208e5b1cb45c583ff1ab11cb620283f7170907a630a885680d301a40f44005800a1812395cbb919862f0a14cc2e705311ca615686048e4f382c7018407176d09161228c4316fa08e469242459a8e0914688472196fa34dc1f78d308e3f43bc6de45f3928217cc49347158e2a2e2c1f58b868e2b0fcc2028d5e8e271c4c11b823d173d1c4e5c6824f1a8d1c3e5c68d6107de35b2386c8850c32206a385cf0d18351c1e1278249047a342a382cc7918dd1c0e1dc8482806b3654582854100691c060438f26838b071419a46ff8dfe2aec55984f715851bfe37f8dc709f22c0a37fcae715dd1bf61e08ed48d9706ec5c7450f8a1e1b2a264cd1d0992005a37dd1111c8e43b237cc321051601de1b98b3900ed1bde7288efa8deb12744f78cec8ddf07f434b46ed928e18544a746eb8d6a058c23f46e588e627fa36ec2c11e2e0b0a36dc199021d13260ab84c906790d0677482e306c100de1a0803710c51b6623c8ad68daf259c30c8a588da718644b646c985ba08b202bc0570111147e7c9851e889f391c1458c34852b021c14a43b18af2113a00ec01d0761070e05881c280df01bc302415589420552360d0630d2d09ee13d86150c1a2a4235fcf550fe206d445f451f8a3e227a2ddc74f0b75132e32f84ca80b7016c87c42a185860b0417e82a08d7b380c6d686491c191aae33484b907751aa62508ce88d4f414467444cda0a21a9a1e2c3c509991a9e85d80151de51a960d28d0e8d47183448e46a18c1a2c9234fc0bd027d06860d08f0e8b933c642e4404b8bee012a2b6c3150ada))) (q (q (ReplayFast.packedGroup 6 0x20b217ac80706a6239a148c0330521022e0458031806241bc32b4031869200c422642d38f62120a148c57f05210ae630a861d11b1092e40087e904961fda119c2330e0e11145b74233848608cc1248b80844f0c6c1be85c1070a0ae411382ff08a5002e33d821f201a17b477e800b031a1744270909702210ae60ab82ac82f305e415f4283863a1d82131cf531d9e413410b87db069211fc0d2815320ba3d7c436425f843e41fc83681e98cf6198c3338584806700cc0f481f10afe096e1a98c8a849b41fc4478640806715fc019827903d307a40f8824d04b60b3424386150572097c1a989f684bf097c33683b30a0e186c1a989ff036a098c51182d30ca9098e25085530932279c29985d284b7096c0f4424d83d200cc0f8825b059a123c30a83630ad215fc42b883510f6177439e866d0a0612bc13b82630f6e0a0c43a84a101361264126884a8507124c14142cd82160b3212dc21f201a17b42bb908709aa22920f4c1e905ae096a141c917196e0ca43a987810b11096e01981f104b612ac30a828305730d4c515428386a627dc1418a1884bf0d4c51a425b8afe123c30a84a910ae1cf443d871510d507a616b81f1091a097c0f482b903d207c42b181f10066137c0f486150a120d4c0da8a23143242fc61d904883d307c401984df0a92213c0f4825b0c2a21ea12dc5dd0ad200cc0f885830c2a20d4435867b079613f417a830d06520f7c24b8d3304b638822c1c61510e9158e1a986151455137e24784ab86a6185451a448f8c2a220a246c03303e20d8c243c353082b185450643638c2a218a12fc03303e20d8c12f42b986a618544fb425f8c36097c1a982b887073b445154363893a41fc314435990f2289a16bc5ed0aee4242141c3b30e2906e623c81cc831716f410e417f8de63ac2019c1090c2a137c0bf81f100660ecc5668abd158a27dc2b4867309ee160c2c384ab012f1dd43db85d48067025c0dc84df02fe0ea40198af115d22ad427e818b0ee614ec84c855d1e0622d20dcc03302fe18541ac83b3090d05fe0848615082a137c0f8817f158a2c145908a2b092219cc75985690bba0b5a0bfc1f10066105426f838302fe082c27a82830ad217744fb8abd03721234186830f06562a6c2e6869882ff07c40198415012e137c1c1817f050506e62488673122d05fe2b4860f0cda05fc4fb8abd092213dc2b1417f8ad2140c38a8a19161e0d8c2c487830eaa3f540bf84b5091e2bfc45d80cf083212640dc9003208d0d8e38a8b0f0a0619b42b4832906c6245c04d8afe8e2b140c33683cb0e1f14ec6b343638a0619b42b484af065a0ca43ad84b5122e0c043a6848f15fe2c3c6f08aa10e2e0d8c3144283959a2c3414185030de71d343a78e4b0eea175629d8fd11e850e0e084861503e218743e3847d090e0e0c4d685030ad2177424886730ac73ac416bc7530eaa1e0416b44df8cf6087c807844f8bda040466f9018882310444e14415812e00cc20a844f0c2a2bc40848af9156a17742bf84df15d2062c27e853b0e721dcc205909908d6158c45a418b95f219b43b88e4b156a137c574818b013a3d0c31087af10b62a7a227c61506b1105601986150bda403c10f867b0c1e2bec208c57720310d6630e89a285af162419486c2812f00cc16b8615012d0cee2398d6285af15fc3f986150c362aac0198ad10a0615fc56d81f105720b5c41b85dd095e1d6c180810915a90c0628184910a763b6a16bc67b043e403c2f6857715aa1754337853b21e50a0e5668b0d1d662be2105c5db168101b63d38c6a806700cc22788a30fb20c04084842501ce01b4117833b0a2619ec2d583df058a41340e3821706920414097826b04ba3d7c21f83590df20a2c28b8431082a0b0410086370afe183c30a848d04162c3c5918b2b1d7e1c3c38a82d718121bcc788873f050610446c58b9307de361a387c70f05ae30243798f110e7e0a0c2088d8c8fb315fc019844f06022b6a3c7c7db0f1d0c060738f3f058a4134180444f8066144c25f85ab078f07bc10b844f078d1d860f78300834712741ab812789322cfc00986290b8e068c6ab40338ec201b42bf87e1128e144c33d85ab209a085c1a481051dc604bc09384431d5e07540e884b9071e3e240198010824f09ac7fc8f5f0fb2049c804494780da1d843f081090a2619ec25f85ab091e199c10b834906ee185430e87c7090e00d44d684fd1d711f86451857f128e1f844e1420b8c6e2b2439087150f320b5c10586f31e220a0c68d840516e11f861ab87e0928f144c35648a38a2640323b0c57f0eb1190624e876080db01b42bf821181e2144c6b285ab0a1607bc145902880db15fc3ac861d0c2a183c0f88211200a35944e5806d01e21f7c35b8385082e10cc320485f8cb2422a036c49f0cc6081472f86b703a2321c20b860520ba01b21e3c21710be30d2108c5131aca16ac3318667042e30d40828c87078e228c108477f938e26f43b489aa83bf105c0ef4657817a41ca06fc1f101bd12be3bf874f095e12d432b8c4e84e3363c04f421b84e209d410d83071cca43f214ac2951d79250648a83b3125524ee0d985649273126c0ed82d08e230c4c1998ed90e1a205a33ec3130cf91b2e07886ca87330e6400b4659810e0bb46ed44ab8e9e1c443bf85890cb20cac25587a0923f005418e821720e5247602e8d7b0d9d) (ReplayFast.packedGroup 6 0x42421583790aa60d442de830114690de649a892b129a0bc62818300842700cc1ad4035824e025c01b867b0066144c181835b068e084c08480350a920de42de835109fa0bc46df4379926a253427e83cb1c361cbc2c4435b9cb628c2093c097024e0d6a1a3c5e9068e10421adc6190835063e7a38a24824f00dc084835b031e11e404b8411085618641d083cf06a2257c09383788857140c27e85871241104633d85e90bae41e472f863286b7063c23c8097060600dc33d85130d1617a408482130a9218641d084fd079e0d4417c835b1b7d0f3e46a83c98a7609c21d0c95706a223321bcc9a504e1084e24e904d0bcd06be6d78a06831f00cc04b818e8347284c1a8892e831f20cc30c8ed2812f00dc33d81a307b217bc0d7901d0d1613d404b818f13021864562418f831e2c844df8b050cde2bc4109803506f2184c59143798da20de41dd42138796359c1d486130da22c8a0c7c18f0c3226ea0c7c66d110a405430c89a7133626f41e586d106f20ea430589ae812f19ec0d185ef0d1613d401b901d035e0f640c78213156a2b344fb8abd0faa26243eb84910cde187c04b844d0e9e034c06e832b1d62072e0e587a0842700dc0d185ef203a063c33d868b09ea06bc1ec82130c322612109c6270cb61864368897f12fa0ea40c5418f806e068c1ec85ef035e0f7c33d868b203a063c27a821315f22c3430080970b761b42109c4f504260e8418089ad0c3e184c56a8379161d0c06336853b046a0c043de875d0d261ddc7e843a193420de440e42138a9200d410989ad0c262c3c1c081010c45084e27a82130aba1ddc3ae830120922baa109c3cb1c4211ac09b83ce831f19ec0d185ef0d1613d401b901d035e0f6430686170c3211e410983a1024f19bc29d855d04e21ddc30086390eba15cc0c78126874326344d583798ae60e0409384a50c4509c62ae869b1d51084e306861908f226942ae87750ee61d3c7258ea90efe26cc4cf87510da1068e01b8109006e068c3a385550066086c138821306f22c9c58583a115ea08d462483838f7a1d743bb85d486f300cc30c899d13820e8c4d44359846a1ef2109c5ed201a087c10981db026e3132138c033043609c45188b0b07422bd458a8aff0cde025c226823513861d9419587bd0a361b0c10e840d079109c6019821b0cf611e413885ed043e1042138c619138226a44d8881b039a189c1cb80748437140c6d441a38e8e00dc2aa821b0346270a10dc549006e144c451803304362c9c58583a1079613f41ef8e1a8347144c35681a31ad1086e23c8033043613f430c89a8843700dc289867b0066086c18d86190b5626a44d88217092d086e1bc861913520dec0e6420d912e3ab201bc03704e1018e2c58f50806f17442f78fe3006e042c1e090ea806f00dc2e880630cf617bc76340638cf617bc34586071ea208341dc812300c6086a194ca1306a621a20f5c85906a627ea01bc67b0ba200dc2f485710d16175c0d7907920fa397c2718584835f19ec2f485d70ae207ac31140378ba200dc17a83590bde2d041c18627035e143419480ff0bbe17f431b8c850c3210aa0d7c03705ea17442f78b410a2a0e0c1ac862705ea17bc0df86070ae60f7c31b83290bbe342471183cb10ce06bc45b4329898e214201bc03704e30a0430c8270861b1204170850306a212ba138c32909a90936246830c806f17442f78b41037e093428680ff006e09c42fe81b50c6109c6631862d0c6e18c4632835304e117f62f785fc849b17442f78b41049a145201bc42b0c3200da126c6070ae609344ca83b90019181e2f78b410b06164a2e8c0330ba1174e512835310ed174613b835312ba186451845cd8a0a140c42945c38a1a18ba2c4c6070c32183446b45838cf612dc83345638cfe195a26ac7f506a6231219bc313066e3b6401881f50dd10a4626a829089bf03c425544d586a213521b1c36306a20d5441244d586aa20aa1b1c7ff06a6237a148c80506a62392019c363052215bc0194453826217c4345444d8d320e5c36340338522042426a8033089a160c229444d89be158c22686150b7a162422245bd86a228622c4c6f31bb9158e2b184de8b0f0d4450044df8066137c2c38615128205fc49a458789ee140c48744df8066137a2c1c6150aff0d4451545638c2a154e1a88a0c89bf185449544d5852219ec019857f0a261a2c2f889390cf60d8c14885130afe00cc255868b0be20e142d880f1095b170c33d831d04461be442f83488957144c33d868b0be216c41c28d3d0986199c24f81051c8e088c1de83490cb20e3c44f84ad0d960c242594291852212ac3888362895f0d4c40044ab852219f41b1449386aa20c2247c8e306a6200a246c351206511f61aa8828871b202c1a988ea86c70d8c0848363071a1cd41b1838d08fa123401983030afe14f476e83130cf6040437480df1db23b3c1a48e7f0cc6041467c8cf70cb21c4c1c78d490c12183c37f448d8afe121c01985f0890f19ec39a868a88fb00cc15c438d80660e32178c2f905e2258a229c615128911361a8884c871b0e3415c444586a227da1c6c35108f90e16289849d0d5a076c79f433786260df4045833700920446839838d010604421bec3130dd23b640748fbd20e50d8e01982b90afe0d5413b432986aa0d44408430da0660d4c40184fd0ff90bd617a835506a2)) (q (ReplayFast.packedGroup 6 0xe3c145904e8247018c01a80370246062e069904e82e30e6c38f4123806e19ec01a800b0b22088482c40798c4e062a031c0370cf6018c2b88c93203e160c28a406380160bd4140867b06f200dc1a380630d1613d429d87690f7a1de46a283630bf61452031c00b068e0a0433d8035006e00a40c6806300f21644110904d0b0901e60698689216900de01b800b006601e201bc029001600d4019818f048e068c01b84df035e05c409183af067505c6248818f006e0d6c23c84fd048e017429d8d630aba0ea43ba8b310e9e0b4c25881bb019e2e3a091c91b06a227ea014c123006a00a40058171021b1a0418e908103ee17a4110902306920a2c142810c82e300d40148123063a07dc00a81cb0cfe088c0ca817120e5072e091831d006a00a40fb8575001619ec11090230b0a05c61a4828b050a422a0b4c169191a05a43f28c508247413c09140db81b6401a091c171005219ec2f485ff0d1615c4091851482e3002c1a382f5050200a40b8830d031a002c0dec281006a002c2408479068e09c4299853905221284294810b1d122d243449082831b0bd4186848108f20f241bc417180160d1c140848105ea11e42e18379049a0f220aec571024741343a040dd9156205446040db8e560fbc1fd8df681a715d40fb85988053002c019802900f3042412340759d161e3a014c0330016063c1ad803708f2068c27e867b0052091c03a8385035e14ec337849100f101d6019800b031e0d6c01b8479034613f403a81af1e3219bc57e80798aba0d943bb40758066002c33d8029048e00d428984ab0b6212b2014c24703460d6c0c785f10d16144c105402180ea1aba005c035001600840fd85ef02163bea010c02100160424019839f0c2e07aa010c035001600840848681006600a402e891d207a3af43c440298ba636cc2e680ff114200a409140759d8a21ca014c6bf037e174c1cf807918aa00a42f6845d18c60c943258c5e80530e7c43e86270cda319403a802910dd01e6321864f0c9a319462f8c6308b617b43d3848a80431a0424d850d1d5a042c08482cd04c603da005c035004207ec00585ef0be90086010803300f205c40108ad30066008442a80790042034c2f6900d09ea0572069c53b0066008406e80d300f2036c5638ab109ee09c2069c079004200cc0698171963a2c2c5658add0ca20cec57a40d380f2008401980d30bda403427a8ad3006621540aec66f006614ec06e81cd0aba0ddc3bb8f91031a1d741e28a4681bb1b6423b8aa881a721541058ad280f3008400588a30a2600cc6b4807915a62c2a03cc48300f22c745658b27162a13f4109407980f220e430b84fd155101e62a485c900f238c436c8ac680f315242e48ea91c621ef436c8779155235145604021801600d4019802101a62c745858acb042201e412d8af481a7008401a800b0066084403c80d316022b9455c8b070a0611e413885330b921834584849908321104331904708b60542069c0350042002c108807900ba06f401980d315822bb458c84f90922177c31383cb01ba2a8c11386371c3e1a2471140dd879619bc81d87b90eba1342069c0350042002c1088079084a00cc33780db13e61f443e78ac71562189c3b484f7092211340c587b701a6037419581ca81b714ec0198035043611e413880db044e1a8206dc4790a7609c40e6837b15490086019800b02ba01e4010825e80f319ec10f844e804300cc01a80210f2a082c3068b08804300845808ae5142622e455c8b070a06036c23c817104e2050429984850b9100861058a25158222fc5768b1901b613e424885df0c4e0f2c25887530e9a1e1403c8c070b92159c010420b84162ac4606844c841714ec23c821b04e22bcc4618cb51459057633d8033006a002c4518513041616ac18e8217078e0a0c0f783df097e0d2425e87db0c6e083c08282bd05823d7c21984350df20eac299815d0cf60d241bb88a30066206c34987bf0e4a0a8416b82ab15822c643138798855700cc27e82aa854300cc58082a111710b5e33d834906ee228c019881b0d261efc39287b90eba134c16b8ac107962c6216bc67b06920ddc01981b9055722b4150c1b30739097e58e8b0b15ea2b2c12dc2f1164d05765858acb164e0aac594412384b609e2005c0350016057433d85ef1d6a0e84345812309b1002e019825f0ba60e7c0f584770066174c1948383073e14ec0e6827106ee002a12fc033006a05742e9832907060e7c02e81bd0cf614ec12f887d0542189c6d984910d1d097e01985d306520e0c33d821f0bda097c694849710dd0a860ae891f1ea600cc43e80330652174c29d839f006a057402e82d704e206ac235818709762cc20aec3cf071a00d4241800903f619ec2f7827f123e1a2c31b8cfb0a2a0bfc0308017054216a40ae85b50a9210821e7c035071a0e8633d85ef1d6a1a2c1dc8514871b00cc2e983290d7e0e0c16bc033065219bc2e9853b073e1ac42af83770ee6392c3b4800b90fa0b5c005438389fa13fc4294379891e0d4423e4347871a0d4424943018ae60012155c66f1f9a1eec2b5423587c2386a04ec2350f7a0272109d0490ebe0e0a093c2fb0c7643b204bc2ab1aed00d604b8035024e111448a4127812e00d409383510c32254a093c619119100de2a18910806b025c09380350afe251201ac127006e025c01a8213068e) (ReplayFast.packedGroup 6 0x3b9c0e78d2d04b201fc0438e79013616fc01c848b0c8a23c41a08202805b011c08d802d049e092412a80551b8234942c88ee71dd2073c696820300fe021c6d085bf068228e42458730808f0b7426e80470605046e08d80431e7a3f64432411b973e090c5be8ee9072a2eaa02ac02d049e092412a80551a4a370469685bf023600e202acd190d760b7469d85bf075a015401c418f8ff2063a0fac00b14d60d2c1a68a0503e2248a0e1cd6f1c76169c70b419f9ae2168c70c41858c4e18944a541779fbe054a0acc5170845053e72880fc81c702f40fa40c182d60f4205fc159094a18a2029c34b11c100ce0838ed6800f00cc00386cf0a4602fc7ef80070d9e148c05f80c10d6a0b6c00385230d9e02fc77d8053030a056c89e8527208e17bc1d640c38016343a029c0070d9e148c05f80530d063bea060c0170516067a029c0070d9e148c05f8fde8067001c3678523017e3f7c23f400780a6032c02980c1030a15cc82080070d061b42003c0c100a615cc0c2904101c640f40e1821b03f60acc38d8177018618a40758015173610bc2c88e970cf219ec33b8685029e0944003878b0e3200ca10dc05304fe24320c2cfdf051a005a060c05d030a0314060405380a6087c110821b0dd50886841805300ba038c842421f80ba07ec2f7908121061b740718f48843701742c88fdf1aea0c12029d03d00a6070e82380b10435014e060903d00a6108a060d0831fbe17bc3754053a07a01740ac84a5206a06146dd81c3033a030433c8b3100a619a42c786b4843b155c741421b8916411a00dcb9b003506c61478300832b06c40ca42159012002c1a788fe8427002c41e834d1005084631b82eb1c8a0012024c315009108366b68dbd04722f4a105c53b16ba08720fbc34b106907d625d80fa83d7185441a41cb842a07643e941bd89f613dc41641bb8a2e1522082c30f0622236a01cc13d007206f40e5800b09e20d2c1a888f314a6185452a83d90132041452b800903750416313861714aa293408285eb149d072e0de800b06960d4447985ef039506f60de861513e506f600589cf069a237430c895304fe0b2a01cc00b007204f40de81cb8c2a29520dec6ef001600e436b41bb8c32259a01cc34d027a00e40f886190dde232201cc34d03e200e20d7c0f320ea34f204dc677203d006e2b9809b051e0e2400d8f8b1f0244342e08b390c6a3924452413d801604f452c41a388da13ca037c57317360a3c12b806f002644520cac5050041063624d850d0cf2058e25f8737028504f609e834b13ed04f60f8891500160d3452c40db80163f6204cc09913da002c1a58a508133002c0f8890f069a2942045c40f1d7500d601a800b0a26127c24d900d1e7a21fa02ac7211a5e10141f58b76806b06fc04c81950bda126c24e8055098604f481e8035098239ec24080db05220de429a82f480ab02642f6818d0cce12dc02a808b0606058c3c6836d0a15015604c818d1c8e0ef402a80350132127c24d849d0cce198c81e81a280ab17b40e884b300a9068e2f686eb034616e40eb860508a1068e0f381e105ce44740864195893640f41ed418f903e0d343fb40999cf2127c24d8098831b197c24d86630bd2406424f8e5f21a5062e0e9816682bb238c1a588f8827722241a5888682473694091825304823502091cb9504762e0a088cf4b022904360a9829c82170ff472c87048213074410281f119ed0416248853b09ee1a3a080c49b07a5037e18f828f1f163e0417687c881b3139c2778e8a819b020c03e83088117021c7c74063880e0fb45d240498fa60b7c1b040399222185448a40379a2a0dba01ad03d1d7900ce1a788f28063061c0c28197219d00a62338fba801f0054102400b8052003c00580d9001e0424007800b062600a40f88063006207d43a186ed06aa09e2018c033001607c4014800f062600d429f886100c601241818fbd19be138c022895900621c4c281850710ed00c64698619129100a60058029001e1ba40fc80388053003c340800b06261ba4014868b0216138c0ea82ad0af900a600581f10be1004630289c2801f00a40058313002200d400786e3217215c418981f91d1a21c2008c00b062600a401a8563001e088c2cb86c1102d003e018800b0ade002c0f88303006200d4072802919be03cc0678edd0cfe0c4c0198487006e022c1a4810502620ed473582330e2633dc1df86591cfe0e3c6a48011001e08dc3ce408b81be002a018c00b00621ba40148ed90cfe07c4386837c8063002c01a88170052002c18985630446165a014c00b03e200a476e86e906263b64074867b022100a6014800b006a07c433d80310626022c0728e510dd1003e0078482806319ec18981f10a7a3b6401881f90dd1018e374800a806f24bc49f844d124900d676c800a8053002c014867b03e2114c76c4029862607c433d83371db203b408886e88017018c01a8037001642040ae800b00c61a0434585110051002e0318037006a002c066810d209d033601b85e90053002c17a802900c600dc106830d0379018e01b81010cfe018c01a8029192617a480f8513077615c402e813b210603348344101806a00dc0809081209e018a080c0630cf6002c0918035006e00a40808063006a062c01b41018b161644080818d05be0c24082838f0d96171c18d8dd91955063615e82e5020a)))) (q (q (q (ReplayFast.packedGroup 6 0x4f6068813d1006026c405803901ea20041d18806808f201c07a8801100613dc306880d007211e41d1880b008e022a09ec807007203d44008503013604f20c6c6170c321ffc00387f4827b00e423c8679101609c42998539100a12840d140f581ea201c09e803901a205ec40585710bd2425430b87fe82f711e41e4414f88d2063209ec039100e13f407ac80305b203ce3ff861701a303240f588ee8193002c48282130192242406889490ada0ae2068c0c912123b0476480e501a203d2064c0d120c2033c07280f31256032407ac14f0d2d032609e89450a06034444a81b3001624144a483b3096a0abc376874d0eae1c5c37080c91dbe24f2068c00b120a034407a8335069e199c6b2880e81a3002c48281c5101e03bc09e89451256140c0bd81ab003a1444068893482f706040c38f6502f6144436a4213869e203a060c00b2089023e04780c0840704dc02241f7801640420f5c00b1d3500fe00a803e838b0d3c0058904837b28ac0de8615144a183404f827f036906f6515861912b506d60c8800b032b23f41a588e68323002c1a6835113b1063e3f98854830b1f6c16041458c4a082a023c621041500ae41a8145008e06142868835005606420c2c185106a208c23c882c830b20a441a81eb105e0614416818f1061064630a882e831f40cc1e441458c2e2092023c047104a185c41a4047831e0b8402381eb105d011e41188350322011c00d8194808f06444138835104206d400387ed105a11e40a28047105505160a2853908e106d641a81958c3220420c8c2cb1069063e4138829037a409c416883503d620bc411847904e220c40c2c83510460614412882d08e640cc414820b0c421894045809e830b15c42f48823105242542c98827075220b4154883482e7188c2cd40998716026451f806282e317cc489415586aa4112071c13101c5046e6c882bc80d3002c08d8069202227641aa81f111f901a608d806902aa05c40f883550429055608d800b06a60d5430a80d7920a07c44f0408d80160d5447b40698016035c08d8069000e1b041a989510c322782034c11b00d2002c1a9835513a207c447a4069823606d406b811b001602341a9835502aa05f40db84f502e601a20bec9d503e223e20b9d04b0eea1d3c0b941558016055436089d482e7002c0b989d303e223da0b9c00b075e12d406784ce811b035c0b9811a80d3002c034808c82e713fc29d866f0d62002c1a9837b0c3e184436089cd12a22e6c04f40d78236002c06b835302e6274430b89e082e7046c1aa80d7001607c4225868c81af06fc08d800b02e606d41a9817d13a603fc44d80d718c6065422689d713aa22cc4e789e108f2193462f832518a905f637b8319038905ce08d800b082642542ba85730b2e0d4c04f860d13c105c6005835313b5055628681b68237002c08d88431092002c30c860d1026211c225827f0175046e0058786811b002c04688f2817f084c0f888288177002c0c7406983e213c2031c79100c6373c1fa8ba880ab07dc424404f8a4e3922024c3591ff9011e02387bd079a002c40f4047894212642998629028220b420c8779008e012423582e10ab9012605f8155055a005c1498012808f1de436f882d0a3e1fb42b0804f02e500ce0058a6c803b418400ccfa50092011c478803304122eac6718125003203bc02a8864803300cc024804711e200641048baa803300cc00c8fa510c900667d28033005a012402388f11a9e0c9c671801d186e033418182b705461f9c00c401d9e9e3fe469582a300d2007202ac0cd1e01011e019802d008e3d6c019802d00aa0e5c7d28cc9047a2da202acd4f047a2eaa024c03306c23a347648d1f03a23f02023c7131d4a2192019c02d1fb20e2c02a8e8d009200cc021871280670e2c02a83151d9202ec0728fd91f5604b40d28d0f1d1a0cfc01984a119d2332c17682e50092011c08d8dc2808f332c17680bb07160154764812d008e0e2c02a83151d9202ec0728fd91f5604b40d28d0f067e00cc2508ce919960bb4172811b8e5206147cb40bb871601547e58ec8809302ec024406191d60d2c480405580aa3f64021405582e2015466582df05ca05f415e820300c2001c298406199960b7c0be838b05ca01540418171057a080c15f82ed215a026c01687131fb21a740308191092a0c8c74c811b1d3600e40c287331c6905f61c58ccb05ca0b7c016871300aa05c40be8fd903fe086c60d84c900bd05f60be81ff0e16086a0bec2bf02fa14c20b8c02d19960b7c389904500aa0b940418fd90d3a343c0a3821f057a16942c88039091605c43e6421f999600b416f8713208a0b94176869f0e5201541c58fd903fe054c10d805f1835046e0d5802d19960b7c38988db0ce20bb4172838b06ee239c39486b102a614cc29c8dd911c901566658083002a393400a802d19960b7c38982ed05ca046c1a587f9043e1ca474d80551205087e10f8cca823700b466582df0e260bb417287f70236087e00a82df05da0b94041838b0a621ca419e815302f60afa08dc0150e5223bc04f80558c4a0f52023c39b1a0d00b601682e9199500b602a869700aa011c01682e30236360415e821a82370154023802d05c623c410f811b1eca0af460d821a843f0b8c821421b918a0d2c463411b808e0894114807f010e39e42df803909160e543984055805a) (ReplayFast.packedGroup 6 0x61a113c5dd007107660ec82268593127402442bf9eca39a47b7410b821600e207cc0f900910a2617e8289058a0af215cc52900910ace67680488563281c0f88924855f0ebc01c42ab8f5a389212dc4f90071095e239803884ab0d2c421425196a214645d9402f805e00e2120cd9b0736336a0e1c01d00360d3c47e400d8df600320c6c16b04a1055e33490511f02062a079c01d11e10326079802a809303240c68a230072070c5078049143e055c0de40498092063412a809b14390126120818d0386283c01c800b13ae144c0de80491405070e0c68255143a09041ec81c2848306341204255831a091c0f886151445091e30a8282831b063430a8254831b0d2c0058a83150e063430c896f000e185c52f42438bbe00e20dcc475007106360648257048606e4064800b003a035c123834b114e290447d883f031a29d41ec825a848f032406b801d048606e444e89e311ca00ac0c682b2848703240de834b00162a020dcc0c9048e090c0dc824706960aba0dcc24701920ac4511837f055600ac01c81b90567283c1ec861514390ac61a582478016091c542860d150d096e30a8a82848f2a1c00e88fb0c2a2a0c123825a855f03240e142ab81ae03260f882ab003a185406442ab855e07c415542af8dde07c400e88cf0c320322155c01d126d070e00e88e4802715ec00a82970642070c0098f7885530fdc01c42a187e600e214ec3ff00710a4e2028038851b0fec01c4283803a0342140c3ef007109e6203803884c70fd401c4259876600e20e0c0af0381076631581d8844f2c943128b2683b3189c59440e58d4a347a03bc3151d9242e407285790d5201da023c047037906b674381ad0aee0f7a0e2c0591dc2060a0e1c3210851068e399803882db05b40e141a18d3e1bf20cfc7a30071066e62982f281830074060406380c600e205fc0bf088d06460cd8fd2831f1f041ca839719a105b60cf85a10b3e357a0aac5310bca36d40e08037070e0dba080c15503e2040450a4155803a24c2080c00b069629ea05fc7ab0d2102ee79f85750b2605b42ca40b78f4e18dc29b845b016e0b2204ec22d1c8a076466c40699dce43da023c03913d21b9200fc69d003d00761a68039008e002c5468069017606bc023822f001602742888a730a06007204ec047001629fc03480bb035e011c0058a73089a02740678ec9149502ee117804700160712034c351008e002c4f0404782aa17840058351008e01a428981af013606444ee81570c4e0be423c89d50c1a194c33c809f0f3615cc725810120762732034c355052611e40aa80690bd2011c1a8822f001602ec42286c1037e1fbc0ab81b3017e19e416c849b008a120c85981a0808f0d440aa800b031e01a414985e908f2011c1aa884504e2055c2998539017e0bdc12c4047808e0a820c7c1550016063c11381a30a06098a0d1c155044e13d404d818f0bc2002c0fa8a6f08f213f417c862714ce194c33c879b1c96394c7548db70a6614e40d18a68844f063c1a885e1001609e4113861714b5089e1a885e104f2120c0aa822f0016185c5308479044e0ea43598694844f002c1138d6314b9089e0058511028e006470185910671063e1a885e1001606444e9850304f2185c4e841558bc20d44113828d04f2063c1a88155051a089c1418511050105560aa828d86aa002c30a8842844f0d44117800b09ea0a3403482270be20a4c284802b017e0a74150c50310750a762d990511ced0a4e005835510810a36146815586a20552146c00b051a140c148c61514d90a36005828484f3002c13c828d0a220a14140c22f001611e414080191d920d1430a895505f2378c1d28da082ab002c0aa428d84f2002c1468155835e0552146c00b05060a1630a8a8885070a04005861514f229b404e844d08de2912140c00b02a909e6117800b04f2144404d801d037a277423c862705f2186432989510f3e001c3bc893b113509e6117800b04f2023e33b85e921a615c43198ee7011e021c2e74279801609e44ea86ef0da509e613c800b13ba1bbc30c897284f3002c0ab81bd04c71bbc30c897084bf14e42a08a7680ef0c54746807703a21d0212cc34d001609645418615150d096e30c896e84b30d34005835113ae2a1c00586190dde25ba12bca2304ab002c3b342538be2051a127c4d70b19093615382b11a2d092e0578f9a836318dc79182ed03621c02124c2e51f91091e0fd806e84870d2c0de424181ae00aa0efca0903e2249a0a7c08703bd035e1a78353029e002c46d811900d217bc06b81558c2a276a0a7c22f001604640aa405d80ba0b4c59840eba0363b0c756849b0cf203ac00b8ecf0fb611fc1de90d3029d08f62a782bc84773db41614239a22e054a11bc07f1ee5089e01c85010ed9088630b861b1525087e2508e4880bf0af402f4215894640fa109c3df0f1507f67098e350b4e35b20dcc4fd0371078e0058a66801b0ee4218800c8053337c01441c581a20d541a6884883432d9c11e8cc68287126c0a1418d8a7619bc1bd81b30d6205ee27e803882af13f40bd413d9d062c7a082c0150b560efa07ac157055a3e2c0d0860481e70d2c03440478a12141c0fa401b81a2006c30a88088037006c344813c803703440c680f301a204f427a80f50c1a1864023880d0fea15cc1c086d12102006c0fe81e3075243ac3fd81050495)) (q (ReplayFast.packedGroup 6 0x338c83a8679049a0a546f1402180ee0e2c0288003003a03940f8811900c6070c2828069112206fc671818916be047408f909f09ae024c010804880d307c408c81c300ee0e2c072818900d203a408c8fa5021e0074068913b049a33840928ba880d3062408c80770716039419a811d06321b6a031c34f011901461008253227601440c480e504a602141f0806300d21a241044069831201440348111035e007407281f107520f7c0668f7d077e0ce42c7859100c611ac05b80bf02e103360cc8085010601441ef8189022206bc00e80e503e2034489d80cd0c7e018c3b585f10b22339419c80cf0262087c11e801880a301a408881af0daa007407281f10b3a06241298085034e066489d80cd00a20a6414e83db078609740f78d51175a368c6e9835f1bc90976042825c853b039412042998cee17a4319405184a606640d3811100d206bc36a83a9192607c40668085003a014466b81ef04bb0b8402490970995044e11582290106005408b4111803a03940f8801b02260442034c25d06723df4041806884bb07c4773808304a7045c7be909a847b24b412d81f4843f07c410e86990b8908760d9888c80d307c40344209841208745d2829d1ba1087617582f7175508266e58ba305423712100c077071504460888525023907be0f885410a7224b20e3d13b022d06260f8800b04124182072c077001607c4079407780ee03940a3818881cb002c0c48ec9026203920c4c31500161f72083c21f092901de3448ec9062a0ccc00581f10ede3b2c072867900ee041c2f88495043e4002072cec903e208247d286d501c906161c58a3f204a05be58086151609058e0c782eb10c9008e1c580228287385471882a117a904b60bd81cc82530b7418240f98426164401740f7881a2cec16e408985ba03e42d68088817315cc16e80f90de20a643a581dd017103ae299853901f1039e1728cb68177150408040b9842e052204ac7dd018e043a032c2dd086d00a60b78b37165e3cc417b8000804f32ec71b85191c51009600a83211d5e074459c90e080073ab400180650182126c28684bd001619e4001814300ca009469a8f0101ee020c03e808501d63d4c183804107ba110c10c85ed04dd000e05d80e70936359403280250cf2143400580031146009c77c81070a9e00a480d80951eba005c0c48184812b19e424d8ae10171012e03e80cd00be0b0a013c50d004a019405d800311463cfc0738cdf093619e4005812d09da06dc73587db1f0208f41c583a5004703cc19f400381760a8c073849b1aca009433c850d0016058c2878107025a04bc00b8253036e071c0f787db00b60b0415e8ee51922080412e8fd3087e3e2c15b82df02521c742db8023043a000c0138cb9193e323c65f85591485000e00182ab1d0638ba013c0270a32341471f8de91b3235cc650809505aa012a10ecb57066e2f2a011c023043a2d3c5aa8b4d0ab6290a10ec02705260c9c64a8c99195e32f46508095059e012a011c33b004e0a4c1938095043a146471c8de51b2e17dc011421d8006389c10e8e2a86770b6419b80030f4a3a0c5e843378a322dac1cb8bac85b32f2428c8bd4825319e4286800b09361cb43668129066e0cec14982d8867733bc1cb8dce825307f419d8bc11b12387c6e88d61195a38442fb812886770a045d58bdf171a169c44c41fd9bc607f444c433785f20a845b3839717510b665d2839716c50b461cb8dd082c7009440c413b8c06270a05dc13b09360194012867901763f9c0738017025e3b94135413b817619e4807849b01ce009403680170fb61ca44e140ed9b7228c2014c087174e00a204bcc1b16660a8404b40bb804a007403ac83301a10196032850d001619e40d7807480cb3ab424d80ed0d4d009603280250cf2143400580758936058a032c50d0135009633c80250bd202ec75640258936359416c8679004a039c03a850d066e002c80d81af093635940128679020e06dc168833d136e0f648598591025e04b416c84830606019409d823301a20cec478871d067f40940da433b936e0cf447887e7036a09346e782a117510cde24d8d650cf20b444db80b88277126c1ec8d65035e002c00e813a80eb01d400b43298bde2d02193cd0119ea1464646431f8a7206d20adc015063d05060a084db02b50c7e2bd8017052e1ca4304846108390a1e143837306e2199488742a78516056c7bf836e854b37fc7048519194d022615282a701110c6e10b82b886272f843938b5884c70c4c6778d0304c62d9a189c31305020bf45b6431396c609e467943119fb21a74245430f869628b2186c2c9097d0c266d08fb11bd10c1616482b885c30b741704039881600e217fc3e300710bf61f6803885f30fac01c42f787d200e217ac40300710bce1f8803885e30fe401c42ed880200e2175c3e500710ba6204803885cf0f2c01c42e58a0600e20b2c51702c90126295804885c314b402442df8a5e012216ec41900910b6e2938048854f151402442a58a8e01220adc15b0091085e2508048813b0ba404e401983e200620e5c1d70395032606b80c8805b002c0164055801601520e5c2170395015606b8054849b11e401c4097854e025c61282a51859025e126809685af00e451f88810d92328c4aa42d3876e00e2109c21300710b363a28038854f345c60b82a71a410b2e7b28045025e) (ReplayFast.packedGroup 6 0xf7474b83db0bda0864323826f0c7a10f416281d108863f0c384412f828e00fc09d83bf0916029c89d83250bda1a0c046823b038a1e9c0a5812f1dca072c64e414b83aa0744221860502b20b6a0a3c03f02760efc24580ad201a042a01fc5ef03e600fa09dc48308b611541df90a30275051633b85ed1ed505060b1824082771d8c09d412f89160c9411f4129805e049e00183be81df00bc2c88ebb036e03e2075c16d19961f4c0fe889901d60ba45d440eb9c2e0a845eb40df841a08c4150844881ab1b2412c8954806700cc45a40cd8066223201cc7df0471002600c8009019a0d2c06a837f0072037c0de403981aa00240b88039019a0d2c00e801907b2283430a82b081bf280442681cc81ab03341a5803902e2006400188a306fe0354080812d03790356066834b003206f4066837f00320d2c0b880390016228c289800301aa07346f18a190d3a3c8c3138e3481ab000c0bd8a19024e06ba066c00b0012033401c8a730c1a185430c8a7114da09fc4b540cd807205c40058513019a17bc06a8663097e0d5c13d40d5807203342f7800b01be05c428985ab007203342f781711146002c13d80eb002a00e406685ef02e2144c0058003003206ec12f80d5190621fc13381b3065a34e2075c2dd0e9604a206ac039019a17bc005817104f6144c45181c3000606ec12f8e311c2a0a841ae8bd502f609841338139115e0612066c1710072144c45180030d16084c32f812f097d00e600c81b50032002402980030112002c0b880390a2605ec29d81cd1c620e541cb8dbd19fe06740e04089803a002c0ae40398a26000c0788d65093e21fc79e82ca801300e400c800906fe19c40b8800b011219e40a38511036a0b9484e81a91bc614cc10b804905720e2c27983691d25022601c801d00320d2c004837f11c6096c0e681b4801300e41a5817100320dfc0048089019a28c451a822701aa286412d821c81ab002c0b8801900720d2c338837f001219e428881bd05ca42740d48de30a66085c34e83dd09e50336044803906960064338837f0c1a027c06681bd05ca427407586f4819b022401c834b0032033412d81b8819b006401c834b06fe022430a8a13039a06f2044c17100720d2c00584a900320dfc00483d90bde06f442681cd1432040431382430c3238ec6f381b112ad002600c900d201e13d40de81cd1432185450980090c32255a01cc019001605c401c801d11b6278404483d90365022601c8019037a002c00e817d04b6236c0a2820b0792027c310814b13b900e60668039003a002c100808904b600640668039003a002c0da86190c1a32d40e688c7120622245cd88f0819b022401c80cd04b6002c0778285098a002c10580d504f503be12d84c50016002430c860d12e225d410580d58c42052a066c089001600e412d8019019a17bc06a8a8b028a2a5430c827f12e5035626282e70c4e090c1f340cd84b6002c30a81ef01aa2a22044c03902e2002c04480cd0c1a186430a8a7d12da09fc53c40cd807205c400c900f07b2002c3068615151207bc54882e5019a03ac06f4089803a002c00c88f9028e06d4077890305ca007400586150c2e23fc47a85e901d609c44804039803a03440058171007229fc28883d9151a2a4c172861b0c3a09643078a6512ee380c54c80eb020a350c14480888073096c248801d001600e41418a8d0cde11340e6853b196a0cac1bb837b0aba22a4525877502821d3c3d0836f1d62160419183a902e62a4a01cc0d10bb6096c2f685ef152e00e4549421d946228d450c803984b20b9c758873b0071080630a88fe80a70074005805282c30074005816083df002c1878a8e829715dc0a58e870f51078e00c81b482e3006400d802b00aa05c430a81e2819300640644171803205c406041e3801609520efc2bf040d07660ec82590f5d07263ed8ecf0575070e00183de824f000c27a81270373185450941b393b618544f041af93f2185c50c40df84421df453140338066002c0fa80df0a7605ec0e4801913a5037e0fa81b3069605ec36286c914e61854306861914da29c406f896a80a7014c47b416194de0d2c0ef414982920d2c5068a09140e0b9c644856902c105261488a72823b0be41184033803a05240f181490066002c47b40338292047401981f107b205c62f780c8829304741a5834f00320ac44708a0107b200aa092caf515d203441ec8862823f0d2c30d8a5a823b0064088c00b02221854539411186961052077c60d01a100060008b3705ee2cba074c4cd007f01ec01f40e58032030206ac24d0791033e1988148819b09341384093802a003c266408da042120a034c45502b1018e031827905e20bf45d8406380c62eec17f8bc4804f009c034808d01260bb416c8b54812737f428c8ca4811b09e4178825080d301a413c82f1177101a65ea82ed1c09009e189836b051a009a031c28d050237e2028c05117722f5417f8bc280a3014414682811bed014670282f71c29008612681b91231006e06b8019801607c400e80d10032006c49f86190dde234200dc1f1048d006603181ab00a207c400e8021003614440018189027e006407782e50439018e00e81f100a2008400d80d1028e000c03180690c321bbc06a406980c60b9400e81f100a2000c06886151249018e00e81f100a2008400d851101a201dc1c580e50032))) (q (q (ReplayFast.packedGroup 6 0x2b40c4808100fa01fc00a8003000a0c342a88023056643940af803d1f0200240138b411cf23f64115847b222e0a6c60580a2804f005403e8001000a0c34011800301021544159815f1f020624872803d060a0b2425e807f004e0f0458b809b11d9009e00a85f119be39aa011c005061a03c40018028800b00040028023004e03c402285ef1fc5009e0118001014202b40028c290312439401e8009008e007401081ea8047000405080ad000a30a4040803500fa000c1ed84bf030e109c00680090027037412b824d116100363f18b3705f205a2002c01501020004056800d077a028421c8159055a00d400183db031201fc0138023097e061c00980490e5200142dc814503be30d2024d05d00fa00540eb8c87022d009e00a807d0d1619ec08b4023801a12e400a8081000202b41de80a108720564156807f00463e0414b80270b5e0012011c00d09720004056801501020ef4050843902b20ab401a807d0006152c0c48022805700f4012c0d700aa00ac12681f6804701f400a8165015a028434181830cd2439418e803d0045003600080ad006a01f40508189002a130c21e800d02ca060c107400d8156028411d815b02a6083a000c001001a0a5c00a82ad009201fc002400d8002036c88b815300b2036c0009117004a015c01a800d009d016606d8001222e270a027c4830bc5009e00a82ad0a39009602b80270002020402483dd002a013c2f883bf005e01647ec81cb0cf609ac241812f004a3a2c75782db011901660008f8100b207441b640598002012402780270be2015c0e5826a809f02040008049004e01641ee802f01a600541e0808100fa01fc3418599011a3abc31f89b7117a054c0274059802a0f0401385ef00ae000403b8049006a02041dd859100b210bc08d815102a601ea02cc027077617bc0008077006a016403dc1a10181015e0138001010201241ee80b3014a00bc02b83bf007e16447f0830280af00d4001807d0185009e00a8027000242041e08049010201fc31f88bd1df63e045a0829a804f01240858001010201f41df83bd0006084c05980a7085e1544182823b16823e0403e807f002a12543e990e1052e0432000c03500fa009c0008b411a1d00a603e8f60804f0204000905d0092042c1ee803500fa01fc00a80030cf201ec1df80d9039e074c0ea81d11d1607e47ef81f302420c0410b8165004e03f402b80a716820c0c2c4812300520b1a02bc30304c604ec5a080eb0ab2028c52181228003002c03e803500ae17bc00080031a1d0006040804907ba00541df802f000204bc2414001810201241ee802f014e01f403f8393041207c401a801502be03f400082c680af006403e8081006a025c02b85510045015e02b808100920f7404b802f0032005403e803500060eec08781a100b3001c02c83030169025e02b8019009201fc00a83c1045601f401a80b3014e120c04b80030cf2043c11d81a10306059405c821702ae08cc2c44097802a01f408b40578be2012673c801519be19dc024904d012e03bc08e8669014e02cc111904d003217a42f6801519be02bc02b85d8823b03bc024822320b503be0248223209a38b402482230102005466f81e7012e029c05980191cf217a42f680af8102439c82e88af06ea081a04bc0490446413473c85e9002a337c33b80350102025c1ed802f0cd20cbc09f81e8812f01248268e790bd2005466f8003077e00bc02bc5e90bda13a473540498102015c1ed84e90091015e73c85e900fa015c1df80030325015e01780b3014e08ec01780a70166012473c85e90bda01fc7ec820900ae23c44aa896503ca025c0578019040d02be118824505420bac5ba409785c63b9c04b40578cce17a42f6801519be01fc03b820700ae3d6417187d280af020403f85b9115e18f2024c01500fa045c00a8cdf0cee3f643348f811d161f6c7728e790bd217b400183bf009200bc10480b3014e23c41618231048a25941508b328093000c00a8cdf0cee419401a807d0092068408740498cee1f6c73c85b721f617a474589c3010201f403f80570581009e33380810302060c05380590d5600bc1ed84e50686009c10b4035810200d402485b71cf20f72051c0d1049a0652033ca4305ca1b22024c081006a0f6c00183dd0092028c05880a9015e019c2df85e9077e10f411d80190012081c11981a280cf020401a83db00063a5c1ee8049016202a403e80150c8e0ec4171816b1dca13ac7ec8f8b21f60efc10b81650f86009a01ac0a9016200d407782cd00cd03be01a8e7880cf005403380030426337c74f4067805e0efc077807a806b00d405880a9005e019c1df85910092002c00c80a9016202bc03f822b0466002406fc0d1049a06d2033c035016202a401780df0b220bec00180b101520124040807f1b7604ec08e830d05660c14033841f052e0c0209dc14302762f0c17c8bda82770a4c1408e1a823b006418f40df806a01242f84035816202a40178049014602bc03f80150cee17a41df803503b61f6c7458ba715c207247ec80df00120344478824d1116234201ac32f0069037e06f811d0489012605880a9010204ec00183db005e051410985ef077a028c3d384391b76002c05480af01023f640a380150e523e2c0ac830d0592019c02441479c8a242a09dc0a3016202a4057808100fe005401f83bf005e) (ReplayFast.packedGroup 6 0x3f6434e86e7201a11ac0018f23007a0064012801f078600a40818728802f11ac8068019002e0f7401a802b005d005e00b800b08d6001401e8019010200bc2319025007f39bc0de402f801a06dc262800b08d6001401e8019006a09a4020805910c9005e00681b7098a002c2358005007a006430a801704ae00940498059003e4094017846708c637b401a8dd10b4e09846a7402f803200340058017000a11ac30a82570126007c806803d036e1314012805907ba1e4c01a401f801a000c005846b007a40341c58fd90d3a0f740d283910dce3f4c093843d033e00a402f80f5050d005e30a800b0027006475b400d8016001401e900d0032003400981bd20260d2c03b4013802211ac126802705ce05ec29d8017003e0e5c009401f8d3a007c11a401799e20e9c682401380260e9c812400d801600f48068019001a01ec008c06d06962a2c1268a96801b006401e8005201a002c00683df19e20b44806803d001600141ef8019001a33c40088025020a0e2c7ec869d0d4a007c0a68f2301221d2470d84a71c3e38746b085590b4204f2008c39b1b61003602e8042800b002c00b8087201a00141d4800d0c6e14dc47480110011003600283a9002e179434e802f007a4034006845508ae120c851804703b2054c01f80d505d6375a023c48308aa428c30189070af6347201fc1d902a603546f6400d800a005c017803d201a0024008854d1d12105c0064011805e001401f803d0032011c00889b4807f0abc12b81f48023096408f4005802e00bc34e803d007e0014232846300f9001600b85e500320044806803d005e015c12b824d012611ac01f869d010e0014116807f08c2411c1028e651fae09aa03fc07d08be01fa049c0470696299203fd047138634740a7407d877e308a008c03f002e00bc00881ab007a403400c80090d72116c22a84570bb6015c2b287750e9e01f40218eb1029101f618d8eeb0a72039c30187af1c7d00fe00b903d005e00f400c80110bb606ac806803f0086016402b800905ca1ae422d845508ae058418d8eeb0336180c1bf827a805f002c00187c4802f005c01e900d005e3af41ee8133025100be806803d002e002c017407b85ce010a03bc24d050901b60de824d146900be1f081330332045c0828ebd005d01760bd805680b3046411780430006015c12682e50222049202bc1bd20260d2c1424043804e185401b403f84b6052201bca790696284a013c02714fd005e00581bf1f4a133a008c011207a3af400881b7201a3ee4109401180221a2c32f81b7007a403400b8213090602c43d9805d1aca0efa00bc68b006e2d043308011002e197c0db803d201a02a409c84bf007e008c02181bb0a8237a471e8955044e2262021c68b0cbe2d040db803d201a013c00480570086255444c8881044e387202bce87074e0ae201fc03716821a2c3308011002e197c0db803d201a28fc0b7803f009e00241ef8042809f44ec801848b08aa0ae201fc1b7168200dc51f900d02021a2c3308011002e06ac1ef8043033500de5a0868b0cc2004400b900d06de0db4722828b1d4e02a47fb8154802f0e2c7ec869d16a6064401b817902a90046345865d1682005c008838b1fb21a745a9842d1e49004600b868b0cc22d0401e900d00220db41b78e45032e042413683170495005e064868b0cba197c5a081b7007a403400c806d04221e9c31b826d04e6003c09c8723002e1adc25f800508c2122a008cb41036e00f480680110ef600647eb8093022d00465a081b7007a0064008800f0fe10046345865d007a09b46b58010807b17bc194868b0cc200f40db803f0daa0dba01fc03d0bde1a2c33081b70652069436a8494807b17bc345865d0b2606dc194900d071600f41ef804300121c0c2f781b706520e2c01e900d0d1619742c983df0086002489d9003016e09f47f1865f007e10bc290829f057201140248deb1bda37a42cf80ba80931bfc17983d6808b37446e68dd71afa17dc37f404380860bd417c8dd4808737ac17e8dd0807f17bc345865d0ce900f62f7868b0cba164c1d4866b036e0ca48068a43007a1b2451f84f711021c3a01ec3290bde0e2c345865d0b26165432f81b7201a12fc0e1870301f2220474a8e69031d00c600e80de800b00f47c0800500620efc01f8043002a0f04022812b0d3a3c8c45e804901f209240f040498d3a3e0400a83c10cf206944db81ed02ee041a022c077000a00fc021902b0072310403d403d807a00c201ac045006a0a4c17c8ba4807b0efc002803f008600f2022cba91b9e0a846f1403d8716002401e829305f203cc5d2403d87160074478803597560a046e84031800a00bc16980431cce00fc1308009005222bc1c580130d920354521806704ae1ed407b8436805300bc169800904c209a40c48637001a00a435e8e0d1bea356c2d38a97069628d2014c63705f2369c6fd86490f5e0b941b3402786962862006c63705fe0aa40ec8e1e800b002c03f807d006a0004050800d000a009c7c08015022e19e40c381070fb61f4a013c0150002062407e8fd90071008e12d817b03e9004e0098dd11bc60bfc6e540138026373c1758dc880270aa417c8dc4801b003400080ad0012062400e80a2801b00040568009000a02840c48035010201f400a803f007a40341df80fb00620f7421e815f001a004a002c0010156)) (q (ReplayFast.packedGroup 5 0xae016802a80730454011d13b004500b60008511003200b406b8276805b0004288801b005300642f780c08037000400c801b005a19e428884d70c6200a413b402d800200d401681350a4900d609b90cc805b006401681bd069625c430c8a8c805b00b401a8039062e0c947e985510012098c1cb85591bde09e45d64039822e031c86d8039005a00ec02180711d75010e01c81170076031c00a802d0daa08b40c6809d046e18041b7818f05ce026201ed0d304ea08a201dc01500321c64139858903fe0e0201cc02d0036000400c82770e8e144c09b8135006a045c00a800f077e018c00482370f2e09d4112804d00e900d689d81a5034e1dec00482630ab2335a016c6d5005a270c1ed802f810202140d6402d9d0e000400c83df0532324c2e580e301c20f6c0458081180a26540c0830a80570454012d13b004900a62b9838109c60f4c0c540258032008e012800880431224758401781fe06fc1c5895511421afc62b40118002006428880548003002c000400d803a0182002c1dd02cd00060028019002e000400280190112078c018853b02f6002489d8311200617e2000c0050002000c00c81b5005a0b9402940018042001400c800d00220004003c01d005618640684001805200240028019000e008c22b848b014e000474e40238052002424180050032002c00e80c10622082447880230966428c153828f00d1008e00180190f660682003c0290012120c00180050032001c3d9800b003a06d418880cd05ca2192008c0051cba008c004400d800a00640068e5d002100360028003003206dc7988021046603440068029001210d416186190057002c10d4029800a008e00c80308043001400fc019002f0e94008c031001100360108483001100160058005001a0c440044005807a004400183bf00220034004913b036e19e40018005007a403400b801f08aa116418d8eeb09e6085401181650052082413481408053019c06a82a48047199c08380391a39007e0068009000a0c94245886502c6063c0568241054201aa00bc4571d120232008c005002221940068009227600f400c81930046010a008c00d0012120c006800901660bbc8068c59007a004413487490d16122c32f865d227605d40438455062e013c3018e57002e10d415a84bd1f160b5c02280bf009202ec1844017801a00242458455227600f421d8105022d00460068009000a44ec687400d807a002c008800d002e0dfc142401786fe2a32006c00d049a002c0088377036e000c002803d06fe0dec5498a7314961874172897710ca09ec132803a80230064005900d0022002c80680170d3a0f74005800d034a) (q (ReplayFast.packedGroup 4 0x5fc87f8072801b00042888019089a009a003c615049a00fa001c019000e000c01c4007a0f6006400380bd1f4a217407f40078002145483d800500323c840088615002e008c04a4005800e00040028203026e00d475a81fb0006010402d83ba800b001c000800503f600342f4808f09c2135c067400d800e00140fd800109ea00640078511003a06d40448031001a0f24068400f800a001c0fd80e4800b0064002800f0182434c2f787ca801f434c0008513003e17bc0744005a1a6001c000800f0ae60e0434380050a2242dc08b83990106021431f400580020e04343806f0ae609fc00c824f0cd2031c002810f0196012a007c00f002a00940874015801e434c00380010a26144409a86d5022e006c04181130bde1faa007d0d3000e000400a80c5001e144c2888135003600f42f7811280370064135823301a218343518943125224cc04f8523049a32d4449400f803200a413a80c0800f00b400d8019000e17b42f789c3001e00bc1f0400f80560004016803500361a1c00c87470eb2270c01d8009227608dc08b90db0f2e0054063800f0cd215dc88185f08077000401a801908d6093403280270a6a06ec028402b800200ac28983bf075200040158513005a00d400d84f50bde17a42c88303022608cc068861911a2232c466807911a9) (ReplayFast.packedGroup 2 0x2c00080030a2204c409a86d50302000400185110daa144c0028019000e00240e38311018e0dbc006861512aa00dc096803e801b001400084f5003200cc07682590026008401340078002000c28980050032001c01980ed04b23adc00085130066144427a8019001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30542 : (runProg 6 (evenMask 217) (s30542,get4 s30542 0) p30542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h63 h64 h66 h69 h75 h94 h97 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s30542 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4758,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z913 u66 66),Z5373,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1834,Z6924,Z1834,Z1834⟩,⟨Z2764,Z7806,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z322 71),(R Z4891 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1048,(R Z5481 u112 112),Z1048,Z1048⟩,⟨Z2055,Z7163,Z2055,Z2055⟩,(R u121 Z3060 121)⟩,⟨⟨(R u75 Z522 75),Z5097,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R Z1229 u96 96),(R Z5796 u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2251,Z7480,Z2251,Z2251⟩,Z3521⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5251 u100 100) u112 112),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1565,Z6807,Z1565,Z1565⟩,⟨(R u54 Z2566 54),Z7656,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4785,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z954,Z5393,Z954,Z954⟩,⟨(R (R Z1922 u69 69) u97 97),Z6969,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2825,Z7830,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),Z4946,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1075 u69 69),(R Z5556 u120 120),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u121 Z2121 121),Z7367,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3351⟩,⟨⟨Z561,Z5148,Z561,Z561⟩,⟨(R u121 Z1279 121),(R (R Z5844 u112 112) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7515,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3613⟩,⟨⟨(R u71 Z745 71),Z5273,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z6837,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2620,Z7701,Z2620,Z2620⟩,Z3835⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R Z4806 u112 112),(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨Z980,Z5423,Z980,Z980⟩,⟨(R u7 Z1981 7),Z7023,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2877 u127 127),Z7851,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5039 u112 112) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5687 u100 100) u112 112),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7405,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3390⟩,⟨⟨Z599,(R Z5173 u112 112),Z599,Z599⟩,⟨(R u75 Z1379 75),Z6733,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u63 Z2413 63),Z7579,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3665⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z5298,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R (R Z1763 u66 66) u97 97),Z6865,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2651,Z7728,Z2651,Z2651⟩,Z3979⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4862,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1006,(R Z5457 u112 112),Z1006,Z1006⟩,⟨(R u71 Z2019 71),Z7078,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2957 121)⟩,⟨⟨Z462,Z5078,Z462,Z462⟩,⟨(R u71 Z1165 71),(R Z5747 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u75 Z2224 75),Z7456,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3458⟩,⟨⟨(R Z647 u69 69),Z5204,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6785,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7614,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3729⟩,⟨⟨Z859,(R Z5324 u120 120),Z859,Z859⟩,⟨(R (R Z1817 u67 67) u97 97),Z6881,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2685,Z7786,Z2685,Z2685⟩,(R Z4655 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4762,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,Z5377,Z917,Z917⟩,⟨Z1838,Z6928,Z1838,Z1838⟩,⟨(R (R Z2770 u118 118) u125 125),Z7812,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4906,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1053,(R Z5488 u112 112),Z1053,Z1053⟩,⟨(R (R Z2080 u112 112) u120 120),Z7300,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R u128 (R u124 Z3114 124) 128)⟩,⟨⟨(R u75 Z529 75),(R Z5112 u120 120),(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5803,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2260,Z7488,Z2260,Z2260⟩,Z3546⟩,⟨⟨Z705,(R (R Z5255 u100 100) u120 120),Z705,Z705⟩,⟨(R Z1600 u96 96),Z6812,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2584 u58 58),Z7669,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3793⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4790,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z967 u67 67),(R Z5399 u112 112),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u54 Z1927 54),Z6978,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2831,Z7835,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z365 71),(R Z4963 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u54 Z1080 54),(R Z5657 u100 100),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2136,Z7375,Z2136,Z2136⟩,Z3357⟩,⟨⟨(R u28 Z565 28),Z5153,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1290 28),(R Z5857 u120 120),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7533,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3627⟩,⟨⟨(R u71 Z751 71),Z5279,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z6851,Z1712,Z1712⟩,⟨Z2633,Z7706,Z2633,Z2633⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4810 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z984 28),Z5427,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1990 7),Z7031,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2888⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z5061 u100 100),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u7 Z1135 7),(R Z5694 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2200,Z7419,Z2200,Z2200⟩,Z3415⟩,⟨⟨Z615,(R Z5180 u120 120),Z615,Z615⟩,⟨(R Z1389 u92 92),Z6742,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2448 u112 112) u127 127),Z7586,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3694⟩,⟨⟨(R u1 Z814 1),(R Z5304 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,Z6869,Z1771,Z1771⟩,⟨Z2657,Z7771,Z2657,Z2657⟩,Z4235⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4870,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1015,Z5465,Z1015,Z1015⟩,⟨Z2024,Z7096,Z2024,Z2024⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z472,Z5082,Z472,Z472⟩,⟨(R u71 Z1172 71),(R Z5758 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u75 Z2230 75),Z7462,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3472⟩,⟨⟨Z653,Z5211,Z653,Z653⟩,⟨Z1485,Z6789,Z1485,Z1485⟩,⟨(R u57 Z2509 57),Z7621,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3739⟩,⟨⟨Z885,(R Z5352 u100 100),Z885,Z885⟩,⟨Z1822,Z6888,Z1822,Z1822⟩,⟨(R u124 Z2694 124),Z7791,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4768,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,(R Z5383 u112 112),Z942,Z942⟩,⟨Z1895,Z6941,Z1895,Z1895⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7819,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4914 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1060,Z5495,Z1060,Z1060⟩,⟨(R u57 Z2086 57),Z7314,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u75 (R Z541 u67 67) 75),(R Z5132 u100 100),(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R u57 Z1248 57),(R Z5817 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u124 Z2278 124),Z7497,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3564⟩,⟨⟨(R u7 Z719 7),Z5262,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6818,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2602,Z7676,Z2602,Z2602⟩,Z3818⟩⟩,⟨⟨⟨Z159,Z4794,Z159,Z159⟩,⟨Z971,(R Z5405 u120 120),Z971,Z971⟩,⟨Z1954,Z6988,Z1954,Z1954⟩,⟨Z2848,Z7843,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z369 71),(R Z5009 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1088,(R Z5666 u100 100),Z1088,Z1088⟩,⟨(R (R Z2159 u46 46) u58 58),Z7384,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3375⟩,⟨⟨(R u75 Z576 75),Z5160,(R u75 Z576 75),(R u75 Z576 75)⟩,⟨Z1322,Z6716,Z1322,Z1322⟩,⟨(R Z2347 u125 125),Z7548,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3645⟩,⟨⟨Z771,Z5286,Z771,Z771⟩,⟨Z1724,Z6856,Z1724,Z1724⟩,⟨Z2642,Z7714,Z2642,Z2642⟩,Z3875⟩⟩,⟨⟨⟨Z268,(R (R Z4842 u100 100) u112 112),Z268,Z268⟩,⟨(R u28 Z988 28),(R Z5445 u100 100),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1996 7),Z7063,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2897⟩,⟨⟨Z441,(R Z5066 u112 112),Z441,Z441⟩,⟨(R u7 Z1143 7),(R Z5714 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2213 u11 11),Z7437,(R Z2213 u11 11),(R Z2213 u11 11)⟩,Z3443⟩,⟨⟨Z625,Z5193,Z625,Z625⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6771,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R (R Z2452 u112 112) u127 127),Z7602,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3710⟩,⟨⟨(R u65 Z843 65),Z5316,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,Z6873,Z1788,Z1788⟩,⟨Z2661,Z7778,Z2661,Z2661⟩,(R Z4491 u100 100)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4878,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1020 u92 92),Z5469,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2035,Z7122,Z2035,Z2035⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z479,Z5088,Z479,Z479⟩,⟨(R u32 Z1193 32),(R (R Z5771 u112 112) u120 120),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u75 Z2235 75),Z7470,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3498⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5215 u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6794,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),Z7626,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3757⟩,⟨⟨Z892,(R (R Z5356 u100 100) u112 112),Z892,Z892⟩,⟨Z1826,Z6893,Z1826,Z1826⟩,⟨(R (R Z2715 u100 100) u120 120),Z7796,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4778,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z947,(R Z5387 u120 120),Z947,Z947⟩,⟨Z1905,Z6953,Z1905,Z1905⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7826,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4927,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1070 u69 69),(R Z5503 u120 120),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u57 Z2100 57),Z7338,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3319⟩,⟨⟨Z546,(R Z5141 u112 112),Z546,Z546⟩,⟨(R u121 Z1271 121),(R Z5838 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2310,Z7506,Z2310,Z2310⟩,Z3591⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z5268,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u32 Z1614 32),Z6832,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7682,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3825⟩⟩,⟨⟨⟨Z165,(R Z4801 u100 100),Z165,Z165⟩,⟨Z976,(R Z5419 u100 100),Z976,Z976⟩,⟨(R (R Z1974 u110 110) u118 118),Z7010,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2873 u120 120) u127 127),Z7847,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z5023,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1114,(R Z5674 u100 100),Z1114,Z1114⟩,⟨Z2171,Z7388,Z2171,Z2171⟩,Z3384⟩,⟨⟨Z583,Z5167,Z583,Z583⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6720,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u63 Z2404 63),Z7558,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3652⟩,⟨⟨Z785,(R Z5292 u112 112),Z785,Z785⟩,⟨Z1755,Z6860,Z1755,Z1755⟩,⟨Z2646,Z7721,Z2646,Z2646⟩,Z3883⟩⟩,⟨⟨⟨Z288,Z4853,Z288,Z288⟩,⟨Z999,(R (R Z5451 u100 100) u120 120),Z999,Z999⟩,⟨(R u71 Z2012 71),Z7074,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2947 57)⟩,⟨⟨Z456,(R Z5070 u120 120),Z456,Z456⟩,⟨(R u7 Z1149 7),(R (R Z5735 u112 112) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2220,Z7442,Z2220,Z2220⟩,Z3449⟩,⟨⟨Z632,Z5200,Z632,Z632⟩,⟨Z1447,Z6777,Z1447,Z1447⟩,⟨Z2463,Z7607,Z2463,Z2463⟩,Z3716⟩,⟨⟨(R u65 Z851 65),(R Z5320 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,Z6877,Z1808,Z1808⟩,⟨Z2665,Z7782,Z2665,Z2665⟩,Z4535⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4884 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1025,Z5475,Z1025,Z1025⟩,⟨Z2047,Z7152,Z2047,Z2047⟩,(R u124 (R u121 Z3047 121) 124)⟩,⟨⟨(R Z488 u66 66),Z5093,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u32 Z1200 32),(R Z5780 u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2244,Z7476,Z2244,Z2244⟩,Z3505⟩,⟨⟨Z680,Z5229,Z680,Z680⟩,⟨(R u32 Z1554 32),Z6800,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u121 Z2548 121),Z7637,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3762⟩,⟨⟨Z899,Z5364,Z899,Z899⟩,⟨Z1830,Z6897,Z1830,Z1830⟩,⟨Z2738,Z7801,Z2738,Z2738⟩,Z4753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4759,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z914 u66 66),Z5374,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1835,Z6925,Z1835,Z1835⟩,⟨(R (R Z2766 u118 118) u125 125),Z7808,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4895 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1049,Z5482,Z1049,Z1049⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z7164,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,(R u128 (R u124 Z3102 124) 128)⟩,⟨⟨(R u75 Z523 75),Z5098,(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5798 u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2253,Z7481,Z2253,Z2253⟩,Z3522⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5252 u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u63 Z1566 63),Z6809,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u54 Z2572 54),Z7658,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4787 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,(R Z5394 u120 120),Z958,Z958⟩,⟨(R (R Z1923 u69 69) u97 97),Z6973,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2826,Z7832,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z362 71),(R Z4949 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1076,(R Z5566 u112 112),Z1076,Z1076⟩,⟨(R u121 Z2125 121),Z7371,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3352⟩,⟨⟨(R u28 Z562 28),(R Z5150 u112 112),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u121 Z1280 121),(R (R Z5847 u112 112) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2332,Z7516,Z2332,Z2332⟩,Z3615⟩,⟨⟨(R u71 Z746 71),(R Z5274 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z6848,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2623,Z7702,Z2623,Z2623⟩,Z3839⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z4807,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R u28 Z981 28),(R Z5424 u112 112),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1984 7),Z7024,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u54 Z2882 54),Z7852,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u65 Z422 65),Z5042,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5689 u100 100) u112 112),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7412,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3410⟩,⟨⟨Z602,(R Z5174 u112 112),Z602,Z602⟩,⟨(R u75 Z1381 75),Z6735,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2423,Z7581,Z2423,Z2423⟩,Z3670⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z5299,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R (R Z1764 u66 66) u100 100),Z6866,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨Z2652,Z7729,Z2652,Z2652⟩,Z4031⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4865 u120 120),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1008,Z5458,Z1008,Z1008⟩,⟨(R u71 Z2021 71),Z7080,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z467,Z5079,Z467,Z467⟩,⟨(R u71 Z1167 71),(R Z5754 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u75 Z2225 75),Z7457,(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3469⟩,⟨⟨(R Z649 u69 69),(R Z5205 u120 120),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6786,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2479 u64 64),Z7618,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3733⟩,⟨⟨Z864,Z5332,Z864,Z864⟩,⟨Z1819,Z6885,Z1819,Z1819⟩,⟨Z2689,Z7787,Z2689,Z2689⟩,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4763,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,Z5378,Z938,Z938⟩,⟨Z1839,Z6938,Z1839,Z1839⟩,⟨(R Z2771 u125 125),Z7813,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z334,(R Z4909 u100 100),Z334,Z334⟩,⟨Z1054,(R Z5489 u112 112),Z1054,Z1054⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7301,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩,⟨⟨(R u75 Z535 75),(R Z5127 u100 100),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5804 u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2264,Z7490,Z2264,Z2264⟩,Z3547⟩,⟨⟨(R u7 Z707 7),Z5258,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1601 u96 96) u127 127),Z6813,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2589,Z7673,Z2589,Z2589⟩,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4791,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z968 u67 67),(R (R Z5400 u112 112) u120 120),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1931,Z6983,Z1931,Z1931⟩,⟨(R u63 Z2836 63),Z7836,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4995 u100 100) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1082,(R (R Z5660 u100 100) u120 120),Z1082,Z1082⟩,⟨Z2145,Z7377,Z2145,Z2145⟩,Z3359⟩,⟨⟨(R u28 Z566 28),(R Z5154 u120 120),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1291 28),(R Z5863 u120 120),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7535,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3632⟩,⟨⟨Z758,Z5281,Z758,Z758⟩,⟨Z1715,Z6852,Z1715,Z1715⟩,⟨Z2634,Z7707,Z2634,Z2634⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4823 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z985 28),(R Z5428 u120 120),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1992 7),Z7060,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u54 Z2890 54)⟩,⟨⟨(R u65 Z430 65),Z5063,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1137 7),(R (R Z5695 u100 100) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2206,Z7421,Z2206,Z2206⟩,Z3417⟩,⟨⟨Z620,Z5183,Z620,Z620⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6746,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R Z2449 u112 112),Z7598,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3696⟩,⟨⟨(R u1 Z817 1),(R Z5307 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,Z6870,Z1773,Z1773⟩,⟨Z2658,Z7772,Z2658,Z2658⟩,Z4295⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4873 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1017 u92 92),(R Z5466 u112 112),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2030,Z7101,Z2030,Z2030⟩,Z3018⟩,⟨⟨Z473,Z5083,Z473,Z473⟩,⟨(R u71 Z1174 71),(R Z5765 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2232,Z7464,Z2232,Z2232⟩,Z3489⟩,⟨⟨Z654,Z5212,Z654,Z654⟩,⟨Z1487,Z6790,Z1487,Z1487⟩,⟨(R u57 Z2518 57),Z7622,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3753⟩,⟨⟨Z887,(R Z5353 u100 100),Z887,Z887⟩,⟨Z1823,Z6889,Z1823,Z1823⟩,⟨Z2696,Z7792,Z2696,Z2696⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4769,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,Z5384,Z943,Z943⟩,⟨Z1897,Z6942,Z1897,Z1897⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7823,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4917,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1062,(R Z5496 u120 120),Z1062,Z1062⟩,⟨(R u57 Z2089 57),Z7326,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R Z5133 u100 100),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R u121 Z1265 121),(R (R Z5820 u112 112) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u124 Z2284 124),Z7499,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3570⟩,⟨⟨(R u7 Z720 7),Z5263,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1605 u127 127),Z6823,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7677,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3821⟩⟩,⟨⟨⟨Z162,Z4795,Z162,Z162⟩,⟨(R u28 Z972 28),Z5408,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1957,Z6990,Z1957,Z1957⟩,⟨Z2863,Z7844,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z370 71),Z5015,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1103,(R Z5668 u100 100),Z1103,Z1103⟩,⟨(R (R Z2161 u46 46) u58 58),Z7385,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3376⟩,⟨⟨(R u75 Z577 75),Z5161,(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6717,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2401,Z7549,Z2401,Z2401⟩,Z3647⟩,⟨⟨(R u32 Z774 32),Z5287,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1726,Z6857,Z1726,Z1726⟩,⟨Z2643,Z7718,Z2643,Z2643⟩,Z3880⟩⟩,⟨⟨⟨Z269,(R Z4843 u100 100),Z269,Z269⟩,⟨Z989,(R (R Z5447 u100 100) u112 112),Z989,Z989⟩,⟨(R u7 Z1997 7),Z7064,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2903 u64 64)⟩,⟨⟨Z450,Z5067,Z450,Z450⟩,⟨(R u7 Z1145 7),Z5719,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2214 u11 11),Z7438,(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3445⟩,⟨⟨Z628,(R Z5196 u100 100),Z628,Z628⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6773,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R Z2453 u127 127),Z7603,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3712⟩,⟨⟨(R u65 Z845 65),Z5317,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1789,Z6874,Z1789,Z1789⟩,⟨Z2662,Z7779,Z2662,Z2662⟩,(R Z4495 u100 100)⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4879,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1021 u92 92),(R Z5470 u120 120),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2041,Z7126,Z2041,Z2041⟩,(R u57 Z3032 57)⟩,⟨⟨Z482,(R Z5090 u100 100),Z482,Z482⟩,⟨(R u32 Z1196 32),Z5774,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2236,Z7472,Z2236,Z2236⟩,Z3500⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5217,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6795,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2538 121),Z7627,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3758⟩,⟨⟨Z894,(R Z5357 u100 100),Z894,Z894⟩,⟨Z1827,Z6894,Z1827,Z1827⟩,⟨Z2719,Z7798,Z2719,Z2719⟩,(R Z4748 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4780,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z948,(R Z5390 u112 112),Z948,Z948⟩,⟨Z1911,Z6955,Z1911,Z1911⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7827,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4937,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1072 u69 69),(R (R Z5529 u100 100) u120 120),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u121 Z2112 121),Z7347,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3321⟩,⟨⟨Z557,Z5142,Z557,Z557⟩,⟨(R u121 Z1274 121),(R Z5839 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7507,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3593⟩,⟨⟨(R u71 Z739 71),(R Z5270 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6833,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7697,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3826⟩⟩,⟨⟨⟨Z166,Z4803,Z166,Z166⟩,⟨Z977,Z5420,Z977,Z977⟩,⟨(R (R Z1975 u110 110) u118 118),Z7012,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z2874 u120 120),Z7848,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z410 u11 11),(R Z5026 u120 120),(R Z410 u11 11),(R Z410 u11 11)⟩,⟨(R Z1123 u94 94),(R Z5676 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2177,Z7390,Z2177,Z2177⟩,Z3385⟩,⟨⟨Z585,Z5168,Z585,Z585⟩,⟨Z1341,Z6725,Z1341,Z1341⟩,⟨(R u63 Z2407 63),Z7562,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3653⟩,⟨⟨Z795,(R Z5293 u112 112),Z795,Z795⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),Z6861,(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,⟨Z2647,Z7722,Z2647,Z2647⟩,Z3884⟩⟩,⟨⟨⟨Z289,(R Z4856 u120 120),Z289,Z289⟩,⟨Z1000,Z5454,Z1000,Z1000⟩,⟨(R u71 Z2013 71),Z7075,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z459,Z5073,Z459,Z459⟩,⟨(R u71 Z1158 71),Z5739,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2221,Z7453,Z2221,Z2221⟩,Z3452⟩,⟨⟨Z635,(R Z5201 u112 112),Z635,Z635⟩,⟨Z1458,Z6780,Z1458,Z1458⟩,⟨Z2472,Z7608,Z2472,Z2472⟩,Z3718⟩,⟨⟨(R u65 Z853 65),Z5321,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z6878,(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,⟨Z2666,Z7783,Z2666,Z2666⟩,Z4571⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z4886 u112 112) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1044,Z5476,Z1044,Z1044⟩,⟨Z2052,Z7158,Z2052,Z2052⟩,(R u124 (R u121 Z3048 121) 124)⟩,⟨⟨(R Z490 u66 66),Z5094,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨Z1205,(R Z5783 u120 120),Z1205,Z1205⟩,⟨Z2246,Z7477,Z2246,Z2246⟩,Z3506⟩,⟨⟨Z683,(R Z5232 u120 120),Z683,Z683⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6801,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u121 Z2551 121),Z7639,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3763⟩,⟨⟨Z903,Z5367,Z903,Z903⟩,⟨Z1831,Z6898,Z1831,Z1831⟩,⟨Z2757,Z7802,Z2757,Z2757⟩,Z4754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4760,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z915 u66 66),(R Z5375 u112 112),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1836,Z6926,Z1836,Z1836⟩,⟨(R (R Z2767 u118 118) u125 125),Z7809,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4898 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1050,Z5484,Z1050,Z1050⟩,⟨(R (R Z2078 u100 100) u112 112),Z7172,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R u128 (R u124 Z3103 124) 128)⟩,⟨⟨(R u75 Z525 75),(R Z5099 u120 120),(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R Z1231 u120 120),(R (R Z5799 u112 112) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2255,Z7483,Z2255,Z2255⟩,Z3524⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5253 u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1590,Z6810,Z1590,Z1590⟩,⟨Z2576,Z7661,Z2576,Z2576⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4788,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z964 u67 67),(R Z5397 u112 112),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1924,Z6975,Z1924,Z1924⟩,⟨(R u63 Z2827 63),Z7833,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4952,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1077,Z5572,Z1077,Z1077⟩,⟨(R u121 Z2128 121),Z7372,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3353⟩,⟨⟨(R u28 Z563 28),Z5151,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1282,Z5853,Z1282,Z1282⟩,⟨Z2336,Z7518,Z2336,Z2336⟩,Z3619⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5277,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u1 Z1674 1),Z6849,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2629,Z7703,Z2629,Z2629⟩,Z3840⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z4808,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z982,Z5425,Z982,Z982⟩,⟨(R u7 Z1986 7),Z7025,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2884⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z5057,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1129,(R (R (R Z5690 u100 100) u112 112) u120 120),Z1129,Z1129⟩,⟨Z2189,Z7417,Z2189,Z2189⟩,Z3412⟩,⟨⟨Z609,(R (R Z5175 u112 112) u120 120),Z609,Z609⟩,⟨(R u75 Z1384 75),Z6737,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2438,Z7582,Z2438,Z2438⟩,Z3689⟩,⟨⟨(R (R Z810 u96 96) u112 112),(R Z5300 u120 120),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1765,Z6867,Z1765,Z1765⟩,⟨Z2655,Z7769,Z2655,Z2655⟩,Z4103⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4868,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1009,(R Z5461 u120 120),Z1009,Z1009⟩,⟨(R u71 Z2022 71),Z7081,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z469,Z5080,Z469,Z469⟩,⟨(R u71 Z1169 71),Z5755,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2226,Z7458,Z2226,Z2226⟩,Z3470⟩,⟨⟨(R Z651 u69 69),Z5208,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6787,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7619,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3735⟩,⟨⟨Z877,Z5336,Z877,Z877⟩,⟨Z1820,Z6886,Z1820,Z1820⟩,⟨(R Z2690 u60 60),Z7788,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z4695⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4764,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,(R Z5379 u120 120),Z940,Z940⟩,⟨Z1871,Z6939,Z1871,Z1871⟩,⟨(R u62 (R u54 Z2774 54) 62),Z7814,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4911,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1056,(R (R Z5491 u112 112) u120 120),Z1056,Z1056⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z7302,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u75 Z538 75),(R Z5128 u100 100),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨Z1235,(R Z5808 u120 120),Z1235,Z1235⟩,⟨(R u124 Z2271 124),Z7494,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3550⟩,⟨⟨(R u7 Z713 7),Z5259,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1602 u96 96) u127 127),Z6814,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2590,Z7674,Z2590,Z2590⟩,Z3799⟩⟩,⟨⟨⟨Z141,(R Z4792 u112 112),Z141,Z141⟩,⟨(R Z969 u67 67),Z5403,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1937,Z6985,Z1937,Z1937⟩,⟨(R u63 Z2839 63),Z7837,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4996 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u54 Z1083 54),(R Z5663 u100 100),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2151,Z7379,Z2151,Z2151⟩,Z3372⟩,⟨⟨(R u75 Z573 75),(R Z5158 u112 112),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R u28 Z1302 28),Z6713,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7546,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3642⟩,⟨⟨Z769,(R Z5282 u120 120),Z769,Z769⟩,⟨Z1717,Z6853,Z1717,Z1717⟩,⟨Z2635,Z7708,Z2635,Z2635⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4839 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z986,(R Z5443 u100 100),Z986,Z986⟩,⟨(R u7 Z1993 7),Z7061,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u54 Z2891 54)⟩,⟨⟨(R u65 Z431 65),Z5064,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1139 7),(R (R Z5699 u100 100) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2210,Z7428,Z2210,Z2210⟩,Z3418⟩,⟨⟨Z621,(R Z5184 u120 120),Z621,Z621⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6764,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R (R Z2450 u112 112) u127 127),Z7599,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3707⟩,⟨⟨(R u1 Z823 1),Z5313,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1777,Z6871,Z1777,Z1777⟩,⟨Z2659,Z7776,Z2659,Z2659⟩,Z4403⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4876 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1018 u92 92),Z5467,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2031,Z7105,Z2031,Z2031⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z476,Z5084,Z476,Z476⟩,⟨(R u71 Z1175 71),(R Z5768 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u75 Z2233 75),Z7468,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3491⟩,⟨⟨Z657,Z5213,Z657,Z657⟩,⟨(R (R Z1495 u94 94) u125 125),Z6791,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2521 57),Z7623,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3754⟩,⟨⟨Z888,(R Z5354 u100 100),Z888,Z888⟩,⟨Z1824,Z6890,Z1824,Z1824⟩,⟨(R u124 Z2701 124),Z7793,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z4735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4772 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z944,Z5385,Z944,Z944⟩,⟨Z1899,Z6950,Z1899,Z1899⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7824,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4918 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1064,Z5499,Z1064,Z1064⟩,⟨(R u57 Z2091 57),Z7327,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3317⟩,⟨⟨(R u75 (R Z544 u67 67) 75),(R (R Z5135 u100 100) u120 120),(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨(R u121 Z1268 121),(R Z5825 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2290 u100 100) u112 112),Z7503,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3585⟩,⟨⟨(R u7 Z725 7),Z5264,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6830,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7678,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3823⟩⟩,⟨⟨⟨Z163,(R Z4796 u120 120),Z163,Z163⟩,⟨Z973,(R Z5409 u120 120),Z973,Z973⟩,⟨Z1963,Z7003,Z1963,Z1963⟩,⟨Z2864,Z7845,Z2864,Z2864⟩⟩,⟨⟨Z386,(R Z5018 u120 120),Z386,Z386⟩,⟨Z1105,(R (R Z5669 u100 100) u120 120),Z1105,Z1105⟩,⟨(R (R Z2162 u46 46) u58 58),Z7386,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3378⟩,⟨⟨(R u75 Z579 75),(R Z5162 u120 120),(R u75 Z579 75),(R u75 Z579 75)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6718,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2402,Z7552,Z2402,Z2402⟩,Z3649⟩,⟨⟨(R u32 Z777 32),Z5288,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1729,Z6858,Z1729,Z1729⟩,⟨Z2644,Z7719,Z2644,Z2644⟩,Z3881⟩⟩,⟨⟨⟨Z270,(R Z4845 u100 100),Z270,Z270⟩,⟨(R u28 Z990 28),(R Z5448 u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2007 71),Z7071,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2939 57)⟩,⟨⟨Z452,Z5068,Z452,Z452⟩,⟨(R u7 Z1146 7),(R Z5722 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2217,Z7440,Z2217,Z2217⟩,Z3446⟩,⟨⟨Z629,Z5198,Z629,Z629⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6774,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2459,Z7604,Z2459,Z2459⟩,Z3713⟩,⟨⟨(R u65 Z847 65),Z5318,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,Z6875,Z1790,Z1790⟩,⟨Z2663,Z7780,Z2663,Z2663⟩,(R (R Z4501 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4880 u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1022 u92 92),Z5473,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2042,Z7139,Z2042,Z2042⟩,(R u57 Z3033 57)⟩,⟨⟨Z485,Z5091,Z485,Z485⟩,⟨(R u32 Z1197 32),(R Z5776 u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2242,Z7474,Z2242,Z2242⟩,Z3501⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5218,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),Z6798,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2542 121),Z7634,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3759⟩,⟨⟨Z895,(R Z5359 u100 100),Z895,Z895⟩,⟨Z1828,Z6895,Z1828,Z1828⟩,⟨(R u54 Z2729 54),Z7799,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z4751⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4781 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z950,Z5391,Z950,Z950⟩,⟨(R (R Z1919 u69 69) u97 97),Z6960,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7828,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4944,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1073 u69 69),Z5545,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u121 Z2115 121),Z7364,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3322⟩,⟨⟨(R u28 Z558 28),Z5144,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 Z1276 121),(R (R Z5840 u112 112) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7508,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3595⟩,⟨⟨(R u71 Z740 71),Z5271,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6834,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2613,Z7698,Z2613,Z2613⟩,Z3830⟩⟩,⟨⟨⟨Z184,Z4804,Z184,Z184⟩,⟨(R u28 Z978 28),Z5421,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7016,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2875 u120 120) u127 127),Z7849,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z5031,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5677 u100 100) u120 120),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7391,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3386⟩,⟨⟨Z590,(R Z5169 u120 120),Z590,Z590⟩,⟨(R u28 Z1346 28),Z6729,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2408,Z7563,Z2408,Z2408⟩,Z3661⟩,⟨⟨(R Z805 u96 96),(R Z5294 u112 112),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z6863,(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,⟨Z2648,Z7723,Z2648,Z2648⟩,Z3885⟩⟩,⟨⟨⟨Z293,Z4859,Z293,Z293⟩,⟨Z1002,Z5455,Z1002,Z1002⟩,⟨(R u71 Z2016 71),Z7076,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2955 121)⟩,⟨⟨Z460,(R Z5076 u100 100),Z460,Z460⟩,⟨(R u71 Z1161 71),(R Z5740 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u75 Z2222 75),Z7454,(R u75 Z2222 75),(R u75 Z2222 75)⟩,Z3454⟩,⟨⟨Z644,Z5202,Z644,Z644⟩,⟨Z1461,Z6782,Z1461,Z1461⟩,⟨(R (R Z2475 u46 46) u64 64),Z7612,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3719⟩,⟨⟨(R u65 Z854 65),Z5322,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),Z6879,(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,⟨Z2669,Z7784,Z2669,Z2669⟩,Z4603⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4889,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1046,Z5477,Z1046,Z1046⟩,⟨Z2053,Z7159,Z2053,Z2053⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z491 u66 66),(R Z5095 u112 112),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1209,Z5790,Z1209,Z1209⟩,⟨Z2247,Z7478,Z2247,Z2247⟩,Z3517⟩,⟨⟨Z689,(R Z5248 u100 100),Z689,Z689⟩,⟨(R u32 Z1559 32),Z6802,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R Z2556 u97 97),Z7653,(R Z2556 u97 97),(R Z2556 u97 97)⟩,Z3764⟩,⟨⟨Z908,Z5369,Z908,Z908⟩,⟨Z1832,Z6899,Z1832,Z1832⟩,⟨Z2758,Z7803,Z2758,Z2758⟩,(R Z4756 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4761 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z916 u66 66),Z5376,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1837,Z6927,Z1837,Z1837⟩,⟨(R (R Z2769 u118 118) u125 125),Z7810,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4905,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1051,(R Z5485 u120 120),Z1051,Z1051⟩,⟨(R (R Z2079 u100 100) u120 120),Z7299,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u124 Z3105 124)⟩,⟨⟨(R u75 Z526 75),Z5111,(R u75 Z526 75),(R u75 Z526 75)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5802,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2257,Z7485,Z2257,Z2257⟩,Z3545⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5254 u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1591,Z6811,Z1591,Z1591⟩,⟨(R u54 Z2579 54),Z7667,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4789,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u67 67),(R Z5398 u112 112),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1925,Z6976,Z1925,Z1925⟩,⟨(R u63 Z2830 63),Z7834,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z364 71),Z4958,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1079,(R Z5574 u120 120),Z1079,Z1079⟩,⟨(R Z2131 u97 97),Z7373,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3355⟩,⟨⟨Z564,Z5152,Z564,Z564⟩,⟨Z1288,(R Z5854 u120 120),Z1288,Z1288⟩,⟨Z2339,Z7520,Z2339,Z2339⟩,Z3620⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z5278 u112 112),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1680,Z6850,Z1680,Z1680⟩,⟨Z2632,Z7705,Z2632,Z2632⟩,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4809,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z983,Z5426,Z983,Z983⟩,⟨(R u7 Z1987 7),Z7027,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2885⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z5058,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u7 Z1132 7),(R Z5693 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2194,Z7418,Z2194,Z2194⟩,Z3413⟩,⟨⟨Z611,Z5179,Z611,Z611⟩,⟨(R u75 Z1386 75),Z6739,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2440,Z7584,Z2440,Z2440⟩,Z3691⟩,⟨⟨Z811,Z5303,Z811,Z811⟩,⟨Z1768,Z6868,Z1768,Z1768⟩,⟨Z2656,Z7770,Z2656,Z2656⟩,Z4171⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4869 u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1012,Z5464,Z1012,Z1012⟩,⟨(R u71 Z2023 71),Z7089,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2963 121)⟩,⟨⟨Z470,(R Z5081 u112 112),Z470,Z470⟩,⟨(R u71 Z1171 71),Z5757,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u75 Z2228 75),Z7460,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3471⟩,⟨⟨Z652,(R Z5210 u100 100),Z652,Z652⟩,⟨Z1484,Z6788,Z1484,Z1484⟩,⟨Z2507,Z7620,Z2507,Z2507⟩,Z3737⟩,⟨⟨Z884,(R Z5337 u120 120),Z884,Z884⟩,⟨Z1821,Z6887,Z1821,Z1821⟩,⟨(R Z2691 u60 60),Z7789,(R Z2691 u60 60),(R Z2691 u60 60)⟩,(R Z4699 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4765 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z941,Z5382,Z941,Z941⟩,⟨Z1894,Z6940,Z1894,Z1894⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7815,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4912,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1058,Z5494,Z1058,Z1058⟩,⟨Z2083,Z7303,Z2083,Z2083⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R Z5129 u100 100),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u57 Z1242 57),(R Z5811 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2272,Z7495,Z2272,Z2272⟩,Z3551⟩,⟨⟨(R u7 Z714 7),(R Z5261 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6816,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2596,Z7675,Z2596,Z2596⟩,Z3800⟩⟩,⟨⟨⟨Z158,Z4793,Z158,Z158⟩,⟨Z970,Z5404,Z970,Z970⟩,⟨Z1951,Z6986,Z1951,Z1951⟩,⟨(R u63 Z2842 63),Z7839,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z5005 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u54 Z1086 54),(R (R Z5665 u100 100) u112 112),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7383,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3373⟩,⟨⟨(R u75 Z574 75),Z5159,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6715,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7547,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3644⟩,⟨⟨(R u32 Z770 32),(R Z5285 u112 112),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1723,Z6854,Z1723,Z1723⟩,⟨Z2640,Z7712,Z2640,Z2640⟩,Z3868⟩⟩,⟨⟨⟨Z247,(R Z4840 u100 100),Z247,Z247⟩,⟨(R u28 Z987 28),(R Z5444 u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1995 7),Z7062,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u54 Z2894 54)⟩,⟨⟨Z440,Z5065,Z440,Z440⟩,⟨(R u7 Z1141 7),(R (R Z5702 u100 100) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2212 u11 11),Z7435,(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3441⟩,⟨⟨Z623,(R Z5187 u120 120),Z623,Z623⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6770,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7601,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3708⟩,⟨⟨(R u65 Z840 65),(R Z5315 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,Z6872,Z1787,Z1787⟩,⟨Z2660,Z7777,Z2660,Z2660⟩,(R Z4489 u100 100)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4877,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1019,Z5468,Z1019,Z1019⟩,⟨Z2032,Z7112,Z2032,Z2032⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z478,(R Z5085 u120 120),Z478,Z478⟩,⟨Z1182,(R Z5770 u112 112),Z1182,Z1182⟩,⟨(R u75 Z2234 75),Z7469,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3495⟩,⟨⟨Z663,Z5214,Z663,Z663⟩,⟨(R (R Z1496 u94 94) u125 125),Z6793,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2522 57),Z7625,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3756⟩,⟨⟨Z891,(R Z5355 u100 100),Z891,Z891⟩,⟨Z1825,Z6892,Z1825,Z1825⟩,⟨(R u124 Z2707 124),Z7794,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z4736⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z4774,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,⟨Z945,Z5386,Z945,Z945⟩,⟨Z1900,Z6952,Z1900,Z1900⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7825,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4921,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1067,(R Z5500 u120 120),Z1067,Z1067⟩,⟨(R u57 Z2095 57),Z7337,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3318⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z5138,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u121 Z1270 121),(R Z5832 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2295,Z7505,Z2295,Z2295⟩,Z3589⟩,⟨⟨(R u71 Z733 71),(R Z5265 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6831,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R Z2610 u122 122),Z7679,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3824⟩⟩,⟨⟨⟨Z164,Z4799,Z164,Z164⟩,⟨(R u28 Z975 28),(R Z5412 u120 120),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7005,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2872 u120 120) u127 127),Z7846,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z387,(R Z5022 u112 112),Z387,Z387⟩,⟨Z1108,(R (R Z5673 u100 100) u112 112),Z1108,Z1108⟩,⟨Z2164,Z7387,Z2164,Z2164⟩,Z3382⟩,⟨⟨(R u75 Z581 75),Z5166,(R u75 Z581 75),(R u75 Z581 75)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6719,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2403,Z7557,Z2403,Z2403⟩,Z3651⟩,⟨⟨Z780,(R Z5289 u120 120),Z780,Z780⟩,⟨Z1735,Z6859,Z1735,Z1735⟩,⟨Z2645,Z7720,Z2645,Z2645⟩,Z3882⟩⟩,⟨⟨⟨Z287,(R (R Z4846 u100 100) u120 120),Z287,Z287⟩,⟨Z997,(R Z5449 u100 100),Z997,Z997⟩,⟨(R u71 Z2010 71),Z7073,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2945 57)⟩,⟨⟨Z453,Z5069,Z453,Z453⟩,⟨(R u7 Z1148 7),(R Z5732 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u75 Z2219 75),Z7441,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3447⟩,⟨⟨Z631,Z5199,Z631,Z631⟩,⟨(R (R u28 Z1418 28) u60 60),Z6775,(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨Z2461,Z7606,Z2461,Z2461⟩,Z3715⟩,⟨⟨(R u65 Z849 65),Z5319,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,Z6876,Z1791,Z1791⟩,⟨Z2664,Z7781,Z2664,Z2664⟩,(R (R Z4503 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4883 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1023,(R Z5474 u112 112),Z1023,Z1023⟩,⟨Z2044,Z7146,Z2044,Z2044⟩,(R u124 (R u121 Z3046 121) 124)⟩,⟨⟨(R Z487 u66 66),Z5092,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨Z1198,Z5779,Z1198,Z1198⟩,⟨Z2243,Z7475,Z2243,Z2243⟩,Z3503⟩,⟨⟨Z679,(R Z5219 u120 120),Z679,Z679⟩,⟨Z1553,Z6799,Z1553,Z1553⟩,⟨(R u121 Z2544 121),Z7636,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3760⟩,⟨⟨Z897,(R (R Z5360 u100 100) u120 120),Z897,Z897⟩,⟨Z1829,Z6896,Z1829,Z1829⟩,⟨Z2735,Z7800,Z2735,Z2735⟩,Z4752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4784,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z952,Z5392,Z952,Z952⟩,⟨(R (R Z1920 u69 69) u97 97),Z6965,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7829,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4945 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1074 u69 69),(R Z5548 u120 120),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 Z2119 121),Z7366,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3326⟩,⟨⟨(R u28 Z560 28),(R Z5145 u120 120),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1277 121),(R Z5843 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7513,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3596⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z5272,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u1 Z1663 1),Z6835,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2619,Z7699,Z2619,Z2619⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4805,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u28 Z979 28),Z5422,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1977,Z7022,Z1977,Z1977⟩,⟨(R (R Z2876 u120 120) u127 127),Z7850,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5036 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5682 u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7392,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3388⟩,⟨⟨(R Z598 u92 92),(R Z5172 u112 112),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1350 28),Z6732,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u63 Z2411 63),Z7572,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3663⟩,⟨⟨(R (R Z807 u96 96) u112 112),(R (R Z5295 u112 112) u120 120),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),Z6864,(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,⟨Z2649,Z7727,Z2649,Z2649⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4861 u112 112),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1003,Z5456,Z1003,Z1003⟩,⟨(R u71 Z2018 71),Z7077,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2956 121)⟩,⟨⟨Z461,Z5077,Z461,Z461⟩,⟨(R u71 Z1163 71),(R Z5744 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2223,Z7455,Z2223,Z2223⟩,Z3456⟩,⟨⟨(R Z646 u69 69),Z5203,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1464,Z6784,Z1464,Z1464⟩,⟨(R (R Z2477 u46 46) u64 64),Z7613,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3722⟩,⟨⟨(R u65 Z856 65),Z5323,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z6880,(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,⟨Z2672,Z7785,Z2672,Z2672⟩,Z4631⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4890,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1047,(R Z5478 u120 120),Z1047,Z1047⟩,⟨Z2054,Z7162,Z2054,Z2054⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z492 u66 66),Z5096,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1220,(R Z5793 u120 120),Z1220,Z1220⟩,⟨Z2249,Z7479,Z2249,Z2249⟩,Z3519⟩,⟨⟨(R Z699 u94 94),(R Z5249 u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z6804,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2560,Z7654,Z2560,Z2560⟩,Z3776⟩,⟨⟨(R Z911 u66 66),(R Z5370 u120 120),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1833,Z6900,Z1833,Z1833⟩,⟨Z2761,Z7804,Z2761,Z2761⟩,Z4757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30542 ok30542)
