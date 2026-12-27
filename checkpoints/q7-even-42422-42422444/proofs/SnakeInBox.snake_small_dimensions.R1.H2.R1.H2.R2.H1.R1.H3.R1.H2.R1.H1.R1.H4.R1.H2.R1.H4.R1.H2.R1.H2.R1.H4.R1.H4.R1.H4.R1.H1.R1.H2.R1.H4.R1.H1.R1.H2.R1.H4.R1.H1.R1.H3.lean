import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s20724 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126450683084811) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 136347495694420) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12396716465226540220432) (lf 3227907)) (node (node (lf 1155085) (lf 102260219002904) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 6125057697579801018376) (lf 12819226791) (lf 12819226791)) (lf 14967005339) (lf 3227975)) (node (node (lf 14161191059) (lf 131948912214044) (lf 14161191059) (lf 14161191059)) (node (lf 991257) (lf 7305676342096147333132) (lf 991257) (lf 991257)) (lf 1908841) (lf 3424633)) (node (node (lf 2214846491) (lf 1035926877187604532) (lf 2214846491) (lf 2214846491)) (node (lf 14027382981) (lf 8560262112390119358490) (lf 14027382981) (lf 14027382981)) (lf 62129722695761) (lf 98965106884660))) (node (node (node (lf 1335431) (lf 1080990361923141643) (lf 1335431) (lf 1335431)) (node (lf 7046733833) (lf 9150666050922397696102) (lf 7046733833) (lf 7046733833)) (lf 12544308436063486623764) (lf 3293455)) (node (node (lf 647215) (lf 131948912214040) (lf 647215) (lf 647215)) (node (lf 3959840803) (lf 8560036922513145774088) (lf 3959840803) (lf 3959840803)) (lf 1585320401457250336) (lf 3375445)) (node (node (lf 12080816260) (lf 6863008545114027376684) (lf 12080816260) (lf 12080816260)) (node (lf 4094124077) (lf 6125012668180596998164) (lf 4094124077) (lf 4094124077)) (lf 1925227) (lf 3441023)) (node (node (lf 14966579355) (lf 8486340043499488362550) (lf 14966579355) (lf 14966579355)) (node (lf 15638077577) (lf 8781442903887011250214) (lf 15638077577) (lf 15638077577)) (lf 811091) (lf 100061195714571))) (node (node (node (lf 4630814725) (lf 126450682527768) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 999910175803162698) (lf 1417261) (lf 1417261)) (lf 122610110881943) (lf 3440925)) (node (node (lf 7600842271574581133446) (lf 1117019159478976536) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12148162724) (lf 8191291192222633558024) (lf 12148162724) (lf 12148162724)) (lf 107598678076773038304280644) (lf 3440993)) (node (node (lf 18143619768341) (lf 8855491092258906521644) (lf 18143619768341) (lf 18143619768341)) (node (lf 12752126112) (lf 6494019607249497178132) (lf 12752126112) (lf 12752126112)) (lf 7315742821) (lf 117656804573208)) (node (node (lf 3422871587) (lf 100062269800502) (lf 3422871587) (lf 3422871587)) (node (lf 44535388921869) (lf 8781560015069509140550) (lf 44535388921869) (lf 44535388921869)) (lf 991351) (lf 102259682131979))) (node (node (node (lf 1122439) (lf 98962489376792) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 5903633718300100444168) (lf 3288719399) (lf 3288719399)) (lf 48934106603545) (lf 3424565)) (node (node (lf 10805715081) (lf 1116991671687872540) (lf 10805715081) (lf 10805715081)) (node (lf 135802505322647) (lf 7969660049559096819724) (lf 135802505322647) (lf 135802505322647)) (lf 131407277777095) (lf 3457387)) (node (node (lf 5972893705) (lf 1053941275965358132) (lf 5972893705) (lf 5972893705)) (node (lf 15235375299) (lf 8560145016600784257046) (lf 15235375299) (lf 15235375299)) (lf 110620845065368920025317422) (lf 98965375057948)) (node (node (lf 99517413499013) (lf 1116994970223149114) (lf 99517413499013) (lf 99517413499013)) (lf 7449731143) (lf 13872496543863466164312) (lf 126452897726548)))) (node (node (node (node (lf 286731) (lf 136348502524000) (lf 286731) (lf 286731)) (node (lf 7046750245) (lf 1035945568885309526) (lf 7046750245) (lf 7046750245)) (lf 131955422773392) (lf 3482023)) (node (node (lf 81000834017446539126980612) (lf 1035930175722176536) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703085) (lf 7231862342004387381256) (lf 7583703085) (lf 7583703085)) (lf 1826911) (lf 3195211)) (node (node (lf 12013756563) (lf 128649974808604) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 8560181039900245147660) (lf 34638576050203) (lf 34638576050203)) (lf 66528037642343) (lf 3187075)) (node (node (lf 2080595991) (lf 1053941275965554740) (lf 2080595991) (lf 2080595991)) (node (lf 14564335815) (lf 6494001601647080685604) (lf 14564335815) (lf 14564335815)) (lf 13577312605488510795824) (lf 98965106982964))) (node (node (node (lf 1335443) (lf 1080992560946429963) (lf 1335443) (lf 1335443)) (node (lf 860169) (lf 936825696159399948) (lf 860169) (lf 860169)) (lf 48934106587207) (lf 3227925)) (node (node (lf 1302673) (lf 1035945568885194776) (lf 1302673) (lf 1302673)) (node (lf 12148170915) (lf 7231889363602151653384) (lf 12148170915) (lf 12148170915)) (lf 6913040483) (lf 3490133)) (node (node (lf 84022336846697872777953286) (lf 8486322023603420708908) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094009373) (lf 6272613642368306118676) (lf 4094009373) (lf 4094009373)) (lf 13355938164705535279146) (lf 9059893259)) (node (node (lf 1318945) (lf 1116992771199696950) (lf 1318945) (lf 1318945)) (node (lf 1044949476048404616) (lf 8560199068592405823526) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 2023651) (lf 100064618610742))) (node (node (node (lf 13221568645) (lf 819749693805658136) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 5460866824533992112136) (lf 26941055082509) (lf 26941055082509)) (lf 122609976533143) (lf 3211553)) (node (node (lf 3288473613) (lf 819749693805658140) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 5534689831825006821388) (lf 1499191) (lf 1499191)) (lf 1892455) (lf 3375461)) (node (node (lf 2214797335) (lf 819754094670823476) (lf 2214797335) (lf 2214797335)) (node (lf 1441952) (lf 7674755343157132083220) (lf 1441952) (lf 1441952)) (lf 7584194637) (lf 9328918552)) (node (node (lf 15235063971) (lf 1035927976699265078) (lf 15235063971) (lf 15235063971)) (node (lf 12249124497688531386380) (lf 8781650087062056714310) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 974935) (lf 1035930178205564986))) (node (node (node (lf 1122313) (lf 1080962874132037656) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 7305586267904576503816) (lf 4228243499) (lf 4228243499)) (lf 66526963769429) (lf 3473723)) (node (node (lf 14027071633) (lf 100062001020956) (lf 14027071633) (lf 14027071633)) (node (lf 1107989974220161174) (lf 7674521151578461880332) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 131407143526567) (lf 3309935)) (node (node (lf 837756402512576650) (lf 98962758074420) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11953940561512599404548) (lf 8191291199919214952470) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 131407411994799) (lf 126450682527755)) (node (node (lf 98967590576260) (lf 1035945568885194828) (lf 98967590576260) (lf 98967590576260)) (lf 14966989007) (lf 16712122584) (lf 136348770959444)))) (node (node (node (node (lf 548899) (lf 126450683117579) (lf 548899) (lf 548899)) (node (lf 319497) (lf 126450683117664) (lf 319497) (lf 319497)) (lf 1761491) (lf 3326217)) (node (node (lf 253969) (lf 6711509016) (lf 253969) (lf 253969)) (node (lf 11879686289) (lf 6272640657369000624136) (lf 11879686289) (lf 11879686289)) (lf 14967038111) (lf 3391821)) (node (node (lf 29139004497941) (lf 6862999537914772619308) (lf 29139004497941) (lf 29139004497941)) (node (lf 11584834533905444192282) (lf 8560262104693537964044) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 7584161893) (lf 3416479)) (node (node (lf 6375596055) (lf 9150620987438333214772) (lf 6375596055) (lf 6375596055)) (node (lf 14564253833) (lf 8191102056431446442020) (lf 14564253833) (lf 14564253833)) (lf 132507191877809) (lf 1035926877187244043))) (node (node (node (lf 872488965) (lf 1117024658312331376) (lf 872488965) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 936833392740794394) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 52232641470535) (lf 3293463)) (node (node (lf 1433739) (lf 126450683084824) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 7453340364479616499720) (lf 12282388627) (lf 12282388627)) (lf 6913024035) (lf 3424599)) (node (node (lf 84023517546408279781031942) (lf 94564711497772) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732412989545260630046) (lf 6493992585651732906004) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 131407411765419) (lf 100064618266648)) (node (node (lf 10625473221738958618640) (lf 1035927976699134006) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1663051) (lf 8560226090190170095654) (lf 1663051) (lf 1663051)) (lf 1859763) (lf 1035927978913873974))) (node (node (node (lf 13221666949) (lf 94564442800152) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 6272523563778688778248) (lf 97318390292645) (lf 97318390292645)) (lf 8191327264458147414166) (lf 3227943)) (node (node (lf 5435957257) (lf 1116987273641295900) (lf 5435957257) (lf 5435957257)) (node (lf 3691307031) (lf 6124985642184786214924) (lf 3691307031) (lf 3691307031)) (lf 56631493189671) (lf 3506533)) (node (node (lf 5972893719) (lf 8855256909476329340980) (lf 5972893719) (lf 5972893719)) (node (lf 5033746499) (lf 6125057705276382412822) (lf 5033746499) (lf 5033746499)) (lf 7315497005) (lf 126450682494987)) (node (node (lf 12013887651) (lf 8855473083357955145782) (lf 12013887651) (lf 12013887651)) (lf 5436465227) (lf 7986667575) (lf 1116994970222805003))) (node (node (node (lf 106507) (lf 100061195714584) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 8559964864919107715080) (lf 7449600047) (lf 7449600047)) (lf 12691792317210438565912) (lf 3277119)) (node (node (lf 1543675923) (lf 102261292744732) (lf 1543675923) (lf 1543675923)) (node (lf 3691421721) (lf 6051252709085342334988) (lf 3691421721) (lf 3691421721)) (lf 131407143297191) (lf 3457393)) (node (node (lf 15944730714125) (lf 1116991671688134708) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736546106338197510) (lf 6051252716781923729434) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1080995317913600174) (lf 810742500255236140)) (node (node (lf 88859811120685952352403462) (lf 136347495727180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16040714443) (lf 208914994790460) (lf 1035945568885194763)))) (node (node (node (node (lf 1204357) (lf 136348770959460) (lf 1204357) (lf 1204357)) (node (lf 3288637449) (lf 1117019159478976612) (lf 3288637449) (lf 3288637449)) (lf 1728659) (lf 3162383)) (node (node (lf 385035) (lf 117653516222488) (lf 385035) (lf 385035)) (node (lf 1080961229026328720) (lf 7453232278088559411208) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 53332689952801) (lf 3178833)) (node (node (lf 83417800140907063963435012) (lf 810742497369554988) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 104466155389082) (lf 6124994653782087483412) (lf 104466155389082) (lf 104466155389082)) (lf 16175145191) (lf 3539325)) (node (node (lf 12819112095) (lf 837769591349788726) (lf 12819112095) (lf 12819112095)) (node (lf 15638143173) (lf 7969930278730879074340) (lf 15638143173) (lf 15638143173)) (lf 132507124760752) (lf 1116991672695062580))) (node (node (node (lf 1409392645) (lf 102258473926680) (lf 1409392645) (lf 1409392645)) (node (lf 129205167022243) (lf 936853183950094398) (lf 129205167022243) (lf 129205167022243)) (lf 103367511432038389123694614) (lf 3277083)) (node (node (lf 1695879) (lf 128649974808600) (lf 1695879) (lf 1695879)) (node (lf 4094074917) (lf 7674737322161552801800) (lf 4094074917) (lf 4094074917)) (lf 15772442819) (lf 3318163)) (node (node (lf 963857191810515078) (lf 94564711661612) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819292335) (lf 8191093040436098662420) (lf 12819292335) (lf 12819292335)) (lf 130857655943338) (lf 9328754712)) (node (node (lf 1335331) (lf 963870382527004726) (lf 1335331) (lf 1335331)) (node (lf 12175328513094792527882) (lf 8781695105466144456742) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 958565) (lf 1080963975187660854))) (node (node (node (lf 73735) (lf 837768490630152216) (lf 73735) (lf 73735)) (node (lf 95119165653132) (lf 5903624711100845686792) (lf 95119165653132) (lf 95119165653132)) (lf 9076798001593970114710) (lf 3260715)) (node (node (lf 9731940489) (lf 98962757812252) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841255) (lf 7231790286609372577804) (lf 105015642841255) (lf 105015642841255)) (lf 108203214782563847118798886) (lf 3424615)) (node (node (lf 5972893717) (lf 8633913994989921583156) (lf 5972893717) (lf 5972893717)) (node (lf 14161584323) (lf 8191102048734865047574) (lf 14161584323) (lf 14161584323)) (lf 62129856897071) (lf 136348502523928)) (node (node (lf 6778363941) (lf 1116994970222952506) (lf 6778363941) (lf 6778363941)) (lf 5302214727) (lf 16577781975) (lf 136347495530507))) (node (node (node (lf 1155211) (lf 1035927976698888216) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 8191047997842755108872) (lf 16040468655) (lf 16040468655)) (lf 1827027) (lf 3178821)) (node (node (lf 82814444134824463330082835) (lf 128649974611996) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8120623129) (lf 7305658327697637818380) (lf 8120623129) (lf 8120623129)) (lf 8781695141208057757862) (lf 3391859)) (node (node (lf 10477894764999764770828) (lf 8634040095779488186420) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15503843527) (lf 7674737332057157451802) (lf 15503843527) (lf 15503843527)) (lf 62129856946281) (lf 819754097288069172)) (node (node (lf 819750800901554310) (lf 117654455763028) (lf 819750800901554310) (lf 819750800901554310)) (lf 1712209) (lf 210014640521278) (lf 1117010364392734806))))) (node (node (node (node (node (lf 155653) (lf 126453166162016) (lf 155653) (lf 155653)) (node (lf 3288653861) (lf 136347495727188) (lf 3288653861) (lf 3288653861)) (lf 12396716473473078771728) (lf 3260675)) (node (node (lf 42333143932933) (lf 963872580610506776) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040452263) (lf 6272631650169745866760) (lf 16040452263) (lf 16040452263)) (lf 14966939803) (lf 3260743)) (node (node (lf 10403111059) (lf 136347495596060) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 8560054939110678544396) (lf 1531963) (lf 1531963)) (lf 62129454243941) (lf 3449251)) (node (node (lf 2214846487) (lf 1053941275965521972) (lf 2214846487) (lf 2214846487)) (node (lf 14564253893) (lf 6125057710773940551712) (lf 14564253893) (lf 14564253893)) (lf 62129454063665) (lf 98961684070411))) (node (node (node (lf 1204363) (lf 1117019160485757030) (lf 1204363) (lf 1204363)) (node (lf 401417) (lf 9150666053121420951658) (lf 401417) (lf 401417)) (lf 12544308434414017740820) (lf 3326223)) (node (node (lf 81605370723245044590002182) (lf 136347495596056) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959840787) (lf 8781397851398063046664) (lf 3959840787) (lf 3959840787)) (lf 12986944728738332016672) (lf 3391829)) (node (node (lf 47830836387863) (lf 819749695282135084) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124061) (lf 6272586620770541846548) (lf 4094124061) (lf 4094124061)) (lf 59930564976683) (lf 3473791)) (node (node (lf 12819095703) (lf 100062269636662) (lf 12819095703) (lf 12819095703)) (node (lf 15638143113) (lf 8560145025396877279270) (lf 15638143113) (lf 15638143113)) (lf 811059) (lf 100064886947894))) (node (node (node (lf 9463472261) (lf 131948911755288) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 999913474338046032) (lf 26941055131685) (lf 26941055131685)) (lf 135804250415303) (lf 3490077)) (node (node (lf 1187857) (lf 1117021358502264856) (lf 1187857) (lf 1187857)) (node (lf 12148162708) (lf 8191327221019652587528) (lf 12148162708) (lf 12148162708)) (lf 107598678076773038304280612) (lf 3490145)) (node (node (lf 1677910037) (lf 819754093328646196) (lf 1677910037) (lf 1677910037)) (node (lf 1556656) (lf 7674611227969055965204) (lf 1556656) (lf 1556656)) (lf 7315742797) (lf 117653515730955)) (node (node (lf 11208532131) (lf 1035927976699232310) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 8191291226307494019142) (lf 42336231399437) (lf 42336231399437)) (lf 8121147495) (lf 102260219002891))) (node (node (node (lf 1237127) (lf 98962757812248) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 6124994647185017716744) (lf 4228259887) (lf 4228259887)) (lf 66526963769431) (lf 3506485)) (node (node (lf 11879456905) (lf 837769590141796380) (lf 11879456905) (lf 11879456905)) (node (lf 135801968320663) (lf 8191020978444014092300) (lf 135801968320663) (lf 135801968320663)) (lf 131407277777063) (lf 3506539)) (node (node (lf 1269787) (lf 1080962874132234292) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 7674737329858134196246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 132507192090855) (lf 102258473926667)) (node (node (lf 98967590576290) (lf 9150639005135377612858) (lf 98967590576290) (lf 98967590576290)) (lf 7449862223) (lf 136905775456473) (lf 126450682986507)))) (node (node (node (node (lf 548875) (lf 136347495694347) (lf 548875) (lf 548875)) (node (lf 401447) (lf 1117010363385938006) (lf 401447) (lf 401447)) (lf 1728595) (lf 3178761)) (node (node (lf 79174300680324) (lf 1080966172666970136) (lf 79174300680324) (lf 79174300680324)) (node (lf 11879702701) (lf 7674584199774221926408) (lf 11879702701) (lf 11879702701)) (lf 6510338135) (lf 3244363)) (node (node (lf 14161240211) (lf 136347495727132) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 8781541968785162420236) (lf 32439015923739) (lf 32439015923739)) (lf 7584161895) (lf 3219847)) (node (node (lf 4228112411) (lf 1080962874132430900) (lf 4228112411) (lf 4228112411)) (node (lf 15638077639) (lf 7305658340891777351716) (lf 15638077639) (lf 15638077639)) (lf 13577312604388730732592) (lf 98962757812235))) (node (node (node (lf 1597587) (lf 1117021358502264843) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 999876090942701580) (lf 1400875) (lf 1400875)) (lf 52232775721031) (lf 3162391)) (node (node (lf 1433745) (lf 1080981565829988376) (lf 1433745) (lf 1433745)) (node (lf 12148170899) (lf 8560054936911655288840) (lf 12148170899) (lf 12148170899)) (lf 7181475939) (lf 3539285)) (node (node (lf 84023517438318590189256710) (lf 9150404810258172526636) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 7969714097152671875092) (lf 1564735) (lf 1564735)) (lf 13355929156955920744490) (lf 126452897726475)) (node (node (lf 53328528793629) (lf 963870381587464246) (lf 53328528793629) (lf 53328528793629)) (node (lf 1044953874094915720) (lf 8781559997477323096102) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 2023635) (lf 100062001020939))) (node (node (node (lf 10000375941) (lf 94563100622872) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307651620) (lf 5682227753418909384712) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 135804653068439) (lf 3244321)) (node (node (lf 5435957261) (lf 837764092583575580) (lf 5435957261) (lf 5435957261)) (node (lf 3691405335) (lf 5682263784414951669772) (lf 3691405335) (lf 3691405335)) (lf 61029942616135) (lf 3391845)) (node (node (lf 48930482233367) (lf 819754094939258932) (lf 48930482233367) (lf 48930482233367)) (node (lf 1597507) (lf 8560262109091584475156) (lf 1597507) (lf 1597507)) (lf 7584194605) (lf 9060515864)) (node (node (lf 11476983971) (lf 1080963973644058678) (lf 11476983971) (lf 11476983971)) (node (lf 12249124496039062568972) (lf 8560289163674697580624) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 974903) (lf 1053944574500093963))) (node (node (node (lf 9739988966106397196292) (lf 1116991671687872536) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449468971) (lf 7453160220494521352200) (lf 7449468971) (lf 7449468971)) (lf 53332287332377) (lf 3506491)) (node (node (lf 14027202705) (lf 100062269456412) (lf 14027202705) (lf 14027202705)) (node (lf 1107986125593821334) (lf 6051225687487578062860) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 127008828350631) (lf 3375473)) (node (node (lf 18143888236565) (lf 1035926877187506228) (lf 18143888236565) (lf 18143888236565)) (node (lf 13222035588) (lf 8191327228716233981974) (lf 13222035588) (lf 13222035588)) (lf 1080995317913796814) (lf 131948911755275)) (node (node (lf 1368103) (lf 126450683117644) (lf 1368103) (lf 1368103)) (lf 16040730831) (lf 136905708339416) (lf 117656804655190)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948912345099) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 860199) (lf 136347495727200) (lf 860199) (lf 860199)) (lf 14430134467) (lf 3244301)) (node (node (lf 385041) (lf 126450682920984) (lf 385041) (lf 385041)) (node (lf 16174686381) (lf 6494001586253917896712) (lf 16174686381) (lf 16174686381)) (lf 122609909481630) (lf 3440973)) (node (node (lf 46731190542357) (lf 810742496027377708) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911211163) (lf 8781695091172493295628) (lf 105015911211163) (lf 105015911211163)) (lf 8121032805) (lf 3441021)) (node (node (lf 6375858207) (lf 8855491096656953032756) (lf 6375858207) (lf 6375858207)) (node (lf 15637995657) (lf 8560036937906308562980) (lf 15637995657) (lf 15637995657)) (lf 132506789224625) (lf 1035926879670681652))) (node (node (node (lf 1409359877) (lf 94560953008152) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 936836691275677728) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 52232641372183) (lf 3326231)) (node (node (lf 1695883) (lf 131948912312344) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 8560145008904202862600) (lf 12550824099) (lf 12550824099)) (lf 15772475619) (lf 3490135)) (node (node (lf 118209782145171) (lf 1053936877918847020) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819325111) (lf 7305649324896429572116) (lf 12819325111) (lf 12819325111)) (lf 129207851638955) (lf 100059182202891)) (node (node (lf 87046200935750735069642768) (lf 1080963973643927606) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12175202411205714526218) (lf 8191327237512327004198) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1728691) (lf 1035927976698888203))) (node (node (node (lf 13221798021) (lf 94564711235608) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 6493884492663606050824) (lf 97318390243469) (lf 97318390243469)) (lf 9076798002144061571222) (lf 3260711)) (node (node (lf 3288604689) (lf 819754091852234780) (lf 3288604689) (lf 3288604689)) (node (lf 7986405399) (lf 6272559594774731063308) (lf 7986405399) (lf 7986405399)) (lf 61029808136231) (lf 3539301)) (node (node (lf 2214797333) (lf 9150404814656219037748) (lf 2214797333) (lf 2214797333)) (node (lf 6644359235) (lf 8560027923010472411158) (lf 6644359235) (lf 6644359235)) (lf 1957999) (lf 126453166161944)) (node (node (lf 15235113123) (lf 9150620988537844842550) (lf 15235113123) (lf 15235113123)) (lf 5436465223) (lf 16712130791) (lf 1116994971498381370))) (node (node (node (lf 221195) (lf 963870381587218456) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 8781325793804024987656) (lf 11879702699) (lf 11879702699)) (lf 12691900407449987498008) (lf 3309887)) (node (node (lf 1812111379) (lf 1053944574500093980) (lf 1812111379) (lf 1812111379)) (node (lf 8120623157) (lf 6125039685380314759180) (lf 8120623157) (lf 8120623157)) (lf 135805189808295) (lf 3482023)) (node (node (lf 33537051025421) (lf 963869282746941492) (lf 33537051025421) (lf 33537051025421)) (node (lf 12027736550504384708614) (lf 6125039693076896153626) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1080995317645164718) (lf 1035922479140667403)) (node (node (lf 100617059360931) (lf 1080992560946430028) (lf 100617059360931) (lf 100617059360931)) (lf 14966972615) (lf 7449862207) (lf 1035945571368353878)))) (node (node (node (node (lf 1335429) (lf 1053968763756265483) (lf 1335429) (lf 1335429)) (node (lf 7046832165) (lf 1080992560946430052) (lf 7046832165) (lf 7046832165)) (lf 46734814781461) (lf 3211535)) (node (node (lf 385031) (lf 6443139096) (lf 385031) (lf 385031)) (node (lf 3691421747) (lf 7674593206973476683784) (lf 3691421747) (lf 3691421747)) (lf 53332287299617) (lf 3211601)) (node (node (lf 10000416900) (lf 8633886968994110799916) (lf 10000416900) (lf 10000416900)) (node (lf 102816283967642) (lf 7674521155976508391444) (lf 102816283967642) (lf 102816283967642)) (lf 16712016103) (lf 3359103)) (node (node (lf 14966595743) (lf 837769591886659638) (lf 14966595743) (lf 14966595743)) (node (lf 14564237449) (lf 8560054953404329705510) (lf 14564237449) (lf 14564237449)) (lf 132506722107568) (lf 1116991672963498036))) (node (node (node (lf 2483134469) (lf 5637373976) (lf 2483134469) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 936857581996605510) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 119311441748167) (lf 3293467)) (node (node (lf 1433759) (lf 131948912345112) (lf 1433759) (lf 1433759)) (node (lf 4094074901) (lf 8191246156226359771144) (lf 4094074901) (lf 4094074901)) (lf 15772442787) (lf 3342687)) (node (node (lf 963870385950048390) (lf 1053936877919043628) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819292319) (lf 8560027921910960783380) (lf 12819292319) (lf 12819292319)) (lf 129207784521898) (lf 9060384792)) (node (node (lf 2617548835) (lf 8486466144289054965814) (lf 2617548835) (lf 2617548835)) (node (lf 15772246211) (lf 8560145030894435418160) (lf 15772246211) (lf 15772246211)) (lf 958549) (lf 1080963973643681803))) (node (node (node (lf 188423) (lf 98961147199512) (lf 188423) (lf 188423)) (node (lf 96768634421388) (lf 6051198663690790535176) (lf 96768634421388) (lf 96768634421388)) (lf 1777753) (lf 3309867)) (node (node (lf 10805715085) (lf 1035926877187244060) (lf 10805715085) (lf 10805715085)) (node (lf 100617327796375) (lf 7305577262904345001996) (lf 100617327796375) (lf 100617327796375)) (lf 131407277777123) (lf 3457383)) (node (node (lf 2214797321) (lf 9150422829054728552500) (lf 2214797321) (lf 2214797321)) (node (lf 15235326147) (lf 8560036930209727168534) (lf 15235326147) (lf 15235326147)) (lf 7584211023) (lf 136347495104523)) (node (node (lf 6778429477) (lf 1116994970223018042) (lf 6778429477) (lf 6778429477)) (lf 6375989323) (lf 16577781943) (lf 136348770959436))) (node (node (node (lf 1269899) (lf 1053942375476805656) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 6051252706886319079432) (lf 11745452199) (lf 11745452199)) (lf 1826971) (lf 3227973)) (node (node (lf 10134659219) (lf 6711574556) (lf 10134659219) (lf 10134659219)) (node (lf 434201) (lf 7453232280287582666764) (lf 434201) (lf 434201)) (lf 9076843046387410583718) (lf 3252619)) (node (node (lf 10478020867438799962124) (lf 8855401024664405458996) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 15503909063) (lf 8191246166121964421146) (lf 15503909063) (lf 15503909063)) (lf 62129856946257) (lf 819754097556504628)) (node (node (lf 1035923583015338118) (lf 1117010363385823316) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 62128917192783) (lf 210014103650366) (lf 1117010364661170262))))) (node (node (node (node (node (lf 548869) (lf 131950455947360) (lf 548869) (lf 548869)) (node (lf 319525) (lf 1035945568885276758) (lf 319525) (lf 319525)) (lf 16174948559) (lf 3318163)) (node (node (lf 42334217805837) (lf 102261024309272) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 6493992579054663139336) (lf 16040583343) (lf 16040583343)) (lf 14161633435) (lf 3293511)) (node (node (lf 12013723795) (lf 1117010363385823260) (lf 12013723795) (lf 12013723795)) (node (lf 33539064422427) (lf 7453376395475658784780) (lf 33539064422427) (lf 33539064422427)) (lf 66527500755045) (lf 3473785)) (node (node (lf 4228128799) (lf 1080962874132398132) (lf 4228128799) (lf 4228128799)) (node (lf 15637995717) (lf 8560036935707285307424) (lf 15637995717) (lf 15637995717)) (lf 13577312605488510992464) (lf 963869285364187188))) (node (node (node (lf 1335435) (lf 1117019159478976523) (lf 1335435) (lf 1335435)) (node (lf 860209) (lf 999873891919446024) (lf 860209) (lf 860209)) (lf 12544308436063486509076) (lf 3424531)) (node (node (lf 1187979) (lf 117654187327512) (lf 1187979) (lf 1187979)) (node (lf 12282405043) (lf 6494019600652427411464) (lf 12282405043) (lf 12282405043)) (lf 1585320401054597152) (lf 3424597)) (node (node (lf 47832447000599) (lf 819749695819005996) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074925) (lf 6051252713483388846100) (lf 4094074925) (lf 4094074925)) (lf 61030076604459) (lf 3506559)) (node (node (lf 14966579351) (lf 1035927976699068470) (lf 14966579351) (lf 14966579351)) (node (lf 1044953874766020804) (lf 7453376409769309945894) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 679987) (lf 963870384875814966))) (node (node (node (lf 10000343173) (lf 136347495137304) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 1071971068376105040) (lf 26941055131661) (lf 26941055131661)) (lf 122609976631495) (lf 3522845)) (node (node (lf 1140957193) (lf 1117024657037197336) (lf 1140957193) (lf 1140957193)) (node (lf 99517749035156) (lf 8560289124092278980616) (lf 99517749035156) (lf 99517749035156)) (lf 107598678076771388835266596) (lf 3514795)) (node (node (lf 48929945346069) (lf 819754093865517108) (lf 48929945346069) (lf 48929945346069)) (node (lf 1556640) (lf 8781415872393642328084) (lf 1556640) (lf 1556640)) (lf 7315742765) (lf 9060483096)) (node (node (lf 11476967587) (lf 1080963973644025910) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 8191327255104513048646) (lf 44535388872717) (lf 44535388872717)) (lf 8121147479) (lf 102261292744715))) (node (node (node (lf 1368199) (lf 1035926877187244056) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 6493929528659879837704) (lf 7449485359) (lf 7449485359)) (lf 53332287348761) (lf 3522869)) (node (node (lf 14026940553) (lf 100060658843676) (lf 14026940553) (lf 14026940553)) (node (lf 855784546461073558) (lf 8559955859918876213260) (lf 855784546461073558) (lf 855784546461073558)) (lf 128108608413863) (lf 3539307)) (node (node (lf 10404224882845061103626) (lf 1116991671688069172) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1613893) (lf 8191246163922941165590) (lf 1613893) (lf 1613893)) (lf 132507192090799) (lf 5100503051)) (node (node (lf 94569074278532) (lf 9150666026733141884986) (lf 94569074278532) (lf 94569074278532)) (lf 14027448523) (lf 136905708339416) (lf 136348502523988)))) (node (node (node (node (lf 286739) (lf 136348770959456) (lf 286739) (lf 286739)) (node (lf 3288653833) (lf 8634112172065223917654) (lf 3288653833) (lf 3288653833)) (lf 5839167571) (lf 3227913)) (node (node (lf 94567664820362) (lf 1116994970222805016) (lf 94567664820362) (lf 94567664820362)) (node (lf 132503030849709) (lf 8191093033839028895752) (lf 132503030849709) (lf 132503030849709)) (lf 12913153249393488019486) (lf 3342667)) (node (node (lf 7748434236364146507923) (lf 1117021358502264860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584834534455804051482) (lf 8560199054298754662412) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 8121032807) (lf 3375485)) (node (node (lf 6375596059) (lf 1116991671688265780) (lf 6375596059) (lf 6375596059)) (node (lf 14027382921) (lf 7674593222366639472676) (lf 14027382921) (lf 14027382921)) (lf 132507192074449) (lf 98965375451188))) (node (node (node (lf 1597603) (lf 1117021359777448042) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 936830094205911060) (lf 58827831877675) (lf 58827831877675)) (lf 52232775720983) (lf 3227927)) (node (node (lf 1695889) (lf 1117010363385823256) (lf 1695889) (lf 1695889)) (node (lf 12550856883) (lf 7969786148149640167432) (lf 12550856883) (lf 12550856883)) (lf 7181492323) (lf 3359063)) (node (node (lf 84023517546404981246148614) (lf 837764095402262572) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228341815) (lf 6125057704176870785044) (lf 4228341815) (lf 4228341815)) (lf 131407411962059) (lf 1879244811)) (node (node (lf 53328528777241) (lf 100062001266742) (lf 53328528777241) (lf 53328528777241)) (node (lf 1044953874766020744) (lf 7969930279830390702118) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 2023603) (lf 100064618643510))) (node (node (node (lf 11074117765) (lf 94563637493784) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238057828838834188) (lf 5903588682303826657288) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 135804116066455) (lf 3277089)) (node (node (lf 2214731785) (lf 94563637493788) (lf 2214731785) (lf 2214731785)) (node (lf 4228309031) (lf 5903624713299868942348) (lf 4228309031) (lf 4228309031)) (lf 61029942616103) (lf 3424613)) (node (node (lf 1677910025) (lf 8486322028001467220020) (lf 1677910025) (lf 1677910025)) (node (lf 4765294659) (lf 7674539171474529533974) (lf 4765294659) (lf 4765294659)) (lf 7315693645) (lf 9328951320)) (node (node (lf 12013854883) (lf 1116992771199893558) (lf 12013854883) (lf 12013854883)) (node (lf 12249124497688531337228) (lf 8781650092559614853200) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 7986798679) (lf 1053944576715079738))) (node (node (node (lf 79174032212100) (lf 837769590141796376) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243495) (lf 7969669054559328321544) (lf 4228243495) (lf 4228243495)) (lf 66526426865689) (lf 3522875)) (node (node (lf 7674638256168252833928) (lf 1116992771199516700) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107989974220062870) (lf 6125012663782550487052) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 135805726941383) (lf 3408241)) (node (node (lf 18143888236557) (lf 1053941275965423668) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630687883331) (lf 8560289131788860375062) (lf 56630687883331) (lf 56630687883331)) (lf 1080995317913796782) (lf 136347495137291)) (node (node (lf 6912598055) (lf 128649974808652) (lf 6912598055) (lf 6912598055)) (lf 13893198023) (lf 16712007896) (lf 117656804687958)))) (node (node (node (node (lf 1106053) (lf 131950724382820) (lf 1106053) (lf 1106053)) (node (lf 7046750217) (lf 1080990361923141728) (lf 7046750217) (lf 7046750217)) (lf 14430134419) (lf 3260685)) (node (node (lf 647185) (lf 131948912148504) (lf 647185) (lf 647185)) (node (lf 132503030833297) (lf 7010510420318724866056) (lf 132503030833297) (lf 132503030833297)) (lf 53332690018385) (lf 3457357)) (node (node (lf 46732801155093) (lf 810742496564248620) (lf 46732801155093) (lf 46732801155093)) (node (lf 104466155454634) (lf 5903633724897170210836) (lf 104466155454634) (lf 104466155454634)) (lf 8121098345) (lf 3473789)) (node (node (lf 10805829787) (lf 9150639001836842729524) (lf 10805829787) (lf 10805829787)) (node (lf 15638077637) (lf 7969786163542802956324) (lf 15638077637) (lf 15638077637)) (lf 132507124957392) (lf 1053941277911760948))) (node (node (node (lf 2483101701) (lf 98959536390168) (lf 2483101701) (lf 2483101701)) (node (lf 102816082665643) (lf 999887086058979360) (lf 102816082665643) (lf 102816082665643)) (lf 103367511432038939215151174) (lf 3195163)) (node (node (lf 1302663) (lf 136347495694360) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 8781505937789120135176) (lf 12550824083) (lf 12550824083)) (lf 15504007363) (lf 3342681)) (node (node (lf 118209782210711) (lf 1080958476085723180) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819325103) (lf 7674584206371291693076) (lf 12819325103) (lf 12819325103)) (lf 130857656139978) (lf 102258473893895)) (node (node (lf 10625756950164884619280) (lf 1116992771199762486) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 99740291179273090748661770) (lf 8560289140584953397286) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 135255098540210) (lf 1035927979182309430))) (node (node (node (lf 7231862348606289805445) (lf 1116987273641295896) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96768634470564) (lf 5534689829625983565832) (lf 96768634470564) (lf 96768634470564)) (lf 9076770979996205891734) (lf 3309863)) (node (node (lf 5436088337) (lf 837768490630152220) (lf 5436088337) (lf 5436088337)) (node (lf 30239992635415) (lf 6493920523659648335884) (lf 30239992635415) (lf 30239992635415)) (lf 65427854647335) (lf 3359079)) (node (node (lf 1677893641) (lf 837768493180338228) (lf 1677893641) (lf 1677893641)) (node (lf 13356277955) (lf 6494001593950499291158) (lf 13356277955) (lf 13356277955)) (lf 7584211051) (lf 128652189450264)) (node (node (lf 1351717) (lf 9150639002936354357302) (lf 1351717) (lf 1351717)) (lf 6376005711) (lf 16712130775) (lf 5637767179))) (node (node (node (lf 352267) (lf 100062001020952) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 5903651732698609958920) (lf 11879702695) (lf 11879702695)) (lf 16711885015) (lf 3350935)) (node (node (lf 1812127763) (lf 1116994970222805020) (lf 1812127763) (lf 1812127763)) (node (lf 450585) (lf 6272613637970259607564) (lf 450585) (lf 450585)) (lf 9076870068535266394310) (lf 3506545)) (node (node (lf 18143888187405) (lf 963869283015376948) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027736550504854511622) (lf 6272613645666841002010) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1076488969238724782) (lf 1116987273641295883)) (node (node (lf 127005875298467) (lf 1117024657037197388) (lf 127005875298467) (lf 127005875298467)) (lf 16040714439) (lf 210014640652382) (lf 1080981567373705302)))) (node (node (node (node (lf 1597573) (lf 1053968765970890854) (lf 1597573) (lf 1597573)) (node (lf 303113) (lf 1117021358502264932) (lf 303113) (lf 303113)) (lf 48933972254741) (lf 3244303)) (node (node (lf 385055) (lf 6711574552) (lf 385055) (lf 385055)) (node (lf 3959857203) (lf 7969741112153366380552) (lf 3959857203) (lf 3959857203)) (lf 1585320401457315920) (lf 3244369)) (node (node (lf 12080816274) (lf 8855247897879028072492) (lf 12080816274) (lf 12080816274)) (node (lf 855786745484361882) (lf 7969669061156398088212) (lf 855786745484361882) (lf 855786745484361882)) (lf 16712081641) (lf 3383707)) (node (node (lf 10671579287) (lf 837769592691966006) (lf 10671579287) (lf 10671579287)) (node (lf 15637979273) (lf 7969786164642314584102) (lf 15637979273) (lf 15637979273)) (lf 974947) (lf 837769590141796363))) (node (node (node (lf 4630618117) (lf 117653515763736) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 999907976779907142) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 119311441748119) (lf 3326235)) (node (node (lf 1695903) (lf 136347495727128) (lf 1695903) (lf 1695903)) (node (lf 3557072917) (lf 8781541966586139164680) (lf 3557072917) (lf 3557072917)) (lf 1053968771877191842) (lf 3375457)) (node (node (lf 963870386419851398) (lf 1080958476085919788) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 860289795624386718) (lf 7969741118750436147220) (lf 860289795624386718) (lf 860289795624386718)) (lf 1071985919098699946) (lf 5637341195)) (node (node (lf 2885984291) (lf 8855401025763917086774) (lf 2885984291) (lf 2885984291)) (node (lf 1053955576127045770) (lf 7674737355146901635140) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 958517) (lf 1116992772206690358))) (node (node (node (lf 319495) (lf 98961684070424) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 6124985639985762959368) (lf 1433647) (lf 1433647)) (lf 53332287348821) (lf 3457325)) (node (node (lf 11879456909) (lf 1053941275965161500) (lf 11879456909) (lf 11879456909)) (node (lf 105015642742935) (lf 7453151215494289850380) (lf 105015642742935) (lf 105015642742935)) (lf 128108608643239) (lf 3359083)) (node (node (lf 48930482233353) (lf 98962489573428) (lf 48930482233353) (lf 48930482233353)) (node (lf 13624729795) (lf 8781397859094644441110) (lf 13624729795) (lf 13624729795)) (lf 7584210991) (lf 136348770959384)) (node (node (lf 55528894341157) (lf 9150548933142830039098) (lf 55528894341157) (lf 55528894341157)) (lf 7449731147) (lf 16577650871) (lf 117656804573268))) (node (node (node (lf 1400971) (lf 1080963973643681816) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 6125039683181291503624) (lf 12819226795) (lf 12819226795)) (lf 1663131) (lf 3162439)) (node (node (lf 10403094675) (lf 126450682986524) (lf 10403094675) (lf 10403094675)) (node (lf 991285) (lf 8560036924712169029644) (lf 991285) (lf 991285)) (lf 9076870068535266164902) (lf 3375481)) (node (node (lf 10478020865789331144716) (lf 9150548929844295155764) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 127008023044291) (lf 7674755346455666966554) (lf 127008023044291) (lf 127008023044291)) (lf 62129856913489) (lf 837768490630152203)) (node (node (lf 1035927981061849222) (lf 126450683084884) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 62128917192781) (lf 3162371) (lf 9060515936))))) (node (node (node (node (node (lf 155659) (lf 131948912312331) (lf 155659) (lf 155659)) (node (lf 2617548809) (lf 1117010363385905238) (lf 2617548809) (lf 2617548809)) (lf 16174948497) (lf 3350935)) (node (node (lf 80999653353768227677749252) (lf 102261292744728) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 7010501413119470108680) (lf 1450033) (lf 1450033)) (lf 122059885199514) (lf 3342663)) (node (node (lf 14161207443) (lf 136347495694364) (lf 14161207443) (lf 14161207443)) (node (lf 34638576115739) (lf 7674737324360576057356) (lf 34638576115739) (lf 34638576115739)) (lf 7047274597) (lf 3506553)) (node (node (lf 6375612447) (lf 1116991671688233012) (lf 6375612447) (lf 6375612447)) (node (lf 13356277897) (lf 8781695102167609573408) (lf 13356277897) (lf 13356277897)) (lf 13577312605488510992432) (lf 963869282075574283))) (node (node (node (lf 1597579) (lf 1117019160754192486) (lf 1597579) (lf 1597579)) (node (lf 7046832137) (lf 666609718516678668) (lf 7046832137) (lf 7046832137)) (lf 1761367) (lf 3195157)) (node (node (lf 1187975) (lf 117654455762968) (lf 1187975) (lf 1187975)) (node (lf 12550840499) (lf 7010528434717234380808) (lf 12550840499) (lf 12550840499)) (lf 1859683) (lf 3473749)) (node (node (lf 47830836371475) (lf 819749696624312364) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094074909) (lf 6125039689778361270292) (lf 4094074909) (lf 4094074909)) (lf 13355938164705535475754) (lf 3539327)) (node (node (lf 14966841503) (lf 1080963973643862070) (lf 14966841503) (lf 14966841503)) (node (lf 972891882010476680) (lf 8191246172719034187814) (lf 972891882010476680) (lf 972891882010476680)) (lf 13651122103079349665842) (lf 963870381587218443))) (node (node (node (lf 11074084997) (lf 810742494416699416) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 1071978764957499486) (lf 24741897609229) (lf 24741897609229)) (lf 135804653068487) (lf 3178785)) (node (node (lf 2214731789) (lf 810742494416699420) (lf 2214731789) (lf 2214731789)) (node (lf 12148048020) (lf 8781695088973470040072) (lf 12148048020) (lf 12148048020)) (lf 107598678076773038304034852) (lf 3539297)) (node (node (lf 18143619768329) (lf 7896026217641687826484) (lf 18143619768329) (lf 18143619768329)) (node (lf 12752126112) (lf 7969786154746709934100) (lf 12752126112) (lf 12752126112)) (lf 7584194661) (lf 6442647563)) (node (node (lf 12013838499) (lf 1116992771199860790) (lf 12013838499) (lf 12013838499)) (node (lf 12249124497688531386436) (lf 8560289158177139441734) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 974951) (lf 1035930175722176523))) (node (node (node (lf 1630343) (lf 1053941275965161496) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 7010438362724686807048) (lf 3154468903) (lf 3154468903)) (lf 66526426882073) (lf 3359035)) (node (node (lf 11879587985) (lf 100061195714588) (lf 11879587985) (lf 11879587985)) (node (lf 1107989974220161190) (lf 8781316788803793485836) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 131407143526599) (lf 3285391)) (node (node (lf 12550627475) (lf 963869282075836468) (lf 12550627475) (lf 12550627475)) (node (lf 55531042086981) (lf 7674755344256643710998) (lf 55531042086981) (lf 55531042086981)) (lf 132507192058031) (lf 6442680331)) (node (node (lf 98967120789636) (lf 117654455763020) (lf 98967120789636) (lf 98967120789636)) (lf 14027448519) (lf 16712122600) (lf 136347495596043)))) (node (node (node (node (lf 548883) (lf 126452897726564) (lf 548883) (lf 548883)) (node (lf 7046832167) (lf 8855473100950141190230) (lf 7046832167) (lf 7046832167)) (lf 5839151123) (lf 3260681)) (node (node (lf 139275) (lf 6443073560) (lf 139275) (lf 139275)) (node (lf 16174686383) (lf 8560027915313891016712) (lf 16174686383) (lf 16174686383)) (lf 14967038159) (lf 3375437)) (node (node (lf 1220629) (lf 1117024657037197340) (lf 1220629) (lf 1220629)) (node (lf 11584825526706189451290) (lf 8191291194421656813580) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 66528037642341) (lf 3391869)) (node (node (lf 4228112407) (lf 8634112153373526245428) (lf 4228112407) (lf 4228112407)) (node (lf 15638143175) (lf 7969741127546529169444) (lf 15638143175) (lf 15638143175)) (lf 132507192074417) (lf 1035926879402246196))) (node (node (node (lf 7158066364012550996100) (lf 1117024657037197323) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 936831193717538838) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 48934106488855) (lf 3277079)) (node (node (lf 1302667) (lf 6711672856) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 8560081958509419560968) (lf 12282388643) (lf 12282388643)) (lf 6913024067) (lf 3408215)) (node (node (lf 84023517546408279848181766) (lf 9150422824656682041388) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228341791) (lf 6272631656766815633428) (lf 4228341791) (lf 4228341791)) (lf 131407411962027) (lf 98965106622488)) (node (node (lf 53328528777233) (lf 100062269702198) (lf 53328528777233) (lf 53328528777233)) (node (lf 1044953874766004360) (lf 8191291208715307974694) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 1859795) (lf 100062269456395))) (node (node (node (lf 11074183301) (lf 963864884028997656) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307602444) (lf 6051162634893771505672) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 9076798002144061571270) (lf 3211559)) (node (node (lf 3288473609) (lf 94564711235612) (lf 3288473609) (lf 3288473609)) (node (lf 4228309015) (lf 6051198665889813790732) (lf 4228309015) (lf 4228309015)) (lf 57731273252903) (lf 3457381)) (node (node (lf 48929945346057) (lf 8633895980591412068404) (lf 48929945346057) (lf 48929945346057)) (node (lf 5033730115) (lf 8191075027137100775446) (lf 5033730115) (lf 5033730115)) (lf 7315693613) (lf 126452897726488)) (node (node (lf 15235080355) (lf 8634112154473037873206) (lf 15235080355) (lf 15235080355)) (node (lf 1695823) (lf 8781695136252470034526) (lf 1695823) (lf 1695823)) (lf 7986798647) (lf 1080966172666970123))) (node (node (node (lf 1138699) (lf 100060658843672) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 8191029983444245594120) (lf 7449468967) (lf 7449468967)) (lf 66526963769369) (lf 3162431)) (node (node (lf 1204243) (lf 102261024309276) (lf 1204243) (lf 1204243)) (node (lf 450613) (lf 6272586616372495335436) (lf 450613) (lf 450613)) (lf 135805726941351) (lf 3441009)) (node (node (lf 33537319477275) (lf 1080962874132299828) (lf 33537319477275) (lf 33537319477275)) (node (lf 12027664488512300269574) (lf 8781695096670051434518) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 8855513644349823500462) (lf 136348770959388)) (node (node (lf 6912663591) (lf 131948912345164) (lf 6912663591) (lf 6912663591)) (lf 14966972619) (lf 892989) (lf 1035945571099918422)))) (node (node (node (node (lf 1138821) (lf 136347495727115) (lf 1138821) (lf 1138821)) (node (lf 401445) (lf 1080990361923141732) (lf 401445) (lf 401445)) (lf 1728707) (lf 3293453)) (node (node (lf 253963) (lf 136347495530520) (lf 253963) (lf 253963)) (node (lf 16174686353) (lf 7305658325498614562824) (lf 16174686353) (lf 16174686353)) (lf 53332690018337) (lf 3490125)) (node (node (lf 46732801187861) (lf 7896017206044386557996) (lf 46732801187861) (lf 46732801187861)) (node (lf 104466155454618) (lf 6051207677487115059220) (lf 104466155454618) (lf 104466155454618)) (lf 136905372803303) (lf 3506557)) (node (node (lf 10805829783) (lf 9150666023434607001652) (lf 10805829783) (lf 10805829783)) (node (lf 14027366537) (lf 8560081973902582349860) (lf 14027366537) (lf 14027366537)) (lf 132507124957360) (lf 1053941278180196404))) (node (node (node (lf 4630585349) (lf 100059182235672) (lf 4630585349) (lf 4630585349)) (node (lf 129205167038635) (lf 999895882152001584) (lf 129205167038635) (lf 129205167038635)) (lf 103367511432038939215151126) (lf 3244315)) (node (node (lf 1433735) (lf 126450683117592) (lf 1433735) (lf 1433735)) (node (lf 1482805) (lf 7305793433487435923464) (lf 1482805) (lf 1482805)) (lf 15504007331) (lf 3277151)) (node (node (lf 819742003734659206) (lf 1116987273641558060) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819325087) (lf 7969732111551181389844) (lf 12819325087) (lf 12819325087)) (lf 130857656139946) (lf 102258473893899)) (node (node (lf 10805821584) (lf 963870382258569270) (lf 10805821584) (lf 10805821584)) (node (lf 12175328513094859710474) (lf 8781650069469870669862) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 991349) (lf 1053942377691824182))) (node (node (node (lf 1105927) (lf 819754091852234776) (lf 1105927) (lf 1105927)) (node (lf 96768634470540) (lf 5682263782215928414216) (lf 96768634470540) (lf 96768634470540)) (lf 9076798002144061472918) (lf 3195179)) (node (node (lf 5436219409) (lf 98962489376796) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 7010429357724455305228) (lf 34638307581975) (lf 34638307581975)) (lf 108203214782563847118798918) (lf 3408231)) (node (node (lf 48929945329673) (lf 837768493448773684) (lf 48929945329673) (lf 48929945329673)) (node (lf 13624713411) (lf 7969741119849947774998) (lf 13624713411) (lf 13624713411)) (lf 7584211047) (lf 131950455947288)) (node (node (lf 3557138469) (lf 9150666024534118629430) (lf 3557138469) (lf 3557138469)) (lf 7449747535) (lf 16712130743) (lf 126450682920971))) (node (node (node (lf 614411) (lf 100062269456408) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 6051225685288554807304) (lf 12819243183) (lf 12819243183)) (lf 16644776150) (lf 3547567)) (node (node (lf 3422740499) (lf 6711509020) (lf 3422740499) (lf 3422740499)) (node (lf 991287) (lf 6272640659568023879692) (lf 991287) (lf 991287)) (lf 9076870068535266394278) (lf 3359091)) (node (node (lf 33537319477269) (lf 8486466143189543338036) (lf 33537319477269) (lf 33537319477269)) (node (lf 98531217821735768159698950) (lf 8560036932408750424090) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1974385) (lf 1116987274916986924)) (node (node (lf 127005875364007) (lf 117654187327572) (lf 127005875364007) (lf 127005875364007)) (lf 16040845519) (lf 210014640652350) (lf 1080981565829988363)))) (node (node (node (node (lf 1204359) (lf 1080990363466727526) (lf 1204359) (lf 1204359)) (node (lf 860197) (lf 1117024657037197412) (lf 860197) (lf 860197)) (lf 12544308436063486623812) (lf 3260687)) (node (node (lf 647199) (lf 126450682986520) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 8191102041038283653128) (lf 3959873587) (lf 3959873587)) (lf 1585320401457315872) (lf 3342673)) (node (node (lf 98966046916740) (lf 9150395803058917769260) (lf 98966046916740) (lf 98966046916740)) (node (lf 4094124085) (lf 6051225691885624573972) (lf 4094124085) (lf 4094124085)) (lf 136355549880550) (lf 3408255)) (node (node (lf 12819095707) (lf 837769592960401462) (lf 12819095707) (lf 12819095707)) (node (lf 15638143185) (lf 8560081975002093977638) (lf 15638143185) (lf 15638143185)) (lf 974931) (lf 100064618512438))) (node (node (node (lf 4630683653) (lf 6711115800) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 936859781019861066) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 122610110881991) (lf 3391773)) (node (node (lf 1695919) (lf 1080990361923141656) (lf 1695919) (lf 1695919)) (node (lf 93091568025196665124454420) (lf 8560199052099731406856) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 57731139018789) (lf 3408225)) (node (node (lf 7896026205551422750854) (lf 1116987273641754668) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819243169) (lf 8560036929110215540756) (lf 12819243169) (lf 12819243169)) (lf 7584194667) (lf 9328820248)) (node (node (lf 2886000675) (lf 9150548930943806783542) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 7674755370644922777670) (lf 44535388921925) (lf 44535388921925)) (lf 2023543) (lf 1116992772475125814))) (node (node (node (lf 581639) (lf 963869282075574296) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 7969660047360073564168) (lf 3288719403) (lf 3288719403)) (lf 66526426882133) (lf 3522861)) (node (node (lf 14026940557) (lf 1080962874132037660) (lf 14026940557) (lf 14026940557)) (node (lf 135802505322663) (lf 7674512144379207122956) (lf 135802505322663) (lf 135802505322663)) (lf 135805726957799) (lf 3391851)) (node (node (lf 5972959257) (lf 98962758008884) (lf 5972959257) (lf 5972959257)) (node (lf 14161633475) (lf 8560081966206000955414) (lf 14161633475) (lf 14161633475)) (lf 7449960551) (lf 98959536390155)) (node (node (lf 99517413499043) (lf 1116994970223116346) (lf 99517413499043) (lf 99517413499043)) (lf 6375989319) (lf 2039929) (lf 9060483156))) (node (node (node (lf 1663115) (lf 1116992771199516696) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 8191075019440519381000) (lf 16040452267) (lf 16040452267)) (lf 14967005387) (lf 3211591)) (node (node (lf 12013707411) (lf 128649974677532) (lf 12013707411) (lf 12013707411)) (node (lf 8120606745) (lf 8781397853597086302220) (lf 8120606745) (lf 8120606745)) (lf 9076870067985174806694) (lf 3408249)) (node (node (lf 1302559) (lf 98962758172724) (lf 1302559) (lf 1302559)) (node (lf 8486466157489704943750) (lf 8191291202118238208026) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 62129856716849) (lf 837768496066019380)) (node (node (lf 1035927981531652230) (lf 131948912312404) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 12396644407632502292496) (lf 3195139) (lf 126452897726560))))))
set_option maxRecDepth 524288 in
private def p20724 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x195632a83708c3b019430e460787b2181a386c3d518e11c2e03b8c7a8e1301dc648470384da320237dc05f18b51bce1ed8c488dd3060c65446e780ce3272370c18318f91b661e98c7e898b16e4262408980e20222117c075045d0596039816486e7017c1b9437180be0dc2043c071010d0ed603b83b486df017c1b7437780be0dda1bac05f06e907c602e81f08263016c098412b80b604aa096c05b025904be02d812e8253016c09443b380ee0eca1dbc077076d0f1e1fe83c6857f16f415f44258b761092211c5bb084510862dd8420846701d411943b980ee0ee220fc5bb083d131e2dc84c6898316e426044c38b72130a07cc70301f11b3638186d88d631c0c35846c58e061b32348c7110e1919de38886908c7f1c4431f46018df61802314c6fb0c51186638486188bfb1c242fe466d8cee19b2332c6770cc9197e33b865e8c8b19dc32246c38d8a1b0a359c6c50d651aa636286a88d2f1b1434b46438d8a190a36ec6f30dc11b6e37986da8d2b1bcc34a46cf8de61b3a2d3c71d0b4d1b5638e86dc8d771c7436a46758cea1aea35ac6750d691a7e33a869e8d731ae437446b78dce1ada326c6e70c9917fe38585fe8be31c642f8470f8e2e17c2386c70f0be11bde38685f08c4b1c542f846038e2617c22d3c6f70b4d03e631280f88027180c00946018c02004a2ffc5ff002517f62fe801299670c240c58269066130e607a805b1871319e0328c6680db01840364bff80fa2ffa600c07d180107e603281f8877b01fc1de420180ca08020fec06503f907ee03281fa83ff01940ff423f80fa08fa11dc07d047508f603e823c826f018c09b413d80c604f209fc063027d022e03c808a811b01e4046413b80c604ea09cc063027105a603d816897a301945e84cb1832e194e0318652995f12e4017462d88ea17542f240d980c6065c31640438086018406c4cad833606da1bfc06706fd19ce35c86728d1b19d43464cab808e2fda654c0f1028204a2653c02b06d5329603d81a11935328e0cb80c09943070c0f2465786f61152118c6570461327e32b82329913057c0da461f80ba3222051c61f0145327607583e70181326e0758c9987d20302316c137003201b230ec0590146016430e86fb0c5a04a416481f8992f01d462c4c958cfa182a303c05900ee181c6254c9398d606d2648c35118f5323e0758c8a991b19fc344c70b0d11322e03e82730181322616681f0852b0a540604c8781ce06da61ec0a3187a04aa642c2dd0679320e0328275018132060c5807301ea0b5c62c4c4b87a201646254c7f80b20dc2035c059000a01aa311c623014531f602c8147025531ee29283b897bb12645ee4c798c1a1a7263bc60706e9186630c80a28df31c4437c85a698eb01640354c7380b200dc0354c718932100a338c6e70ce130d600980a3186a17fa32dc6b90cb531be03181a5088204e233dc6fb0cf531b60e282568d0f19d4343461b8c36028a5eec0a308062f7430c4c2580ca3092635cc3f0c9531a60d4834498cf09d40fc4c658be21bfc388870e988b02a405a8c4498c70dec22c4c2584ea3092310c6210145318635986c50e491a8e38886a2983b172424585f8861b0a7c196830c8e371c7438d8c1c80db03840364c5f87d6030262ec22f0caf028c61a865681b303640364c5b837e134c0f846518df61942306c6fb0c19316602d80a3187a04c2333c71d0ccd315e05e833c97b7169c2f88bdb0ded31562fc8c538be22f6c38d4c5197aa1b22617c5a7185e1b22627c70b0cad181e34380a30c0e188a626c61d01451a1605183710c3a1a0637d86808cab195435c868498970d441b84c4986a210cc1bb4c4781ea30ea622c04500d9310e03f83e50181310661e80a2987730ec0514c3f8df618b261ec62d0df6187261dc61f17e204a2315c7090c5530b60518c2d0c1518e63738638987306240944c3780c201b231ac70b0c6919f6384867c986b1c2c30d4c33814630b43234c31867a09dc1a4465381f604da317c62f0dce194a324c62b0e12182a313c1b1023219243858626985f1c7437b46058c0a195236fc7110dbd07a632a80a30c0a18820f1c1e3003607a2616c7090c3130ae0548c2981560cf2613c065050230960e181f88de3019414081c303f5182630486f0984717042fb8bd797ae1782610c1cd039e16d260fc1ad093d30762e085f898370a941614c0f8be21284607870e983311d460bc5d70bd1305624f85bb081a1b0435284209827172c2fc4c118d46303e38886be981b175423a85e88d4b1c0c3524c0b8a2e30262e985e6980f14742f24c058d421ab638e86ac8cc31c0c330428f852e0a3c06044bd805200ac25e4c038ba211940928436980309f411d4bff84f608f25fec5f50b0a1c6c38e86ea8e03127438087030d81071e0e381c506352fee18b831b00fa071413e823c97f31124222810c97ef0184071806c8cdf1c243374bf5815a02f40db4bf38d062fc6373862e97df0a9c1604bed8b72131c5f5c5f10d9a1c0c3894be9838e07242da4be787ee03025f2c5d30bd52f8e0708197036d2f8607d811a97bf19f45eec7090d31115e13c857288a3115c2d5845097b71c743864bd98dfe1b2e38886ca8497092c32ec5f10cba1bcc38a4bd78dfa2f5638e871a97a716bc2d584fb09ea0a0c0fc4bd1839609ec10043c78a920f1a2f0c5b70bc1) (ReplayFast.packedGroup 6 0x1940318b6505a22e9a691c45b0e8a35543988d230656304c38ac7150e49348e05a80a71a4535562eb85e6955f080c55744a38946353c6014d5383de1d3a602c437180a107a6a8c06500c60a941754d4f8d5a1af26a6cc37003607e2035c60f0d0601ac1b74d4b847e0ab418b453d896614f26a4c4e51a1132161408c84819309940648c4c9a8f30840fc4d4584ce07c2028c05106d5350e0c781309a830fc42968361077923ee6a08d43107e045447d4d438222045c44e4d4190c6236408989689a7f018c09c8023018134f603281fb004a03022e1c5c30bc134ee2ee85b48e3b0eac38e83ae988312ac26044c58332310220dc5a10836131269cc5dd089d1c4e38983c6994f00646534c7f80fe01f463f4d3786860a1c2c34d358d8a1bba699c6a10d5a10da698c07f00fa16a429d4d2f8226345a696c51d0bcd30d61a88c34969f04945a7815b14dd34ae01281f89a530ff438b4d2785320d22692c0b1015e029419e8d23836e0d12374ccc9093d004e00986e89a432f542fb4d1f858e043c2114d1d8d52107a68dc5c10bc101e603c807d0526095a32bc5d90cad3466592816d159d2ca62f8864502f92bd625584c295df01f45778af502da05c45944af595de01e403e8ad302d62bd268bc40d08c21082355c5d1024a11840898437180a1082332c6650d552dd626d85b49647189436784c095df01e403e807b15de2dd40ba8b2298a7314c2fb477b85ee0bf43bd4d158d521082673cce70c05344e676841e98cb16dc6324d11815e008c09b4d0f84f6072c0fd4d0d8c9204a20e9c2751a1107460e881d30b69342e35f849e9a13070c0fd4d07892602a42044c8d991a0ee2682c0eb0811340e269837481eb03d460a4d018b8e17da67fc0e719fb06640604cfb81ce066c0604cf984e6094467bc1c5047533d667a8aaf04222e7a388c0e10e2133d6112820b04462a8238dc5470dc91bf638d86fc99e712ac26243c187820efc56c4c95992a0dba678cae1029e2b22677c0e901b62b7a66ec4f104013326361870e98d303441e88c14988301f413e80c0987b03c407a8aca982b016c61e482580a600ba410c4b50bb616d240dc0ad015615c2408c25f037a090c1174801833a040c09f47f18306310409743158a4e0cac11583148fc70ccc15683148f8f1f1c28a851113191f1e4cb851313151ece13b833c8f232f542fa4773891604843a88769865631a23a8c45d18291b9625484c28dc7103422e84208dbb136435d86c88243103409044b988ba122c60e83c9893e05e636187248243117460e84210d4a1c8208ec12100320472037c07100e61da41e486e50dba191439184b906520c9c19187730f221f1c15382c3021e05e40d4834506920cac19982930f6601bc41085cb10361b1e2aa85f689730f2436386e287930f242f784b887930f24363c64300e21da4039817b19ba20021e4c7e30b760f2425c870e87931f8c3638751079217b441247518792209428e88110a8e2082363c8010bde1da403980710d8e05f408987508e570cac60e46c78ed2337432286c708b60f243f8882489733324037c7690e5601bc194832706461dcc3c887c7054e08dc16182c10636013c0ef80fd005e12e41dd853a8fe3127c23a848b0fe133b6354870e99d717542f44ce9854e0c6a672c6a30d9613042d0841e8a5314fc2944ce3854e0b12670c2a7058533462ee84588faf177417443c987920bf417b879118361eca295c6250dba14aa33bc5130bc118fe11b831a8a53155429443c99002043c668807700e2338437f863f0cee338c2f783c90fad338e039807119c5338667087e299bf1b543474cdd835a1d42668c7e3021e11a42e0807300ee01c403a8cdd09321da467284210b42337c2f086ff0dfa18fc36f8bd502fa17e42f78323065614ac3e38cd1103533963508bd519c9339e352842099cb06a42e085f906560d12671c17d0ed1338623485c119c1337623485c119ba1bfc670c5e119bf144c4084cdd821e01cc038863f02f21da214ac3fd0a920f22146c28d0529336e08b817c99b30a4c1a44cd7846e14da66ac6f7053a199c1874c6598ca1782669c2370629334619483270ee61e4411b8ccf854e0c52666c29d061d332640d8cc91021332e03b80711995332603b80751991332e1fe83c8999312ac2954cc780f2036c0604cc5833603a464c46f380b610cc3798bf30261330e25985349983098c65fc6210ce60cc265ec03706e2325664a8c749977067408181688ac315f42658560995f063c16b8128819703f40ca81688113032c01e83c5011112ee25d8cae89cf139c27685b499730b5c6594c9f80ea09a41848c9e996f0a941604cb587e60dfa654c1a5026d328e00c8c368c97018c65141b18362192c3068c74993b03140188c7486b70cdc060408786b6021a648c277034e326a309c1a70c2532062b9857118ff12cc29d4c7d89360ffa5f3c34d06dd2c3600883708c530fdc6384613850a2f9a08cc087023218a43094b05960a133c586401397e2004a635cbe903c906ce24b842d036631ac0954c7b886604c2638c2850ae5316e21384c906fd31262678c39869a0dc238ec3e706fd1c662a386908c2b2fac262435b8c2a19340d8435986b60d642da404581c2011461b47178e1e1c56361849c8e271a5c3874711808e30da176c14718710b9617285ad05d9)) (q (ReplayFast.packedGroup 6 0x1b722c9c5c70b2501ae068806a819301c40644c8587d2341a379c1910de515861f085608c0f03443034a7f8a8229fa2f2c05d0bc9301613a8d4c97ff06340b24bfb87c2340a5ebc27719fd1aae20686aa979f066c2494bcd8a92332a386c0d50e191c2e1ee870a8e130f6438446fb84d61bea526c05314990ece1e883b28fc309d43f04bcb832e04e25e4c1a319091c6e281871a978f0a0c66e4baf81b6022a5d6c31f17591ec626e87b0975b01cc03a8ccc97330ff424e4b95822a345a5c7c6ed0b0d2e2e28381d90a9e1b925b6c27503fd2d46014801903cd2c760e181fc963316cc1754ac5854e0c5a1b9c34d06e52b0e06f808c8adf0fc413f85310add2abe0df8d4494ff0d9c67949f394fe27cc2a4854713d927ce53f8a1b0a9a27ca53fc53f0a8615044f74a55864e0ca448f415982b2295253ac31b04a22fea52ec1170241295e24d8402949b0944525c1c503c912de25b802e919f17045eb85f4903f11a463243b3869e0efc1d9480f86360cf23fac53107791fbe0e58bfe8fc3138c0ff44bf808212fc1b447df8fbe231c0ed88ce8fbf075c0ec88d886c301fc03182e305b630842da8361005d15b60a784f505c6176409f456b8ad602fc2b647dd846e095236ec4a90e36155c36e47b18b5216bc610879f84ea07ea3c0ca5f029a2c723abc46108ca119c500474b8a9a130239dc73b0fbe118c3ee473b88d2117c3f547299992129235dc18301a63052063c175010f031c04346ad886604aa2f2c075037e17fa2c9c55709ad16460a5818303691566341868117e23134003812a89fb12ac2a084c289f32abc55044518d12193a21ac4a909810fee1fd820704322eb42c98b9c87f72e3c5cc820d0b262e520a7c4fd0b5213e20a2c5c10be903d60c480f480af015c52c8a4902da295a02bc057149a05c453a405782ea05ac5254033829e00cc6aa85e70ba62f3c3988d5700ae019410882291769015e03280610b222a7a019c033003e005408d40338a02053c0a2845b00ca018401984750a3a146c3a0873b0e9e1d5c3a5840d0952151c21086a70d9e1c6c260804100ae10d452e40338bca00cc02bc14f04221cec3a2814508a21ca4068850108b6015c23a851d0a3631d43a087570e961d3c305840d043a0fec25485cd0e361b2436886ad0d761b0c21b84d9093e15640c186188bcb051405c80b500ca018423a851b086a124c54f4435829e02e405a8061002a00843fa82050f5a124c2f2414f828a11d40a7429b80c601845d7414f829e1eb4031806505ca02e405a8493086a0a6c3a8c2fb0f090a6e00f8015023e1d440d4829a8ea3018c58a8a7e85370cac14d443585f61e2214dc2fb09721e020a7c7e10ea20514280845b08ea147428d8d231aa60a6c206814f0a8e0bd43d885cd0416081438d86c90d961ab4376843509a6161a3a8c14508ea019403180610fde298c0a1814905ea1ea43d287510f3d1ff62a386e88fdf0194031801f002a05340aa811b16311f860a2845107f2019c0308d5508ea0ea41b2814508b6018c2f385bf0ba62f3c3fe8bc90b221f84267814d16d91f863d887e10fde10340928c048b23018c0308a6f158a0b442c847fd80ce018c0308abb029a2d920a2cbcb02891fb6206841e828b0514032806115861ee61088bb2828b019c03281450f5a17a46758bc71796174c3a087f509462f342178ba68f5b175c6a845e583ce2a320a2cc17028a17542e987ed178e1fd20a2cc170bca356c0a2429b8f7207bc40f4157869a32f20a7c7ad03de203a0a2c50100ce018c00f80150fda1154205811f028a301c28d829a828b01940318061028a298c0ab8b18828b0194030814f028a297214dc7310e5e1d5c3a5874f0b7a0a6c2a381db09521b942e78c2e8fdb019c0328063002a00840f387ed0ffa1cbc3a581db16a210bc5c547fd802a00840f3806500c611943d487890ffa04940ed8b508fdb005401081e700ca018c03087410f0a1fb40ed8a81029e2d426adc51b0fea2edc2358d538fc207bc3cf4d238f4a07bc3f74bcf817202d42ea8492979b01940318b59179a085428d8b6c979b1fd42328bb78f5207bc3ff47f59aa61cc2251c06700c601845618a6f085e2aea228c4a300ce01940318061179611443fa8ac314de2a7c55d82d1085e305c3d247f5894617a42518bcb0bda174c031806708a202e405b80650a3a15cc1088bb3174e2d645db842f0fde155c3fa4bcb817202d40338063092617542088454978f2f1c05c80b500c605340b08b6b19d6124a5e3c0b9016a018c0308ceb09262b0c0a88a6e975f2c545d781531787052452a4baf80c62c540308a6194c2050c52c4b1582b605540a68b14969f07c4317813094ff018c0308a6f029229fa2c8c4cf0f61128e5a78bcd016a02e423a84931792348c22d80671aaa30242518baf178616441a480b5014e06da251c0b50172124c031806109452d3e5e680b5017211d42498d2308b6018c0308bc71aaa3024251c7b10ffe1f843f78b4f081a06a42514bc980ca018c0308a9f029a2d625e3c0b9016e019c03284c90ae62f0c5da8ba709962eda5e1cbc3178e13345e44bc3899e134c5e74baf80ce01945e58bc3099e2eba691c06300c20e7c5b4814d15812f3605c80b7016a348c6ad84c90a3a11d41cf85730eae124c2ab8bcc9ab7348c28d874e9ab31e4435e4d5780ce) (q (ReplayFast.packedGroup 6 0xca3ffc46502a91ee62f487f88947018c03084a30e8211bc0aa44a380c60184032846302aa2e9c3dc84a28e27152438947eb803e005408f45f981e2103c21b42f185e20bf42fc42f1816e0bc43c280b9016a124c2458809016e0bc43c2848b017202d424985f908c6019403180610ffe2a7c4118b588ef30cac3f582e50ef1208e0a6872e8fff1ffc3c785db05f11ffe2698d228bf30bc405b85f90f321e1439dc48b006506c606681b08bf302dc3ff82f116ba02e405a84930fca1fe439d806700ca018c5db8bb316d62f142fc871f0d462e543ac45f98b7e17e42fa82d709a61ef42ed8822976f1ffc17884768fff0bc405b87ff00652e9e24587408fff175c17787fe96bb122c3fc480980ce01940308abb04222e9a3ffc48b0f491fae0328063059e0b345ac42f397d61d2a178c5dd0baa0bcc178879885e7177417982f98ef20be439742f38bba0bcc17f87308f53019403187458b6216a417540b7816e1ea417a8744816f1ffc4048661016d1e261498596816f02dc3c482fb0e8902de05b87eb1812202417b87a914e7176c6a847eb8fd602dc26f8d510f520bdc28d8808816f1fac05c80b70ae5201614383428fd720143f588090fff0c043a247eb9a96019403180610ffe155c3f58aa316ba05343a247eb80661224033806500c601845db82110bae0bac5398abd0b6610cc66887ea9acf12a42a3871f0e421c8c36586cd0c12359a6a5c06700ca35ca39dc4270e761f9422e880883a309fc0e88d4a998313c46d84c959836079a36ec5c70db9197e2a0865e9883150462047fd8b721ff261dc05b18751b860c28cc08ab3016c2ac406b828e01ac5f886e1001e000c64a40f580e603d26c9c5b91b25379e2dc869085170a4414580c09bcb0aac1614cfb84f233ea37ec6fd1a35378e12d8259051608fa6f0c30105fa21726efc0bb017a15c26eec13305d5376e2d585ad021913be27785b48e2f122c38b4dd98ac614da6b1c5d91ac536d603d807d063534ee6da8d3a9baf0fa42494d3b882234ea6eac27304f214da536c2730475254e0ce81388f030bd417d895282ab1e040aa814314d9374e0ce8103026d374609580070c31373e149825a84fb09f411f4dcd8b8231926e5c525045d372617582e7034604e26e3c28103f5371621980f49b870a9469d4dc18bb636d42da4dbf85d636f608385b49b7717746b14db985520aac0174db5855e36d26dbc43d0b6936d6158802e9b630a0c0fd4d399a7217742d982e6999716f46654cf599ea08a411282131525327e2eb8c9e81ff03fc08085b4995317046d84c9f85620b9a1adc1bf193d0cd619a835a94370c9450d444f88aa32a42274db38b5a17a22fdcc510bf535ae3658d6a95eb172457a85f49b6317242e589be8bef1c7c2fb4c2f985e1c6a6d7c2f7128936b62ec85b5096f12d425b4c618d4210825ecc2f7060221d257acc61086d17862a085e09043104c41045e18bc22f6457a4d2188da117c45246eb9a421baa6d5c6c50d8136a628d862c87930f242fc4da78aaa14442fa8c5115e935662808c08980f175423a8c068cc3175c69645458cc214fc2a2854112791b4e2e485551ab2127a32fc4ab0a4d0936126865f0da536360f784d8926716e46c645438a8624ca6bbc5b91aed36966b684c69b470a0c6a34d33881a34ca6d0c0ad092536766ce849c8ddf1bbc2c341418282127a6cfc48b1ad1367636186f49b37070c27d4d998d221c7c2fa471587de0ef233cc2f7128517f60e2871486d317f433c83689af70dec6bd4d018bb60dec27d4c6982720b924b9cc6910c2119c4b94c6988de118c42f4319850e0d0215ac07b00fa0c62159c2b3056a00ba623c07718d11c56139823c85e31ef417887588abf016c62344ad8e2a17d218ac4ad0abe0c5468041458916118c38a8144919f122c23188ce9b2f146c6044be58a362f9250dc1dd17d925062458c1e92770ccc1a247918dee171c2ab848b0f211986330854b0a8e24ea330ca1b0a9e25022d1c6610b460afa380c7011a353656156831c9b27153c3484d1d9a3a1b426c8c54d06ce344a6c7c36719c9363619281dd1aed30160718c048fdf0ab43f183330bae1fbc1734d8b891617d26c4c5d705cd361e2ed82ea9a2716ec6894d858aa616522a1c5410a8527b61568333062d24ce4f6854f0a9a24ca4f6c93b0aa227b22a1c5450a8624c26c1c0850e1e1a5c1e54d81809a022a6bfc0df011535f628e85ec99db33b42124d7b8bb213d26bcc48b0dd135de25585411aeb2fac2614d738a36053a6b8c413005d256636a86ea91e723cc4ac4d6f840a13626b6c6a90da1143e28785869ad71bb42c24d698b8e155c2fa4d678e36161c10184d89acb00bc15a8d63882a16d26b0c2f71291357e07d82ea9abb10540998cd09ab70c044304d57932a0c044334d538d521c1c68d4d4d8aaa308a6a2c5571a011666149859891df0c7c19388ee8fe3016c3f84d23899e233a479c31f064e23ca683c53f143d340e17b885699ff1bfc2f04cf383520d02664c5b919913376149834299ab072c13d823e999b118c44c452b8b72150425583230a5533262a08cc899970c7c66a4cc9895614aa594c5bb064e045c5944a1d9446151c50e495784fe15c246cc957064623624acc9590646237265ec46908d621aa0d9c1870365327e0c58c9e8feb0fc43fa46dd8a06) (ReplayFast.packedGroup 6 0x2b8c2418aca89bf137c5ba484b8582306c40ec04f0235205642988038aa22242221c54d109510ee221843b0b691116222844718411fee22685b4878b0f143fd88cd022a231a3fdc111022624521e2c84d1066045c42343bf877e2d241e18ade877f0f141df8adc8fe7051c09747e987ea3304278802d06fd1f260c1842f025d1ede1e98a5681e303c461d477187ae1dc21b5c05306d51e4e1df877b0a4a1e3634d868907691dfe16486fa8ef70efc5d9477181a2100c63c8c748edf343c0e9825889ef174c2b184f68ec330542ac800f06dd15965b68d231bb113e627c8b9304522a0227cc21d043e2a8223cc84111fa045446d420989f2082423c856509f2082423c8a84841313e410d822104122a4a2b2c20f150114166ea85650b2d091e58a8bc314c104961fe84a4804f091c092877b004e01f43e487b70ec22bbc03c87710ede1dfc11687971bb21e3428287928f6f1f2460d82488edf009c03d876e8ef70bf4013476f93da1dea123c027048e145440a42478a26009a092c0af014a06da013c0af014a0494013880d048e06dc3ae87e908d61f243db81ad0edd1f26011801702351ede59581130edd091e03f807b08ee10ec21f8486804f049405980270a023564316837e848b091c1228b308a7b01fc03e853c8eef16b42d884f48ea7346458f45eb95e22dc40b88b2488f30854113822117110c761ec8c34824b08a409242b582e22bca124c7531a49090e12482b5149e090c52942b5848a091c5424125824a029400b8c36824b049423c8501056a355441342b5824a14042838d551031049623c81250a020c7415a84cf0bce209a15ac0b1016602bc03e807b0bd615d43e485b1101e0ad22f5c0b1004a080403f8a9900fa1f4c55184cb0a72207218ec5a90b5a02c40128201015e01f403d880f063a17ac3e487770f6d1f2603f807d0a751dde40e87cd099e0cb454a45eb9a2202c40128201016601f429085750bd61ddc3e984cf0f6a0cb43e447d3952214945514777954e149455a45eb81620094100807f156229ac54c8b2105ae1ed223cc7f3065602cc05880af00fe01f403d850108f2121c2d585af0b66104427a84fb101e32042f388030ff620343f4876f14ba1e6a23cc7f30a02299c05980af092611e42ec8c7f0bd602c4057807d00f629a42d8880f1b6a355403c88190fd21f6c41687d30eee0d9c1168aa894d302c401284fb1be616d2533c027002e0daa3f9cd590fe529463408370856b0ad469247f38162009403d87f30f362b143e98a510f7e34441968a6705a207e454a4a518fe61e6c40c85db054a0b9c28888311007005c65b807919411fce40c801700fa009403d82b70fe636543e981e703b62a1c53b830915051fce15b8819002e00943df82b50fa6079c19681db150d1d4e03e807b19d109265288a8304922a922f5c0b3014a009c00b840906d60ea2092c1251ab21d4a092c1250bd6141c40c47539032009c00b87db06d61fa41b38ab68bd714042f380b30162009469885d70aea080455e84cd152d049605980af0a02209c09285eb0baa200c24987f309162aea092c501015e008c23a875302721fcc53481251aaa1ed23eec2370fba380612c80dd011508e65f78ce1009e08e2287c5470a1d37fe24c8187036937f645a83fd112d25fe4bf89709ac3215c4388117106d25fe1b3896492730bf46b0491992fe076448c41d783b6075c49c4dfb846e1f8a6fcc903022a23826fbc46d114d159e2b385969b1b12cc29b4239846e08e40f245cf8b9e36325dbcbb716da165a6fac195190d33966728cfe9be70b640fc4cfb85520b025cfc3f719f52e5e1fb83ef198513e65cb84f9151d2e5e5cf820d040e2e5a5cfcb9304322e7a5d0c26b04ce097c5d0492d925a076c48845278aaa149a6ecc4b31bb12f062b18cc295db05d40b58aec9757070c16e828103f12e9613f823e964f16ec3484b2196422e942658baa9643133c2668bc094432b44590816d164d285e510850d0a26145450b4a219442287c2858a189443141c2888a209a5734ac0604df1806a31d20d8c183028e06c26f7c4e303f537b61a883d906e133ce1958cf29bd7021442a4de9834a04f25e1c15303522c545e14d7387ae0f845834d51830635426a9c1830292354664981289a97011c0f34d3790c2122c42f4d23839609ec0fc4c4581f6311409b49538206254a64cc3ed06ba0dfa63dc1e319423146152804f05852f1607d813a976f0a0c0ff49138bb20dec27f42ff85fe244a5d9c3d108012e9e180884a96d7103422f8d5308412d762aa8d6b09f92d662ab86e50e361b2c4abc32b0dda34da402c5ad05811b1e363832b100913de25984f69047154c6114809865607ac17347ff8db61c8a38dcd4518a21c6a3f5c3230d210d1e14983468beb1afc38f849d0afa17d2394c1ad06461ca23dcc1c303f112fe1df84be8f330f4c2178be68f1f039403081a719311e1603e827b01811de61ec835106dd128e0c88c7a85f314c44ab42f18c1e31d2019c7850066128c22d80b9016a124c17880b705fa122c3bc878f0f520be23bcc06500c61de23c7c48b00ce019437e850109f614343c7478580660bf43c247518966335a019c0330e821d44019c0330f321cee39d80b68f330bec3cc4033806602da251c0b9016a124c17880b700c601843f584a30f721ffc019c759174e)))) (q (q (ReplayFast.packedGroup 6 0x14c6848d5880a72a4457284e315ce014c56481a3034a184a029ca9115ca138c57384e515b60f847048e0715c6069c0cd80529c13292405d81f903863562029c0531599381e56d8433099205fc164812f0c661a1c55d4e05815202ec61b801b008e07ec5678e0389c62ad26ffc19702be2b326f9cae119e205740cb8acc9bdf056c56681971a3305345644c959592065c0ad8acc957710cc1ba47f1859e2b5a029ca4900a635620e6c17f04e20f840e6843315c606845658c3d00e630ea0e6c5590fe201d40058ad306ee1324687405395222b9452480cd0176070c0e68d491a122b6c26484e315ce0f840ab8ad900a63252548c2291491203e1138a488c272aa456b45ff84a20a620e6c1a9184a0d020dcc4e5024e2b9452481c304422b3a093c01b186d00860e58ad300ea070c5678ac90c260a042198ae3034e06e42648021039a2b740938adf01d62aea0e6c1f50396073414081a70906203a010cacf159210bc570843315c606e4012802101820fa41f78adf15ba049c5488a48824f0d4402f80351896181c33f81270bfd184e0e58ad303862b3c213802d004a00841358ae71a32184c571843315b613c46eac3f506fd34661358ae704be2b5468c81ce9ba30fbc5714a9781c630dc54b8ae49b2b074c6acc21d159d192e073864a9a7303440ad8dfe8f330e4c572404180820d3406a83d300be1a7434f86810f322f9c1b88ac9084e10ac2648ae31a1e06945698075037a09ac300862301de349409f4bb395ca126454144858f620b7c16c85b5073a2b641a682810f0a01b4566868b15ba0dc43418bf109092a4610f8a688fc30d441b845f3859e2b22036c0d900da2b9410f8225159e2b540238a90892b17cc57343738be62b5a070c39115b5036656888cd00db0e4c56d80e11b2a2b9c56b849515aa0e7413c83a315b22b843f08ad1059a01b406c8ac9085e063c6ac86330d0e0dcc5f383cf176501b603082e5032e01b400b8019173e34e409c47e18b1e138c3f08c170a3d36f61ce8ad89b2b0cfc24a8ad4952f011c54b4d73844a2b526acc42f02a204ba698c39115c131de1848164969f063c02d82d70012313462c8651001a07c2004c00700122d3a06bcd3101ae01d412e842709920dec56d805f18ed34c657383e106f62b6a692c183030a2b2416e8ad69a33138c57280ad015202ac0528d1914922e4c10d4d1989c608845724591820a36f20e7c0e3149203ac56f80ab04222b440e78d1903f5073e0718a4904222b44055859115b6073c0fd459181ce2b340718a4901d62b7c06180ad015201ac219843b884e124c57141cf8186038c52480eb15be039c566821115a207340e7802d028e02b41bf843b15c237c424d860f0c9a164268cc3d107a60f5456e8adb15c6111464c4d11850200a40848d110b6a36ec2ec82009a2300a414084e903f52f761ea8bdc99d32b7c0728cc18716328e5248ca1844e2b92647c1a7092532060718ad5072631f61128ae498f3148411f4c358d3a1a6461f8dd0980b01fc0138add15ca0e8456f8bc387261a2c56d4bb38992133c2b9858f15c92e4e03080e301812dd60c282630c3119c60c2807504d2028c3388cb306622dc6565830302d12d2603a826918992c861118ad4963f08a45724a5787a60f441ea83d715b62b745718ae700fe32645cf8a5715a92c561088ad095e708545724aa584c2099c56a8c8f15a52096141827915a2206e1058ad49003088c1148ad50f622b921acc35910491a2e06a835100be0f4403b8061154a2b5457888010d161a746268185030e060c0c08ad715c62b24565810310361edc6378ae0903701ec1e885770afe2b9c309881b15df14841dc4aa5954a2b8c1ce83c115b2038c06a83d1074630dc570801918fa1a7434087790f32109c56481a502712a961ce83c101aa0f4424c83ff0d3a1a04552877890031a043bc842715de06140c1818115ae2b24565880105ba1c52577caf100be01dc1e880d50c321a641d180d507a22b845778c7c95e3097412f826104ca2b4c5688ae7039637ba577c39d07812af61b884cf15c92aee10c8ad4956f070c5678ab5843e2b92558c3d715cd2a9e567821b84362b52408c0e315aa0e4c3c7c21b15c91e161ef878f15c5125624a871584162b4224ac0e115ce0a0c2718d090407085c56740e197c62b2410180e115a9080e1ce8ad907c22a9c1d18ae117ce1a0c5f88cab159e080c60282c9067e2b5c0a8818f025d080e1028ad081c3038461b80e1073a2b6455383e100c200740238acf04062b441d18ae107422f9c56f867f0d0215fc06b8c4f0d3a100420183bf092a2b8c0cd83ef0e2a1e14290881115a52aa62f98ae2954f109c5548ac9032e2a9a554c42f15452a9e0708ca302712a962158aa387462b8254bc21f159d2a4661281c319292a1e19f8ad69507035c2c1840294ef03041418a6b841e2b42534c3a315c9299e13f83f114c314c42ba448585920cfc56684850306052461e812894bb0e8456f478f87b20f4c56e8adf00fe1e3a076cacd01da06143098ad694af13c42708ad114a7083c5724a4f8446292248acd0f15a523f610c8ace8cab1954466c21315c919561ce8ad907260e8456d8d7309a60d3432a807504de134c37d83e105920364566839d15b20d3402e83a107462b7c570837101aa1a0434e8c4d18fa061c0c083bf10a7) (ReplayFast.packedGroup 6 0x3222033c49b00ce2b8c1ea81870e1a2a0c2bf8ae515ce138464c84270919019e56c849b00ce0e4c0768a4915ce00dc0ae857f0ee1019e1ae80670936116c1fc8ae5075e2a0c1eb8ae71a82156423f8acf008e111c6ea84ed09ce2fa46dc8d4a888f011c03384471a762fa45e38a6a81db126c0d480d107f2019c1438393070a292456c815d18e6183c308864d0d3e17dc03f80ed036917de06883f915ba0efc1e883fe8ab31e3c1c98219149112fe1fa805304f22e4c013879888e709e462f43b5819a057463a419387c2017c1358075076a064c2388ad6876b0f84135807508e612fc26983b4897f01d413583e108e6017c06886210c0a188c343805315760dd456484271b2a2b443bf813c88e7017c06886230d0e014c2648abb06ea2b242138139027a08745678c1b16a111c6068833f159a061c6198d38833b09d414c83ef033a2b74625867f0d12100c3848ad2880709446ac41b384d6372a0cec4c9033a29240d983b59b2a2b420d9c1ed033b014c0368acd180a1a2c56e83ef19062e4c568827909a62b9a0b7c55906dd03d61eb80f481b3014c12e826501b103d60c1805b01a2126c2be8c35080503665c98ad4817b181455740538f922b7c06880f515b6014c56880bd07aa2b8c0d281a70342066c5648ad715962b3416b80d91492051c176821517e22b9430783b481c331cc56c40d981ea2b6c698805315a21f2456f80bd07aa2b8c0d38ad7034a2b2416b819b159a068461e80d10936052c6a840bd8f922b7c068805315a205fc05e80d9159a3814524819d097e2b5c0d1819f034e2b245658c3d15c612640a480e115c210b40d98c15025605bc13786330d3e1ad438683ff08e611c42a48b270b8217da070ce05149203d407044bf8f922b7c06880bd1c0a29240ce80d9159a03d456d805315a201740bf826d0146193425f8ac9034a2b8c24c81b5072237fc57044bf80a62b4402e87c915be03440ce817f04da313432880f515b60b5c0f8800d072230ec248c14b15c106763e48adf01a203d456d805315a201cc04c8acb033a067c0d08ac915ae2b8c5a7842d1a610ed6639838515b103660298ad101b207b61088a4881a3034406a8ab4817b132407a8adb0f922b7c0298ad1017a02ec0f68a4900da2b341c9838707222b9456c8ae1099a126c57386ad01ea2b6c0298ad100ba05fc1da8c99084e12fc05186b70922123457144bf81ea2b6c1ae805315a2099c3fa8ad2876b1f2456f805315a201740bf80bb15ba0efc1a783ff0d3a1a6c34c867b0d12186425f83b504ce0984567852115a62b540e28251047907b6381805303da2b42381c0f515b6014c5688703119a298656c838515e523366f9805315a201740bf8c730c1607bc315861900e6001c5658129033a2b22381c0f515b6014c568838f15e51ab603a807715a6298456e40f58f922b7c0298ad100ba05fc05e80bb07a603d456481a3033a06940cb8ad715962b8c566826d00e6035462686810e0629245ee85770d5a10ac57088cd15ce29a4264857294d30dc410a834d15ca0e6456c48cd8f922b7c3818a4900a62b4402e80f51592065c56680d507a60674565807302fe068c56b826d189a18343408def09a631d400283708d5b014c56880f51592068c56b826d02fe067456580730f922b7c0cb8acd01aa0694571805d17ba15dc1e98c4d0d0202f405d86ac8e071f2456f83d301ea2b240ce8acb00e605fc0298ad100ba065c56680d503462b5c1368c4d0d02069457180bd01762f742bb82f915c210ac356c37517f613242b98ae681eb1f2456f83d300a62b4402e817f0d5a2b843818acd01aa03d42198ae3034e068456b8acb187a09b416b8073189a30ec340814714920be61d1839b15ca312456c40f58f922b7c3818acd01aa0f4c4668ad7033e2b2c17c814901e90be653487c915be1c0c56688cd15ae069c571849907a603540358a490d5a2b840298ad1017a09bc1338ae715a60e6c1ba8ad90d021a741ff8403077e15dc17c4a69919a2b5c0cf8acb00e6069c57187c915be1c0c56683d301aa014c568814903da3712466c7c915be1c0c56683d301aa01ac52486ad15c2014c568826d169e133c53447038f922b7c1e9805315a203640ca819b033229245658ae315ae034421987028d5b1f2456f83d300a62b4421786ad159a03640ca819914922b2c56b80d10e051ab63e48adf02fe035424d814b19261ab23e4c05315a2382c46646ad8296014c56887c90d5a3252705ce0507422922704c38b15b538160298b149c0708545684c9585ae2b5a069c0d3019e2ad6566806d14911ab60bf81a3033e069c5648c3d0d5a2b8a0e6c4e503f506e60a68a48824f05245664053824e2b240d181a515ae2b8c0dc80531c0a12520dcc1271592065c56680a90372292461b8047159e057c10f8a6915c106e664a81278372049c524814d00a506e605480bb03f2006c0dc8c371bde29220dcc0bb03f207fc05481b9017607e40e18acf03fe380c56d80bb03f2014c6918ad300ea070c567817f15ce0f841358ab500da2b341d183a115c22b7c21780d50ec1049e09384c900da2b3470384e309ca2b9c56d81cd02962a8a0e6c39d15b20b240368acd14ba0f841a680d5039a0dc456b8683033e069c5f88c3d09462b8a703cae5152e35ca093c0a90176049c0fd461387c22b9a029c0bb1492)) (q (ReplayFast.packedGroup 6 0x14c1378adb051a0f6456e428d9a8216d4225849284df11246ea4265802208cc0818acb03160744568805d00e6041c0828005003e008c02980a3079e03041328ae304de0f4c1e88adb15ba11242738c9884df00440818acb031601cc00281d115a2017411980a30046007c02983cf018209945718adf19360394136cad504d30834524426587aa0f7c56f8adb01d633a456a4233803e008c02980c301a203041f58ade8023007c011805315ce004406180d101822b7c1f48aa8827b148412f8ad280232b9c0818acb03160744568805d00e6001409e82330c423134302868104ca109c1348adb09a60ddc008861e84d31124554426595520744568805d02062b2c0398005031608cc62686810c4218140158cb515b6134c1668261961a07c2119c10502060f8c1f083dd15c62b6c56e8bf9193104f602982330bb2176c09e423395ce040c565818b06560744568805d00e6041c082800501de00a42da84b304be2b4c0df830904ca08cc2928add04d20984051426980560f3c1de426581de1964130c63902c9097e18b823e83a3040c5658073020e041400281d105920b8c16e85b515ae062c1308adb00be026c04c84b315ce097c66a83e115a60994133c6210ce632ca132c019018630dc4008a4884c3074416e8ad7020a041c17185b5026600ac2758dd506fe2b9c1f98aa884bb13ac27985b481270ee41818c78800b09740148005012607e211ec053094610ec098409d95be03ac072880f15a9024e0498ae7000a0ac404e841901310276002825d013700a40fd40938136001412e80290aa609b4002825d005207e404d826b15a614cc1328ad504e22b5c2a9823d15b60014050809d01260974077802905920b7416f8ac903f6132427a826114920e842428ade84c305340ab812915b22fc4526860f1be22b3a11ec09b000a08f456e826115ce09c41338ad684c300ac0148bc709e214b4158826084cf0974002802903f208f456e809b04d62b4c299800505620b7c20c85b4847b026c002825d00520ec411e82b104ce2b5c16e826904db330c0fd4269805613c46ea84151a220432133c2b101360014015827104d22b9c56984f10a5e09866dd8dd4847b001412e81d1805207e204dc00504ba00a40fc800501362b9c1358ad319aa09c41998ad68137001412e80ef0052026c1fa83f707e22b6c5718add047a080416481d1159210cc2518bf30ef10746014800504ba08f41008103020e0b8c16e8ad703a2111a12fc2b102060b7418b423d81360fd456d83f115ba0d441fb8ae3000a0284077802b0032007c01184c906e219fc31a823d06060acc5ff809902162b2a11ec09b09920fc456e83f715c60fd456d800504ba03bc0148053047e2b4c1348ad7067a2f2416486f31591026e002825d004600a4029809b047e2b4c12f8ad5172629240fd81bb89c62c7a04dc02304ba007c002802b003200a4159841903f6026627484ee800b097400f80230052014c568826f04c2099c5738ad515a60264002823d051a15c2002cad104ce2b4c1368ad701360c4c0158023003e0064159809904de2b9c014852f000a2b8c64784151aca112c086400595a2099c569826f15ce14c456e852104da2b5c04d831315960c0c1308ad500a6008c12e80991726292400f8bd7159a15bc56f80a101de2ffc31b863d0c1a1a341dc83b7000a0d441e08adb07060ed4570409b95a2098456a80530046097404c826d15ae007c060826715a600a41488c008133007c568856f15be099c569826115aa09b456b826f15ce024c12e80ef0052014c1fb8ae301320cf419f823f05920ac4566852f093236fc1708d53159102661378ae707e22b741fa8adb06a20fdc571801f0ade2b7c1338ad304c22b541368ad70142026c04c80ef00560064011830305660c4c5658bff0c6e18f4340868d07720ecc2908ad914ea2b3c0dd8601006a29241ce8abc8adf09bc573805307d62a922acc3f10a5a0ef2276cad9070a3282270c3d707f22b741df85f70a4a0d3c3c644db87ae0f841ee8adf15b62b7403f86e6888f09a4569400f831e016c0688147088e1234305860d0cfa18ac3f98129084e001c00783a715ce1fa456d83d30db22d242648914891b034463a4447831e016c0688001000a000c01a8129159e18cc61f81d30d0e132436c8adb09e22b9c1d3c3d704e23132020cadb074e132426584d315ca2b441d181d315c22b3c02085570e190e9e24c818715b60d341e983710d061a0435b869d0e1a15f457283a315c210ac24641cf95b22b6c1a683d300be01fc068805307de0e9c5738447159a073c03080e31726320c645827715a22b4c56b84d3030a29445a441cf80fe0fbc1d38ae7088e2b3456d8ad900a6292426d84c909a62b440e9827519062b3c02a8b6d03f600a40e7847f06c22b2226dc3d301a2056c0ab444780a601b407384db14910e9e1f78adb15b20fe40298279172629241d483a7088e2b3407384db99062c52223c58f00a60fbc13c8b9314920f4c06884470992055c0a38ac900c611046378de9003200ac08384db1b81111e01b834d07a6017c068856f0c522b4c56b8075030a09a4626861b0c1a31cc0a38ac91b2a31bc56880ef0bc903b633a868715b2126c068806715b6017c1e987b7069a2f9c2bb857f06e210ac57384c915c615bc3148ad315ae01d40c28b750c8e) (q (ReplayFast.packedGroup 6 0x8c0298501019e0a0c05183cf07a6027406040a38022019c0b18501019e0a0c1198ac9031201cc56d805b000a03bc0518bf1031a128c57183f70479033e6ed877709ea16bc086409f80220b44564406781da0044564813d013e292403380ed059200a42728c6705c62b9204fc0ed00222b243f88067003e008c02983790726320457280c104ee0a045358ad4812b0044564801f0046014c10a406780222b24077802b03160dfc213806715be0e241c68a4919e2033c04f80950256192407040cf8316019c56f838d149200441c58ae51592007c011805301ea2b8c0c881b90186033c0608ad504ea380a07ac06715be062c07680111592007c011805301ea2b5410acc9101d62b5c64182d715a103d60338adf071a3302033c02b03160dfc0088ac9003e008c1fc80d104ca2b8c21f8067149233c407a809f0306063c0c48acd15ae2b2c5eb8ad519460e1456c8c730c221a7c10a840109060efa10ac5770afe18a457340f58056062c1bf826515c610fc0088067149233c4068842715920014077812b0372311c5f88add0c1e08546398a6115a1019e015818b06fe0994571843f15c2109c0088ac9000a03bc011806d07260e1c1598acd15ca2b640c1849b01ea04ac5738633097e1a7c33a8ad500ce17da132c0d10056062c1bf8415084e0044564805b000a03bc244819107aa06e4524806d07260e441598acd15ca2b842298c15186a1c3424b85d500de142440541b98056062c1bf842700222b2400280ef037204ac1468c148373004468c418b81da0b240088ac9005202fc100813d85a22b42076c0111592016c00280ef01da0f3c1f983ed07ce0fd45718add15be2b9c0c8807701a2188c62c869f085a2b841c1838f15b22b942be877a81db004409e8bf10c1e03b452481b915a2062c56a825d19e20e3c650425d81a631cc27640e187120e040704215802200a41eb83d515ce2b8c5e382b1090611fc086418b8052014c0c5827509b609920dcc0ed149204f45f8860f041a06e456a8095031503b609e86330d3e008c036838d070e0e445668adf15b22b8424d85f701da2b540c584bf156106e6008821515ca0e3c1c280e199e2038209ec01115920bc456b81b9013e060c0c58acd15aa01b4524813d050209720dcc011159203bc09482b303710bc60088ac901de007c0c78d430252109c1598a4919e2051c1c4838f159a2b7c5728a5703160b8e1138ad4856701b41c884911599062e0088ac900b60014077802b056609e413a827704e62b9c5688ad715a6063c03a818b189a034456f838907162b942668aaf0c0a0e343188a4919e232ba170c62f155d0ace0088ac9000a03bc00f802300a603045c980c301ce29245668147030604a461d828d97e20004178425d80222b24014819103122b8c5658481021209740fd426595ce13c40fd418d802217ca0c5cc3f0ca204c462d8aae820718ec3398cb880230044081882515cd040e008818d15aa09dc139827515ae2b4c568818b0c9e040c26482cd155d040e0c5864f0022063456a827515a209dc56b827315a6040c56d82cd0df5040e008818d15aa040c13b8ad7020a02fc015837f17f22aa20c5c103159600440c68ad504ee2b5c1398ad30612062c07781d18c6a05920c6ca4f0022082c568828100da0c620c5c011017e040c565801f004606040c58acd15ae01b45eb828114922b5409ec20d15a10046011805300220744568820b15aa041e5c981ec80230744568805d02062b2c039800501de289c1e7810700222b4c09e8adb05662b9c1fb83f115c62b740c683510146313431186390d021a345ff82650ef20ee4182830b09a2135414642b395a619540f6413d83a22b44083801115a60f3c02e8103159601cc00283f307da0fd45718add15ce0634311868d027a1c2a146c4310a462f6a083c103020e034456f83e907ca121a12fc33f159900460e88ad102062b2c008818101272b3403681ec80230f3c0088ad703a22b4402e8103159601cc00280a30c42313431186390d721a04346809315ce097c1f683ef07ca2b6c5718adf09a609941a68ad904162b5414685210ac22b941ce847114910a360778029047e09be181816484cb0f3c1b8425f82062b2c0398005079e0744568805d014618e4311868d01262b9c626868101de00a456e825f047e0c0c5ff826484bf2b741e78073000a0174311868d0a42097a132cae307e62b6c26987e084bf0f3c1dc813d86a20d3c56d8ad9070e0e145798a4881270f3c077802907ea0fdc1f88adb15c62b745ff8351012500460e88ad100ba040c5658073020a001407780290656062c008823304ca18e412f83cf07ea0fdc1f8862315b62b8c56e868d17fe0d44184813d0771097e00881d115a2041c082802304be137c572820f80a6083c10a8ad51726292212fc2650c72004411981031596062c19581d115a2041c08280ef005600a4146826f15ba0acc12f8c7715a509be015801105c209bc56d823302062b2c039800503160744568805d020a041c14686230d1a0d44577857485c300441198103159601cc002818b03a22b4402e802b020a041c14686230d1a099431c832b01de00a457182e115ba2ffc1848ad304be14bc29085b507720d4456d844d1ba90b8656583bd05670174290853106b62b4a146c28d15c60f7c1ed8adb15ba37542ac87fa851b) (ReplayFast.packedGroup 6 0xe3c5728d9505c5027606682c900b20014029809d15aa09d433884db013f2b9c114821d15ca2b3c27181d2813b0a1c679409b9a4a06d204ac035076a2b3410c80e715a902460488ad515ca0e8452740938506138c69e409195ca02442718ad1074207b2048c3eb15ca163422b406784ea07e416e8ac9029a019c56d81fb0992014c0dd8ae709b6055c066825e80cf09d40e68ae5152e2a42008c0eb08e50026524801100ce014c00482791935019e03f802715ba2b941ec8e088023019458a4009949e2b52002c06715b60274565800507be0f6407a8ae2800b0274565801115920014077801f0046014c0048ae30126024404a8ae701460fdc060809b15be33bc65280e5159a2b5452481470d75026e04a8ae701362b440048ae3003e008c04f8acd00da2e7c136409f8122025457380a300122b8c04f809301362b440338adb00222b2402d800501de060c0358c15189a29240a58681019d02560048ae30122027c049809d1596019c56d80111592006400f809515aa329456f80bd159a01ac5fb8a48817b02440048ae3012a2b5404980111592026c568809f000a019c56d84d3169e2a1a04ac09b0e290246049809b15a2019c56d80111592001404880e115ce134c5a78ad704ee206a048c0bf0126026c568800915c6019c56d8011159203bc04880d101a62b7c56a809504f209cc0988ae715a618c426980bc81c3024c04d8ad100222b2400280ef050a09fc56b8ad3031e0b5c64b409381362b440048ae300ce2b6c04980d101a6027c56f8ad5017e025413c827315ce2b4c2698aaf08a20382049c0111592026c56880ed0306024a076c0111592026c56882d100222b24213800915c6001407780ed02062b9c0518107024e30ea081c09b15a2019c56d80111592016c00284d302063134340865104c103b60768ad50156026c5688019041a30dc52440ed81362b440338adb00222b2402d800504f209cc5738ad309a601d40f48aae81370024571809b04f62b4c1418ae700ea001413a8ad501a60044564805b05022b5c0c786230d1a038604e8acb00ce2b6c241870915b9026e070806715b6004456480ef0052042c524809b09920dd43418bf103f20b240a6812c81c303b40048ae3013a2b2c0338adb00222b2400280290212048c0858a4909062b74070860682130424524810b813a2b2c085802b0032007c011802903f207ec6e084dd1c0d04260088ac900122b8c04f800501de00a4081861d03062b3408480ad195904262138bce820f0fdc5e7410380122b8c04e8acb00ee03d62418adc81db0024571809f013a2b2c0088ac9000a03bc00f80230052014c56f8cc507d22b34060818301ca29240a3848315ba01dc30e409f803e008c02980c301a203041f48ade801300a40048ad1013e0a0407682c903f103b60048ad1013e0a040088ac90322019c56d8433013a2b2c0858109000a03bc01484a30c661a1c0768c5900ea01dc0058ad315ba0ddc18984c919aa080429982df0b6903b601480ec813f0024568802915ae063404f80d315aa09d4076c0ed01c313240fd409f95ae019c56d80ef00222b240c684a3187e002456881910866016c0028c5916922b4c13d80a30929002604f820b15aa019c56d80e115ce134c07a801115920644219800501de03b40048c5881eb019c56d8011159203bc139827715a62b5c16b82e1094503861058ad500222b240c8806715b610cc00280ef04f208cc0518c5901c20b5c5438acc81470274565802900ea01dc56980a315b903861058ad504f208cc0088ac90322019c56d8433000a03bc0a48c14819f0be457040a38a62059c11f409d81462b5c07a8ad502060274568806715b6033c0518ad701ea2b54081805301a60044564818900e6016c00280ef0c3618d407082c904de0cf2070c0f515aa034c07040a381ea2b5404e8ad100222b2416b80a281eb03d4573809d15a2008c02982790466041c07a8ae700222b240c4807300ce2b6c02d8005079e0fc41fb862315ba2b8c343835108660dba067c78504d1028e08180d301ea2b9c04e8ad100222b240c4807300ce2b6c02d80050052043430d80a3019e1a245698303047e14842988add06a20ee2086c06715b6007c0118053079e0f4c0608adf01ca09a2081c0f515ce0274568801115920624077828504fe2b5c56983090206059207ac09d15a2206c07a806715b60274568801115920624077827304ee2b4c56b830905ae1bec0e8864e81eb019c56d809d15a2134c0088ac901ea0b4407640f580222b2404e8ad105a2019c56d83e100222b240c4800500e6016c31186870c42181404e8ad109a60982076c06715b6004456480ef003e008c02980c301a2030456f83e907ca2b8c3798adc813b00a404e80ed01a61e7c56a40ed82c602740768011159203d413d828115a62b5c16780a281eb027404d40ed80ce2b6c008802907c22b9c14180ed040102760b180110052027414081f901db0ac420c810c81c30044564818900e600140778c3b0446052455a409d8022058c6ed8029013a034c56a8c6705620ba204ec01115922b5c04e8ae509c62b9c0c6806715b60f840c4800500e603bc62c842708662b8c0518ad3019e0c0c66a8b9700a6124a067c011159201cc0c4800500b632fa051c011159201cc0c4800500b6099a04ecad702c6019c56d8011003e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c02e8ac90082030c0058a4900b200140298adf19de03ac5668ad505da2dc4370400f801629240078b2080db070c1ac400f8082002c524805d15920b24073800f1599000e03686191876182c0018c7480db010402e8ac90186002c5248075000e2b4c0948a4d17e22b643078c7280c301740f582e480bb01740818091059201b4337804100c2039c56680eb001629246ca82dd05b6349456b809306060cc41388ae709e20264271843d0759024e0058a49008201840738acd01220b7456b809d15a636540fa829114d902460298005026d01b60308103001629240248ad11b2a17640368ae1087a3084633804100c203ac56f80e7159a040c0368ae108822b8c24c804915a2191c061800b1492056c04d406d820601040058a4900c201245688d950bb2182c0738acd0186029c052800502ba02546398acf15b230940e182db06b101860238ad480830104023c00b149d01060058a4915aa0104572804700922b442728d94808f0174020804701222b9c030800b00a6019413a8d3d1a56320c645853d0fc601ec03f8ad315962b7429287cd06122b5c16e833f048e1d52023c06100a6011c569807d00d9011e0058a49162a2b6c023800b14922b7c05c8add189619fc344806100822b9402980930e122b9a05ec2730bfd02e6030805300fe01b6641805c80c32b6c02e806d0526010402383cf017e02e40598ae500a61dbc2718ae7017a2b7c64d8ae300c22b3419f837280c3002c52480cd02b6055c03040bd80da0104572800b14920674571819308062b4a036c00b149201245688d5918f63092030c39515b1011e023805d95a2012600581ec808f13240058d95149101060058a90802330840fd400b8022132402e800b00922b52005c05d00822b9c0058ae5004e0184029804715be0fac53b404780ba0044264804715b60104573800b15ca009c030805307a6034414180c107e202f456e869d06a2294202ec00b15ca038c6b9401180162b94013805d15a2004405580ad041d00460238adb00162b9402e8ad1099e0104573802700da2b340308053019e034456a801104f2041c56f80c115ba0f4c1fb835115c60dc45ef870c81a32b440058a52819f011c56d800b15ca017456884cf00822b9c013806d00c2014c0248ad50b062b7c1f580c1050a0d02024c04715b60104573800b15ca009c0368acd00c2014c0088279020e2b7c0608add01a20f4c1fb835115c60dc424c86810d3a0ffc1e08049186d01760208ae700162adc6d840478016010457384bf18fa2b52020c00b15ca009c03080050082132426684cb15a22b6c6878ad3071a2b7c06883d70afa01745678047038600bc1a5835506ba2b643c98adc80bb002c572804109962b6c408800b15ca010426484cb15b60e3456f84cd15a2343c569802700da2b34029838707222b64570849b09c20fb4641821a8083002c572804104262b42020c0d700de017456d83e100822b7c1cb8ad9069a0dc4343805f00da2b346878ad304d60364692862301a62b540e980ce81b3002c5728b6d163a2a9a06bc05d15b60f840058ae500822b7c1cb8ad9069a0dc4340805f0aa6009c0368acd00c20014029814f01ae011c0e1802f096a13d42b685db159230946918c2703062b545698ad701a62d2206bc00b15ca2b3c54b821a819f002c572804115be0e5c567805d15b60f8456c834d06e219fc62780e5004e014c5698aa7037a320c13a83e5080a2b7414c82410365010606c8ae100ba2b6c0058ae5044a2b542be80d100da2b341cd8ad9019e01043408ae30d3a073c06b40d981c201bc02e8adb00162b942be80d107c2017c013806d159a1edc34e869f0d020dc41ba835108562b7457180f507de036431140e180ba2b6c0058ae5044a2b54071857d01a20f842a9802700da2b34029814f1906038456c839b15c21edc34e868106e20dd41a8842b1ba22b72070c05d15b6154c005814f15ca009c029822515aa038c641857d01a201b456680cf00821a04571869d07de035e3bd8adc80bb01741bc805d00162b941f38adf0afa01b456683f315c6126450a805d00160f9c6c2405d80162b946b9800b15ca009c06c806d159a018402980e319162e4c6418ad304ee2b4403a81bf0caa2b5c02e8ac9030a0e3416b8adf03e2034432883a6801703b40848ad515e2035c56483a115be01b456680d115460f4c0c1814b085e0384005876081c3052c070410980da2b34602810b02122b9a085c3a115be01b45668053097e041c56d868b15b904261ce8ad907422b7c0368acd07262b6c020868b15c6073c56e40d794ba040c06b8ad5073a042c0848ae30892073a085c06d159a2f0c56e410981ae2b540368acd180a014c0838ae70726035c56a839d15b201b40208acc820f0fc413c8b9282070014029813881eb2b340c3818110a5035e06b80ed87262b6a06bcdbd07461c54578806d159a2b843458add069a0f4c068815f01c22b2406b820281c3060c217816e81af0014030807f008e070c017835f00da2b340298bab06c22b5c58e87b91a4604fc0c284e301ae2b4a067c3d3187102f60368acd07a60fc41fb8add15c61a2c5d940a39b2a028c1f98ad5017a0dfc2138449088a2b24678825d0c1618ac0fe81fb05920a04097818f15ad02f6068802d06960d541ae8ad915ba0f446878db115a62b9c2bf87928147) (ReplayFast.packedGroup 6 0xcac60d810f016e007c031801500ca0b941958a73016e118c24583010dfa14343a7401f84ce1f9200ac0b5014e007c00a8261023e06dc14d425f85ea097a134c21d04222e42133c1210ff1099617b825e84c7296c1088b2c84c31d6417e872e84bf1ef4180873084bb141c21a41558a9a055212cc54d09520bca019c4750065093e1058a84848b0b3c1668b5a83db07b45d1415f895e057a11ec4a90a06130211ac32106462342119cb9b04222aaa110c5b10b5a16cc27d8da30eed086e490832911c5075e0eb891882eb1d4c2f5817502d62baa10ccb07177e0f0c5de421580e6157a107c5b90b76280a036c34d040d019e0368066840f017c1f0868484070a9417442018b6a03ce20c8200807300e40794201882e00ba0ffc0ff023507e665587110691003e00783f119ad07d6191831f11c107c611b825683db0b445b041eb863e232a0f4c0931086045c43441d196822d142bf8b4282e305c40e8887f08be21ca0e8c46108da26fa0b8c8711356119c4da4119848a000a079c0f302e204620e7c07500e22c020e6c1cd13e2154449f41cd8a9e153449b41c387fa162a0dfc1bf1bf2044c0888970837f228c422811710d506ee2a38962837322442a38894836b199415f41b391de235c477832312a906761968c12832b15346c7400981d200220c9c5c91b15064629f8526831f145c27b418d852609520c5c2b11b7d060e2a08da682df0c9c66d416580b6063c31041598b562c620aac36708d23392098c131061d052e4c1815512f205940a5816f132a260c0aa8979091605644b0416f82aa25e44c1848b0296264c4b083fd093a1af45ea8d9f131e05bc4a781778a3635520b7c15512f2052c4c98983091625841fe849d0d821ac44338c03081a25b20afc4a909620da20aacc0d1aad052e4c4814b02de05544bc414b82be26540a585c10a2631942a6896082bf05dc4c188dd10ce06b428e85b90296260c245815f0dd2153c48d418189160cb462a4177980e25e20aac983180e05544ca415f9306057c6aa85cb129d052e0a58cdd0656052c4b6817712f20a4c4c18349035212e20bbc983180e26540aa8176821b0a4c0868dce82ef2624603899502960a4c2f789830f2a237447981810a0214644c785c309521bfc38287070d961b6c36186e503aa095412d8d0f046a05dc2cc85530b9e253c19989ed068e06545fa8cc682ef0fe41d0839f01b212941fd817714bd06060a587950f2e1e2404f83eb080e0cd466e41599326260c1fe81590e0105be4c1816588ca219a0afc789013e154c1fc84ac81471524051415d8a06155c6b38d6882b716ec67341598a2a264a04ac5bb0129055e194854b0c0500261f5800882ab11bc433414b92360ca446e41478652021432e824e827f151c2aa8d6b188104f629d853504fe15ca099c6eb0b0901062ab8040826301d462e412f88aa03ec227412d8aae35143ff84d882570a7418f82be80230ba41758281002104a66d982c0824f348c29b412388ba0082086c1e318da079a085c4bb0a750426180851305ee21da068c2fb1239033e06880ce80d70f4c0354107888237a2081c329064624ba01ec5bb19d900ee018803b007a2a2207ac01b0052046a076c47901da044c08b886481db227c088896a81cf155432f40e380ee0c72070c1011ae103660258d7e81af036c069c04b0115034610984f8819f13e41088205151d030e014801903c902e611b825881470ff42c240a18ac61d4204fc2930b3502761b3874a8137314465b4099854a0b043eb81e1026600ba04ac11319cd024e0498113022a237a049c901022225ba036c75700da11b423789f681230bec4be406d8eae281c3ab846b13f5019e03388b511461174456406780ce348444d406788d23332030c2fd10d101762d585b305d1014e05d81fa8093175c6aa8c171b120ba41a187b11b6e254a023cdf5068501062a385030952161469a84c0806b0ca42a88d82804310341b3841e801f08dc29d400b82aa05440b0815880130a1467e40058ad615cc1f8853a8007002c5248b150006002c524800515ae098c138809f15a9001600180a10016292400780051ab1000e0048ad5001629241068ad100122b54001800b1492008447e4009800601040058a4901d62b7c58a800915b6002c52483d507ae2b8c57384f10145002600583d307c20f7c56f8ae700122b8a010c1c3008202ac0058a4903f6008456a822715ca3524271861315b5008602080ab00a603ac26d8adf15ce0f4c2788ada800b010405581c303f6176c05380a50016292400282d906b2088c56c806715a9000e02080a7014a002c524800500060124568800f05b20b7c111821d15aa2b3c0e1806d00ce2b62007c05d1592010406180ab001629240fc81ff184e2b3c10c822115aa2b9407580e709ca2b7c5668adb004201aa001c05d15920104061800b1492016456b818f008e2b540738acd028e003c56882d7040e000c567400f808e2b540078ad7001629246128acf006a010402e8ac901ce2b340a380eb15be063c06180591a462b4c5a4860d0919011e007800b149208641068047159e070c5684047808202ac0058a49041a07e4568400f95ae0184568800f000e0004164805d1592063c02080c3001629240238ad501ce2b340a38d0d18e9003e164805d1592063c02080c30016292402c8c4d187e)) (q (ReplayFast.packedGroup 6 0x1c3c35485f10cda32a420a832d061a0bd462a8163117a228c422889710aa122424383670069105620a89b4886327844ed89dd13b20d9c2068d1e885b11944a04035876200d20b8c5c106d6086c21685b70d221bfc17b81710ced10b62a6854f174d086e17b821a883f1d2439f873902aa1d321d2cdab09f90e06021838086af144448740b98172338a159c2b309f9014664c83a506ae01421a9c353040d0eee2888a2286d70bdc1dd405180a20dac1624125832a1afc092437385ea230210dc21b06420dca20dc3c11395106617a88c4882f279428889e0847708ec67b8cfa882b26fc4768d2f10fd07f60fe8b1d19f5104e17b830110d9047e0ea85a7023e0b1a12cc36704b10fc619188e4878315342a389a687770c0443b438985ee0e221b0c2f706c10e961d283ab07ca0fc21b1ca1d0a82341a18bc5b90c2903ce079802e81731f7402580b882330464597426f84de0c5a079c0f306c50b3e01783bb021501f61e0807d016a0b3c01744058e36202436e4403845a230a200c56307ff12cc6bd435b8b5a0dec1ad43fb9186155446243f5970e05245b743f181ca102201ec625007a344c367841a86c70eec1b143ed8a8e15344fa42559c0209521f4c8c511821c6c45e43e38a9e200a1f0c5b90b762272090c84d10a2048442741b9837215242a688ba87bf16e46ba43dd847600121edc55718a50f664548121113d0f561ea854b0a92151c49843d587aa24f42a889ee87ab15342a78934866f0cdc56243d39156228409088b285af0b5c44043d185ea226a11acc7f07a1040e11a810311e9097e15281ff0726097a15ac3d3043a08445c6405780ae084415a43d39516081454d40bf817e02b414c43d189660a466b18291005d0cf665b8bef06790d060ec814680cb01943114009801233620e9c6f103a60d0a0b0c3a70681054654e815114c505360b0814d16ad0f0e1028a9e800b001429b43c18a6e14e403f80b4877f07bc15a43b9900a179a1dbc5ad06a9002603c800880d710cc03543ad875a082c1088aac875b2a741118b9c805730946138342803b00ac00e811a874f02ac05d81b684a309442fe423384660e9c10983ac846708a41088233177214945d443b384222ee21d7c223043a08445c443ad8fa62a621d3cabf15561494563426d8b5e16ac13643a1817e02b45fa8d26873b377c1fb8492873702fc62b41a7834e323c05f833c872f36742c5439581d210221c9c2c10586013c5f0425f89d60baa0abc48b02b902562a385bb065207640ab825f012902a61a483450f6609dc054438b8b8a118c6324389933626744cf815513310e1e36586a3070b13042d08422870711a4252438181b20eba1bfc85d08d221821bec30110f50426084890883d307a404988a082ab11a40aa415d8b8e0572035c0cd00d50d2e190834a847b151c11e420f8b6e083a1bcc5b90c05038e02f80e286ef0a9442543758a8e2d7209dcbc51bca04ea1b9c32311910dc62cf8d148213042447c826111fd0a062ec85b105020df427f43698aaa1bb438f86c70b0d0c2e185836886df0bdc180887c869f0d3c463832111a90d7e1af846908de21c21b0c36f06c226b21b7c46908c626aa1b4c3eb0ae10d8622f89b685e70bcc0c642b594422bb415a8b7286bf21d423689ac86bb270c23489b086b716cc155844e85370a6c27d4359860221c21aac2c10586030c40e426d9b3609b2084c0c102110d3e194832312210d3638f86d5062906d619381b486970ca419288d4866b02ec054c0a905310cc61808060861702ac05f840885e7360412b42ed99b2009c28080098f12027c0048cdc81ff12f407f42e185da37dc4fc402d805a00740f2426f92a60b92060c0c10a260c0428688b68183030419d82e10616337413740c185c20bcc202840701810c760568c3685e70b84280809f061609be2ed80270a0232dc04d80c318f6079414d8d0105e50306013850104de159c060431981523682189c5630b290c2e289830986020bf44314305880a101c06042f980a20ea20f3c25503ce095a179c029055e3722133c2ad0666099c4f642e18a260b820a3c551028d0b8628a82e085e3103404a42ed88ce117c44e42e386a2081a170c3011175051624585b70bea0514348418b8316372216fc48b079105162c08579028906d62068117036a1082148c41305210b7607e811a85b7155405142d9833230a40db42d78642364a167c3bb0a69079e02681e6857f16e459142b38d921b5432f420181ba023200ac015040103ce00a80f280130054004410b802a042a04cc0150131038600a80e08537005425b4291802a36b2147c01518850a3600a8dc0851700541454285802a34ea141c01506690a0600a8db884ff0054262427b802a2f5a13cc015198d09d600a8cc484e7005464d426f802a0a3a060c015018100be00a802e84db00545e9426792a60ba2132c4a90b9a30ba0aac36702aa16742cf8d1d0e9509860ca8cfe84bf1b142d084c2823f043c63040b783aa043c67140b5802a12ea010c09d1ada0082032c68d0771018e07d81388067164409c4015802a018c60b87ad0065018e0318015181a0192053c50316b101963d282f50e81018e39d8014803f10340ad4015803e1d6400a825e803f099400ac01500ca018c0ac87a91b86007c3fc83010e81007e00a87a900c601940ac8dc305ca) (q (ReplayFast.packedGroup 6 0x321c60b8d55023a0e8c60680490bae16e401482b1068a0cac19c8dc70532062c3a280dd1976066c1a781188337078c02b87df04c502266068089016a001208cc1e901da171c1ed40d19662088c52d40058bae034415780051b91034602481dd07ba02ec0cd40899aaa305c1d1839f181a01240f1845b0a02175c01482b103ba327c0c5832b06720cec60084a707420d2413c808903d20f140768243043a1012044c11d03c604640448b3114b608345964089823a000c2b9852103ae1f7c0ec892d07aa03442dc81d1037a0afc394865b0c2e02220dec1bd174208ba08cc1e30242076408c41dd83f6371c0b0419b8672072a09ac2b11bb9017609a819b00ba3342019c033097a04e2024c2ad066601244f641c584ae096c0e281cc8397327c63441c997960ba20b9c5b904b105c62dc85470f2105562dc8bed0c060af436286a5070904f60fa895b064e23d2084c5cd05bd03ee2dc825912c900b62dc86250d9e1b940288990802303041248011005a0c040e5402d81f632dc008809b03ca072401685df02120a14033410981f632dc008809b14961f8c60d810f0182346c37f830103aa030436584c30b421a8c21082d7109903ee00882ff02e2004406083010206373206dcd3710c22e6442d407d83ba01462dc81548097361c07d8dc88047153c50d401180fa32dc60d804f0022008c08d4011818201f42ef85c10096002465b81d51836013c1bb82dd194e00444f9805101b60952028c5df00ce11dc2f0810918ca0e045c081731621004660d83770202329c00e82a5072632dc027804704aa004423b85a900a21c7418e813c832b07a438d80ec80fb012c004807c80970654025824b00f2146412ac5dd054a0b040ef8c1b003a0e4c04c86f105d5092e2ef8195018201e40338cdd06720cec195830510461662025c1950182336466e81a9065617046f0817104c2346c61187070aa61b0c2cc83f90706012a0cac07d032a008c1bb42498602107a0cac5df0a3e065403e80db996e077c0f08c1b01c20a941bd80c106ee00741c98d5d0132195c244832b01b501f6060817100f906560ca8cb70182095403ecd1b0dfe1a8c3658de10662170413085470496092403e41958bbe147c0ca8c1b054a176c1c983771b0e040426e85b4832b075406085c104aa346c37f86cb0d4637840ca824b9bc21004025881f0986168421082bb00f9092615c8dcc84371b5c38f83e282ab180c2d183de81cf30c41a240db88b61bf206bcafd09a62c22055c5b90a9e077412540358386144c06b803503aa02ac06d832901ce2f6409382f706fa0dbc1fe8374824f337420d8cd900f206641d38bf5060a15d42cc40e7824e055417b80e6824f0bdc49340db806a075417b80da81570a7401a80ab03c2049c153863f05ba3382093cbd9053a02ac01a81df03c2086c06b81d5024e0c8c1c4412782aa17042a685b70c4a31941ef860906c2129c25482f70f460dbc4d880a3046a154c09382808437337466c8293033206ce16c83a717ea09e40f840ab81ae00d40ea85b70156086c0aa82f701ce06ca10dc03503aa16dc17b81b30652249a06bc2f701ad02ae14e8035018609242a681d5050e086c05583df06c212a41ac82f706b90a1e1538ce10472013c085847d0635070e18082f710dd06ce2a68bed06ce26cc492827f11cd039e492832911cd036e6bb837c81af239c0aa88e8815715346e6406186ce108a023c4b3051900d601a8047196e0c22023c36b006b035c65b80ab008e035c0608cb7006a0bf4180810301ce06cc3f18dfb0456052c06d80608367035c01a8cb705fa0c041a540e785fa030465b81b3130a1f8c6fd822b0296039c2aa86df05661bb410b850e81b7039c4ac82da808f035c65b803501b607ac19989ed008e24ea06bc0350a26035c1bf8bef05ee0fc44cc40d7806a035c5f7830105ee104c191883681af24e40aa82fd1b5d00d601a8cb705fa0c0442d8035196e030406b81551bc1035e01a8cb705fa356a055c2fd00fb0c0442d404b85fa257201ac513053a00d406b835b17b20c0417b803501ae16dc34886ed06de21bc16082ab05522fbc16380a30386154c143825b0156012c03e441b8a32002220ac4a90d8a1b346b786e488030bf40dd40db831a036c6e7437f85fa19e21adc54706fd06ee0dd835a86830a241a043e39ad210ac2c94337866e23621bfc2f708350d6e4c5854912bd00d62ef8bef00690a7617e83011a0506d614e81b486b3146420041458b920512179c5491a5106062e48180814f151c05342f188c20bc2132c5b904c9085614982f28313062410a42ff839615342a782fe869f0f142a788fa869720d41918858837715340dd427f8512051a06dccd919ba2fd406d827e866f0c9c18f88f086270c9c18f883881af373c16380d719b102ae0558de2847712cc5e08dd906261414182823b08fa0cda186c89111ee10b44f3427d84022b0c2cd41cb902a0f8c221400583960012055c04b0155095617e8972847f065c17241eb869e0d2c19381ea83e70abc0fd41cd866609f20b8cde108da0bf41bf400583e60012081c103064e0c944194103908e0ca441a40ab84aa034c055823e806b00d410d82c105ee0c041b585130206373422d886f0b6e0d641ad825910f1040e2a6854f124500d61608171041e073408185b30e1e1aa4218820f039a) (ReplayFast.packedGroup 6 0x18c5b58301114d018e180889c804f37f44624017804e00143308016804f009c0028c19002f0c2400b4027800a0c24013404b8716233c231857b0e01009e0138005182e116c47d804b00fe0cdc031801f03760bec0dc406392ea0bec453405d8bba04d202ac5c70259014e5098a0b121622f450f8a19085a05e46cf404b92d20bec44e4027800a005a011c5c70791005e4c682fb1179004602a8205043a29f2005c08904d20f0a002c011000a008c4068011000a002c0118cb703aa009c012801703ca014c63f882d09fa1b2c376804b004e0b6c3ed4053804600940028011104e002c00b8cb703ca024c025c079106100b62ed804a8047002c65b802300a200cc016405198f6106c0e94033854a17741c982ea805b008c005802d083600a2016c0230016001465b81d303f200a4149847700ce0eb2014c2a506a9008e002800b196e075460d809b054a0044011850106ae285c2ed837706aa0e4c07a801d05ba04046c38203008e27b40fc81f7067607341dd8363082e12ac191831706ca00a41bd8d5d075209cc06c8256805332dc0fc85db1836026c23b825f0755008e0058005002200a41f680228053002c60d809b05ba27b41bb8101003a0a941c98355000a32dc0ea8011005209543eb865706f6011c195845b1aba1224016890f121a15542fd84fc805b0c8c4ef888d13c60e9460f402980ce00a41918907108a240c07689048053019c4ef888d13b603b44ee4023983600740878cb703aa026c6f383df0d7e129c2d0828500ce056c4518a01120610b44fd400b800a0044005879b05f61d72005c011000a008c01985b900520bb4283821f0452078c48f89910a9e176c4c38971197a21ac470811d037e002c0d68a550dd22c940ad8a5b08ee1224205839117c61162014c00500460044019802919b233744b8833b06720ccc1498bf5036e04f413c80e9038a16642b180fb132100a600280230022247c0ec854f03c600cc470811d037e295459d85190059008e01980050022008c17682fb0a0e089442a88c1064a02ac11587e31bb2100c446402380660014008802319ba0ccc17d88a3111a0c7c44b854d017d008e0028033002216e417d81db00522154451854f064a00f4499802307be107446184a900c623041ac88ac807b0c942a7807c806700440028033012a00f4005c02912e232f443588e1023a06fc0d68b2b166e0e9c5fa871114be002c111864b168d00f600880050066081410b802912e232f44cb803d0126264443587c7012a238408e81bf035a2cac5a58b47167a2fd413d828b09ca1dcc02e8090807b00440028033132e00a443587c7123e25c465e805080670044002807b0a22151c0ed82fb114600f40198855014a223418f8052806714442a381db064a00cc011409588b60014008807b0a8e144401e8095015e1f8c6fd822b029612ac2aa819105661b7c10b8b8e815f0014008851108b625c42a3813d12fe02ea04ac011000a247c4b8886b0a22116c028c09511c100f6008800500f614442a382fb03b6228c01e8855014a223418f81bf00a102963f18dfb0456230c1fd82b2807b076c2a385b9064a00f41b3889680ff0ab413387e30666176c687826e80f7265c17d88c48053261c17d88b4800b303400280a5016602c4057807f004a01ec69f8d9703f6072c0ac8c8f090d00661528029183600640ef8cb6816b02d460d40bf86ce0552049c547012501ae03182bb0ee50016002806b183632dc0ef80b5854a175c6aa8c0d0a360062049c5110b8e02d2035c5d71a5a35546cb850100d6024c4c280dd1301024e2eb8d2d00d6305c6068d971aaa02fc22d80d1012625dc076c40d0b92122c3b981530286127c6a784368127140406e897b0126237c3718c11085903762e38547016b155c05a80a681a325bc4b5815712cd02fe43488651a6e0572035cd970bae34b405f806b03b60bec05388b0817f305c6aa8c0d0092365c2eb8d2d03b60bec05f845b0a020c4c0688547014e03b402840d19156222c0da8842817f2284440889f11320c7c0b840bb9a26168415f40b5882a085c377406b91660bec4c24063891617246bc876918a9014e5f68033883a0142014c2a500520b140618dc90de2342417480bb027100a607a80198032371c6af8dc880330ba4173805300c500162eb8005054a32dc0618c7b181a3722002cd550a3a00a405a8d55182e0e8c00281e30bae02fc19a811d0032146c606839f071e00cc24983450656065458b8b251672296c59a806b1665006608e81d70fbe00640ec821d035a0f1452c40b58bae0e9c5fa8c87067e192c19a82e905ca302c0f940298692355428e80050fde0e9c60b8d55074606a40f5845b0a8a146c6068029065604740f180b5032a034205ac5b903ae07640ed8d79122d00166aa851d000902261348a8c8053175c01481fb047e072a014c029055e0722002c04903d6001202acb83042229ea01dc03b075e093c540403b842e081410e8a928033076400c40059b2e001200cc1db108d001660b8d55023a0e641d18c0d03c600ec00d801900aa08042eb81dd1b9216c4002403b982e355408e838f07320e8c60680490bae022419a8c87023205a409c8247068a0cac19c829901ba02d4157803b03d20f1407681d9080900ee0f18003024200ec0ec8a5b164a05d40d88b16816b02d40794119866a)))) (q (q (ReplayFast.packedGroup 6 0x366404c8c85073a291204cca470616290a025c04b0646122c2138099016a02740ce40b5891602d423281ad0ffa27ac0bb89a2816b224c28d8d5510dd027638f872501aa1b0c186404b8646012c4f880d50d7e10b444b404b891602d40254099864605c46cf87250d86109c186403f85ea227a009c0c101a202fc00985d30bc617542eb888910da0274441848b01ae07bc0fe8bb5034e041c02940138026365c05f4013817e22240098d2d1115004e068809d017e004c24584751105004e2ab85c701a2116c04e80c1017e1cdc39a8d690e3e1c8439187250d461ac436686090d86028c23a8881110616ec371849f081a1fb404c85f9007e2bd40af86f909b2070416a801281a302fc60b886d01a2035e177804081ab16e438c40d1817e04a42f68d970a3a0754444888b014e221a060c8870182144444540c1817e141c6058888817f223400282f710d900262f38009076d02de3658387016e131a04cc5cd013102ee29f8368816b118c0a240b1829a0542028c051156608445d140af963a2f440c640a585ea0102031c00500c6252204ec005133a0bd4442407d8a2e158c0c785650b2d017606b8b128083218c03e886b10ba216c1b3809d10d2218402e83fd008236a4432409d814a017604e886910ba217c02e886110b602bc06d409d90ba217c02e885b00fa21ac28e809d01620fe404f81028163217442f805d1a6e218424e80af8d7e1a8c0918862814b01f4603886a812b0d9c2548503047a0084365821a811302c40524079912e37ac422406b800a21fc00282f5139a01ac49580af012a022403c89a8812b0bd4002806b125602bc19489cd0a9e16e400f851900ce2fac5c5406b80d6336466e8199052600140d9812680d7001417a89b5015e001417a89cd0112007c4e381ad0a0211ac09280d0804b007c01282f5000a2f6445a4025803e0bbc012801f00c70bd44304025803e00140128c090bce17b4606813b03fa22c42d6845b114a0b0c44d810f081a108435386a10d9e2f5403188b30a1609146a24063801221445c588ae804b0bd400fc005004a018c00f89c680c700145ec401f800a009400f8063124e0ca44744063800a302403189c2803f00140128c091386007c031c009138a024c4e0401f800a00940358927003e0bec4a4401f800a179c2ea89b70bda116c2d682c3021e025400f854f13810096012806b000a30242f385ed0baa116c03180b50772075405f8009017603b44d880a7136502fe05a8025076e179a05dc0051376024c4de40b580d600942f385d5000a02ec03580250bda116c00280ed05f62512031c5e70baa00144dc8063129602d44d74063800a179c2ea89b90b5a0b0c087802b8ee626ba012c00500c600144e6802500ce12a403580930a0e275c004892b0a9e07641ef8329015d009600287bf00d602fc01289d7001203044df85d906f6088416182c1009e030c015829a8183001423280dc804b001401289d500d6155406a80c1005e26d206ac577004a001405f89d5139a144406a8ddf095615042ec837b04420b0c160810f0ca60754136865708b2130c22d84890da226d41b8818281ab001406a85d906f635ec110814f0b5e0b046128c2702c2351a06ac55500d6001409d80c107ea06a406a4025817e0014035802501b2030406ec0ed1369036625980050bb20ffc1bd8569044213ec3dc82c081ab119424586d281a300140e189a88183001418089be817f02c403540bb85f6251a05ac46b091617245ca80b50d46052468540b59a662e52059c00500c700d4031406b800a1ccc43a887100d602cc43f862d10e602d443b854f0a8e2124004887c816b1724245840d08ba16ec6bc801f0e2e1c3c6cc8c55030a035435983d704e203c421b40b3800a00d443b406b800a21dc035803510fd01ae2f7800510e216ec43a862d10e611742f387730b5a01ac08782c310ad02c6002829d0f0102be17a8005060223b2055c11302222512052c005053a21ac177887e813b217c2068d9110c502661b684af09ad025600283d1135902464ff809313f9022620c89d68103016461683b4806f01640668c2d006d01fe08e811b009e2fba01bc037076901f6002829c80f7059c16740798b720d02033c00506e6274a00cc5d7181a365c00c4063800a0daa02ec46108ba2182029c24503d9013611b8293031a07c40f38b51009a071c23e810a80a3084c1148a94804b00941af89b508d6271a023c32d11190116255854d06ce027453f850103aa027c3c4818d1b9e0fe42a9822b0102197c66f83cc80670d9c288813e805f1174245840d03262bd438f87250d461b0c0a08d16805b2154116888c80530dec2ec812e804b0d7c43f401787d615ca002c00500521d340128017016a0c0440c40298066005c0168029054a306c1bd809b196e20842ee81df01320a4401780e107260ce419d8c6300ba13740fc8045091e0a2c1a4404584ea0be2019c0170052026c65b85dd082231aa016c029002e32dc0e980328053005c60d8cb700520a940168051002e306c014809b0bb60a9400280450182046c1c9801d05c204041748301008e0cac45d8d4d1171011600b80050052306c03f8d970136242c45e8a0b13c20c8c08d801d14060404178804706c500a600b8c1b021e32dc002802903be02d4033847700a6014466c8293008a0eb2029ca1700a6) (q (ReplayFast.packedGroup 6 0x5bc3b38bcd0ec900ae04a80030f062eb43348695179a1f5200dc787001a1d7a001c01b0006201c3e7802b000a1eea015c07300ea0a7c19683110cda1c9c60e8c0d0fed000e0048c070a3a198403e802b00de2edc08e807700e200dc01f800315f607bc01e403f808602346c08293041100de64c803704fa08542988788806f01bc0388075006e00fc57b8af914ce132c57f403780de00dc03880751606299c02e403f80e213342678b0b0a62073a01bc07700e22c1457d401b813a006c004c51d0011006e03b807500361d8c3be87cb064e33243e2401b803601dc03a80370ebe052c295878a806f01cc03a8cca8037150c28e82931aaa1e2404f803f174a006c0418baf006d00fe149818d007e095a04ec07700ea1dac3e788290646332440940998eda202c04e877501321f64050882f102e01dc03a8071052a1a3c36a852910561a5c37a86950b72144431280a30646154c2ab87d10ea201ba050c09d0eea026403b80710fce205c107836707961a4c34a86c50c4a011412e8323105601bc05087d0813b0274194807300e21d6c0d6817b0c8a17c42dc8816813b153c40b40998fb2153440b4095810a1d1a045c557005d021617a800505f6022400f851b0a3a25344a880931295020e636825a80b7016c283850b1175016e45b8511117d0136457888f00b622c201fc0df1b0100f66b080ab11ce0454469402b880e0a5c2cd400f8bda1474015803d02520754007803f014e33ac02682f5114d0136015803d02520754007803f014e020c026877305ea2272026c2f5115d00ae01e812903aa003c01f80a7010633ac60b89b90056270201ec03d182e01344a5803f0126003a026c03d014900fe60b803f009a0bd44e2404d916600fe01f8c1701061dcc4d982f5114100fe6758c17137a0bd4455403d982e35f401e82ef05f621f201ecc17001e0bbc2de803f007a0c9c15c80a711d500f600785570bda14042f485bf007900fe2a38549134500f6629869112ad003e01f808317ca17b460b800f0a0200f2007c03f056e020c2f685010bd216fc2d485ad17ca33ac60b804d0f6a26ec4e489c31252122c0ed80851342003c4e784fd03061b244e88bd50e563372042c12b0cc61aa437189b0809b0bbc01f400f809a003c66b8c7119a500f6177803d139100fe5f2803f010a25aa01fcbe5182e02545f28c17007e270c17a88b0807f17b428e812917ca305c0fe808b0a0233ac245803f13a227241e083fd027621e40fc84650162082c1cb403f810a2f9401f408b97ca33ac60b89bb05ea22a2042cbe519d602144bb89e919d62f942f6851d141e28242a3812903aa020c28085e90b7e16a41b38387098e1bb405d86d1141a1a5c50280a3078e154c1d88534810b020c2f68be5010a14743b98a1517ca020c3b98a1117ca17b428080830252075460b840d0a8e022c04ac9a505ea224a045c3671b4a0182042cc1717ca236c4a680410d56122c0314083810617a42d6810f058602941778083982e020c0428117022a20da042c083182e239c08888708107305c5f285e90b5a043c161894d1afa25446758947128a252c04a894281030204105821114c90206531822316a901b667c823904a10196254840d023e099202fc0fd00fe032a02dc4a90041012e45b883f077e21da01bc347021a30ac045400d8646122c2e484270aee012c2a483fd013202742ab855b0aba017c1798c550fd61bdc3878181181e119419786af0cce190c34b81af179a016c0068163060e05b40c480c1052a102c1d88486801b122c025854907fa109c2e48323013202742ad855d00be0bcc62a8181181e119419786f70cce1c3c34b81af179a15dc2ab864300b601943f586af0606003414a83cd02fa0ec401b806d01e210e4064840b1976121a006c48b009615241fe84270b920c8c04c809d0ab6157402f82f318aa06046078465065e1bdc333870f0d2e06bc5e685770aae190c02d80650fd61abc3018303010602140638081001a02d405f80c10852032465d8a79071a2dea064cb65071a29ba060c43906a6169a05fc48b0aba155c2e485a5054210e403680e30e2502d620782a301f10196191830300ca02140b68b7f19762da4006c1651876196c00680f7045e0c3a032c3cd161e00dc0218ac080b70c0c2138c850632016c24983ef07e601940b683cd06ca00dc036821900862ae2032c065016a32ec5be82e316f102d65b382e316c501962178c3b16f203bc0b4405b864606840d28065169a016c0788c3b02fa003407b8085026101960b5816d03122c6c0698ae880bf0c8c025854907fa02742ae855b084e172424580990aee02d464280bf035a06bc0d5805f191e124c51c81a1034a0cb45188189145d017e1f783f3147e28ec03b805f06a2019205fc427016a012c2bb8c85064615241fe809d0ab6155c2e4848b013228cc5e783ef07e628fc05f8a3a816b0c8c025854907fa02742ae855b0aae109c2e4848b013215dc52180b5146a0e541f383e5147a290405fc351191a37b205ac1ad035e06ac05a83e707ca28f4520835100ee081a05ac4091a0a039406f8a37144a28ac02c8c9d0c1a032204ec5770916172421381931b322ff439187250c121b0c2c484a1013a291c52183eb081203941138a24813b321418c8a4507ee124c0d08a3102d605b451680d3145102662bb85210aaa) (ReplayFast.packedGroup 5 0x2f45cd826b053209042ea85ad067e2e14066805901ce375c14783031b6a0a0c5da8233079e061c118402d8baa16b419f8b85005a1264056839b176a02f423d831a805b12646478bb4805705fc0cf808702da2dda011c02300562a82014c029000500ae00f82f705ea000c00c802983f20ee2011c01f05ee008c6048009003e0bd402d4009804e002400c4027803e0bdc011c2f50005006e00d834280430bd40068040803f007c059806a803f008c002801f0a02147428d89cb13a2269c606800f095226f422d80211365008e6068d97001e116c00280270126008c43b4027800a21e44dd89c301da26c2011c0050126155c4dc89c1005e26ba00dcbef00da333a00cc00d002b0214020400d85fa003417782fb000a365c00f88790a3a21f40498876801b0bbc00282fb10fd001e60d8ce11855000e04480070eba225c45e85b90036019c001885503b2228c422807904fe231428c800d0476230a006c01310aa0c842a6802d049a29fa001c00310fe32dc0ef81d50036019c2ed809b054a22f400c88c50a221d740138375118612cc00a40038032231400d8067000e004c16480030aa60fec6c684b31a46244c45688b5001a2112001c007008e172c45e8019118a144444b854d0005006600c801b917a001c26485070952006c65b887f008e07bc02a88c50046373c14980af008600ea011c8bd000e141c009889710aa0c840b988a28037001c009801b0646211200dc8bd112e141c2a681d50dca1b141bc4007800e0a9c1aa4007854e006c16280071146225c45e83670a9a02e4461802300ce011408783670da21aa403084250816103422d88ad196e00a2011c2a70a0e097405b834d0d91006e153875d03be078400d88c3046e01ec31f401b83aa001c44b88bd0a9a228c1538a7f0d922f5436a83150033106c03340079146225c00388c3118a22f40138032800f001c45e885503b2231414485b9112e051c4224007918a22f42888547054e334c1958bef03aa077c0f083e9046a1d4445685530b92000e01381328003001400080350f5e0bdc000c099000e1d1c003800100061cb4020873d001e01cc038811702de190435286e308ea1d0a003c001010a000e0248c0d19c2043c001800700321dcc17a87a080330bd43d5400785ea1e9a001cc0d0e7a1d0c3b987468003003c22d808f000e000404b800300360adc6068d97003201bc01580370e661cf43a187470ee6122c006832d0c4e008a01bc2f50f561e8404587a680571e7417a87368037000c00d802b0f861df4039807116521d8a015c5490f81006e001800f005600dc0318475003500de0398071175a19a433586950c86))) (q (ReplayFast.packedGroup 4 0x1416c4017915e024402688a4800f007c17b82f50006003c00083e10746116c00280250276006c00480070692020401d81a905960b4c0138013002e22cc4578091114a0194458402799c20a9c027805f14960c6a003c005001a002413b833f066a0a64054833d000e030c03f4025803600040048c0d0a3d006e00f82f705ea00566cb8002801b007c17b82f5000630340068015001e116c004801f05ea0d146cb81a90036004c00b88b31162024c4574017803e0cb4004801f05ea005c4558109117d008e2e88064802f007c17a85cb0792122c45380931151000600f800105a2081410982f5001a001400b80cf16a631141638040802f007c00082cd0416084c00c801700a232ac5dd4017803e0bdc17a8017005233d200bc017034600143d9865319c1005e00f800105a20844105821316be32ac5384001803e0bd40068005004601a411484f919ea00040298017170a32c459f80250482094c57e80c50072374c5bb4025804601a427c81e3004608a400b8b85003e000402980051962065c1618105026d005e0d483450003008c0348cf509f208a4004801f05ea001419f8277170a009c2f38025005a2ec40758299048200041298afd006200aa000c001004608a4004806919ea09dc0138c09000a13e42f38025005a2ec400b83b301d6) (q (ReplayFast.packedGroup 3 0x94001800f08b60e8c1cf8007004e0cfc01481a7002633e415a800b0022126400b4013801a00140138025000e00a43d9819f003600241cd8c71034e004c16082c70b6616c400e8537077a121a009c01f05ea0bdc0018001000a009400783a3000e009c0148013053e00343d9819f067e0f8422d801b0012094c015804b00ae20f441d88410046210a015c00703c2006c004800d003e0bdc17a80030002009400785e30656140408781ff094e00ac1ec88b0805707bc02a83d280532fbc67082a700da078416e831a804f001c00f800105ee0bd4001800f0bc6006c1a4802719c20a9c02f863f01fe01fa013c349001a) (ReplayFast.packedGroup 1 0x1400f82f505ee000400c801503f9000600f8021001a00042808009003e0bdc17a80050036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20724 : (runProg 6 (evenMask 217) (s20724,get4 s20724 0) p20724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h84 h94 h96 h100 h109 h110 h114 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u112 := (R u126 (R u110 (R u109 Z2377 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2380 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2382 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2384 109) 110) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s20724 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4655 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,(R (R Z5772 u106 106) u112 112),Z969,Z969⟩,(R Z2053 u36 36),Z3321⟩,⟨⟨Z247,(R (R Z4816 u76 76) u106 106),Z247,Z247⟩,⟨(R u71 Z1172 71),Z6793,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u109 Z2334 109),Z3645⟩,⟨⟨(R u65 Z422 65),(R (R Z5018 u78 78) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 (R u20 Z1414 20) 28),Z6975,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,Z2666,Z3860⟩,⟨⟨(R u7 Z707 7),(R Z5398 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1845 100),Z7393,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2890,(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4699,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z986 20),Z5866,(R u20 Z986 20),(R u20 Z986 20)⟩,(R Z2159 u46 46),Z3388⟩,⟨⟨(R u7 Z316 7),(R (R Z4865 u76 76) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1253 57),Z6816,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R (R Z2478 u46 46) u64 64),Z3707⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),Z5208,(R (R (R Z492 u76 76) u78 78) u106 106),(R (R (R Z492 u76 76) u78 78) u106 106)⟩,⟨(R u62 Z1509 62),Z7055,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2719,Z3883⟩,⟨⟨(R u71 Z746 71),Z5426,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1863 100),Z7587,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u57 Z2945 57),(R Z4331 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4746 u76 76) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,Z6661,Z1076,Z1076⟩,Z2222,Z3454⟩,⟨⟨(R u71 Z333 71),(R Z4896 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6875,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,Z2581,Z3760⟩,⟨⟨Z547,Z5307,Z547,Z547⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z7107,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,(R u62 Z2777 62),(R Z4014 u76 76)⟩,⟨⟨(R u1 Z825 1),(R (R Z5488 u112 112) u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1928,Z7822,Z1928,Z1928⟩,(R u63 (R u57 Z3019 57) 63),(R Z4379 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4792 u76 76) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),Z6749,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2246,Z3566⟩,⟨⟨(R u71 Z365 71),(R Z4950 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1386,Z6897,Z1386,Z1386⟩,Z2645,Z3806⟩,⟨⟨(R u28 Z566 28),(R Z5369 u102 102),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1704 65),Z7263,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2848,(R Z4060 u78 78)⟩,⟨⟨Z907,(R Z5575 u114 114),Z907,Z907⟩,(R u7 Z1996 7),(R Z3092 u64 64),(R Z4570 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4666 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z974 20),(R Z5802 u114 114),(R u20 Z974 20),(R u20 Z974 20)⟩,(R (R Z2080 u102 102) u112 112),Z3335⟩,⟨⟨Z270,(R Z4821 u76 76),Z270,Z270⟩,⟨(R u20 Z1195 20),Z6798,(R u20 Z1195 20),(R u20 Z1195 20)⟩,Z2401,Z3663⟩,⟨⟨(R u65 Z430 65),(R (R Z5043 u78 78) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,Z7020,Z1461,Z1461⟩,Z2671,Z3866⟩,⟨⟨(R u7 Z716 7),(R Z5404 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1849 100),Z7490,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R Z2902 u64 64),(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4711,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 (R u20 Z990 20) 28),Z6081,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,Z2191,Z3415⟩,⟨⟨(R u71 Z320 71),(R Z4871 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1270 121),Z6821,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u57 Z2509 57),Z3713⟩,⟨⟨Z514,Z5217,Z514,Z514⟩,⟨(R u62 Z1520 62),Z7070,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2743 u61 61),(R Z3895 u76 76)⟩,⟨⟨Z758,(R Z5462 u102 102),Z758,Z758⟩,⟨(R u100 Z1867 100),Z7621,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u121 Z2955 121),(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4769 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,Z6713,Z1088,Z1088⟩,Z2233,Z3470⟩,⟨⟨(R u7 Z337 7),(R Z4922 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,Z6884,Z1341,Z1341⟩,Z2613,Z3775⟩,⟨⟨(R u28 Z552 28),(R Z5320 u112 112),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z7158,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,(R u62 Z2786 62),(R (R Z4024 u76 76) u112 112)⟩,⟨⟨(R u65 Z847 65),(R Z5494 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1948 u46 46),Z7831,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u63 (R u57 Z3030 57) 63),Z4404⟩⟩,⟨⟨⟨Z141,(R Z4796 u76 76),Z141,Z141⟩,⟨(R u7 Z1143 7),Z6757,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2254,Z3594⟩,⟨⟨(R u71 Z369 71),(R (R Z4959 u78 78) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1390 u92 92),Z6912,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2652,Z3824⟩,⟨⟨(R Z646 u78 78),(R (R Z5376 u106 106) u114 114),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1735 u36 36),Z7284,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2864,(R Z4103 u78 78)⟩,⟨⟨(R (R Z916 u84 84) u114 114),(R Z5720 u102 102),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,(R u71 Z2012 71),(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z4584 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4675 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 (R u20 Z978 20) 28),(R (R Z5838 u112 112) u114 114),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,(R u121 (R u109 Z2121 109) 121),Z3359⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4853 u76 76) u102 102) u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u96 Z1222 96),Z6806,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u109 Z2440 109),Z3672⟩,⟨⟨Z452,Z5194,Z452,Z452⟩,⟨(R Z1473 u61 61),Z7032,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u20 Z2679 20),Z3875⟩,⟨⟨(R u7 Z723 7),Z5410,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1853 100),Z7498,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2914,Z4295⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4724,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1047,Z6273,Z1047,Z1047⟩,Z2200,Z3428⟩,⟨⟨(R u71 Z325 71),(R (R Z4884 u76 76) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),Z6850,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u57 Z2522 57),Z3719⟩,⟨⟨Z519,(R (R Z5262 u102 102) u114 114),Z519,Z519⟩,⟨(R Z1574 u32 32),Z7084,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2761,(R Z3990 u76 76)⟩,⟨⟨(R Z779 u32 32),(R Z5468 u106 106),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1871,Z7625,Z1871,Z1871⟩,(R u121 Z2962 121),Z4350⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4777 u76 76) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,Z6719,Z1103,Z1103⟩,Z2237,Z3501⟩,⟨⟨(R u7 Z341 7),(R Z4935 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1349 28),Z6888,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2629,Z3782⟩,⟨⟨(R u28 Z556 28),Z5324,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u1 Z1672 1),Z7202,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 Z2792 62),(R Z4031 u76 76)⟩,⟨⟨(R u65 Z854 65),Z5500,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1981 7),(R u57 Z3034 57),Z4415⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4803 u76 76) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),Z6762,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2264 u36 36),Z3610⟩,⟨⟨(R u1 Z389 1),(R (R Z4973 u78 78) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1397 28),Z6932,(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2658,Z3829⟩,⟨⟨Z657,(R Z5380 u106 106),Z657,Z657⟩,⟨(R Z1788 u36 36),Z7293,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2875 u127 127),Z4192⟩,⟨⟨Z943,(R (R Z5741 u102 102) u114 114),Z943,Z943⟩,(R u71 Z2019 71),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z4603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4688 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z982 20),(R Z5855 u114 114),(R u20 Z982 20),(R u20 Z982 20)⟩,(R u121 (R u109 Z2128 109) 121),Z3382⟩,⟨⟨(R u7 Z309 7),(R (R Z4859 u76 76) u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1231 u84 84),Z6812,(R Z1231 u84 84),(R Z1231 u84 84)⟩,Z2463,Z3689⟩,⟨⟨Z461,(R Z5201 u112 112),Z461,Z461⟩,⟨(R (R Z1497 u94 94) u125 125),Z7040,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u100 Z2698 100),Z3879⟩,⟨⟨(R u71 Z739 71),(R Z5420 u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1858 100),Z7557,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R (R Z2928 u118 118) u128 128),Z4306⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4737 u76 76) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1067,Z6581,Z1067,Z1067⟩,Z2215,Z3446⟩,⟨⟨(R u71 Z329 71),(R (R Z4890 u76 76) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z1299 28),Z6864,(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R u121 Z2550 121),Z3756⟩,⟨⟨(R Z541 u76 76),(R (R Z5292 u112 112) u114 114),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u96 Z1584 96),Z7092,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4008 u76 76) u102 102)⟩,⟨⟨Z811,(R Z5475 u114 114),Z811,Z811⟩,⟨(R Z1897 u45 45),Z7632,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u62 (R u57 Z2970 57) 62),Z4358⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4785 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6733,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2241,Z3522⟩,⟨⟨(R u71 Z361 71),(R (R Z4946 u78 78) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1378,Z6893,Z1378,Z1378⟩,Z2635,Z3787⟩,⟨⟨(R u28 Z562 28),Z5336,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u65 Z1694 65),Z7224,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2832,(R Z4042 u76 76)⟩,⟨⟨(R u20 Z877 20),(R Z5540 u102 102),(R u20 Z877 20),(R u20 Z877 20)⟩,(R u7 Z1990 7),(R u121 Z3058 121),(R Z4547 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4808 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),Z6776,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u110 (R u109 Z2322 109) 110),Z3632⟩,⟨⟨Z410,(R (R Z5008 u78 78) u102 102),Z410,Z410⟩,⟨(R u28 Z1404 28),Z6964,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2662,Z3835⟩,⟨⟨(R Z674 u46 46),Z5386,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u100 Z1797 100),Z7378,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2879,Z4254⟩,⟨⟨(R Z964 u84 84),(R (R Z5755 u106 106) u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,Z2030,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4656 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z971 20),(R (R Z5777 u106 106) u114 114),(R u20 Z971 20),(R u20 Z971 20)⟩,(R Z2055 u36 36),Z3323⟩,⟨⟨Z265,(R Z4817 u76 76),Z265,Z265⟩,⟨(R u71 Z1174 71),Z6794,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u109 Z2336 109),Z3647⟩,⟨⟨(R u65 Z424 65),(R (R Z5019 u78 78) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,Z6980,Z1447,Z1447⟩,Z2667,Z3861⟩,⟨⟨(R u7 Z710 7),(R Z5399 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1846 100),Z7398,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2897,(R Z4275 u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4702,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 (R u20 Z987 20) 28),Z5869,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,(R Z2161 u46 46),Z3390⟩,⟨⟨(R u7 Z317 7),(R (R Z4866 u76 76) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1254 57),Z6817,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R Z2479 u64 64),Z3708⟩,⟨⟨Z500,(R Z5211 u102 102),Z500,Z500⟩,⟨(R u62 Z1510 62),Z7056,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2729,Z3884⟩,⟨⟨(R u71 Z748 71),(R (R Z5458 u102 102) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1864 100),Z7603,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u57 Z2946 57),(R Z4332 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4748 u76 76) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,Z6677,Z1077,Z1077⟩,Z2223,Z3456⟩,⟨⟨Z334,(R Z4899 u76 76),Z334,Z334⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6878,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2582,Z3762⟩,⟨⟨(R u28 Z549 28),(R Z5316 u102 102),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z7113,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,(R u62 Z2780 62),(R Z4015 u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5489 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,Z7824,Z1931,Z1931⟩,(R u57 Z3020 57),(R Z4383 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4793 u76 76) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),Z6751,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2248,Z3569⟩,⟨⟨(R u71 Z366 71),(R Z4952 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1387,Z6898,Z1387,Z1387⟩,Z2646,Z3808⟩,⟨⟨Z599,(R Z5370 u102 102),Z599,Z599⟩,⟨Z1706,Z7273,Z1706,Z1706⟩,Z2852,(R Z4067 u78 78)⟩,⟨⟨(R (R Z912 u84 84) u114 114),Z5582,(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,(R u7 Z1997 7),Z3105,(R Z4571 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4667 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u28 (R u20 Z975 20) 28),(R Z5805 u114 114),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,Z2083,Z3351⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4823 u76 76),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u96 Z1210 96),Z6801,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u63 Z2407 63),Z3665⟩,⟨⟨(R u65 Z431 65),(R (R Z5045 u78 78) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1464,Z7021,Z1464,Z1464⟩,(R u20 Z2673 20),Z3868⟩,⟨⟨(R u7 Z719 7),(R Z5405 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1850 100),Z7494,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R Z2904 u64 64),(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4715,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,Z6089,Z1023,Z1023⟩,Z2194,Z3422⟩,⟨⟨(R u71 Z321 71),(R Z4873 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1271 121),Z6827,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 Z2512 57),Z3715⟩,⟨⟨Z515,Z5220,Z515,Z515⟩,⟨Z1553,Z7078,Z1553,Z1553⟩,(R Z2744 u61 61),Z3955⟩,⟨⟨Z762,(R Z5464 u106 106),Z762,Z762⟩,⟨(R u100 Z1868 100),Z7622,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R u121 Z2956 121),(R Z4343 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4773 u76 76) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1098,Z6715,Z1098,Z1098⟩,Z2234,Z3471⟩,⟨⟨(R u7 Z338 7),(R Z4923 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1344 28),Z6885,(R u28 Z1344 28),(R u28 Z1344 28)⟩,Z2619,Z3776⟩,⟨⟨Z553,(R Z5321 u114 114),Z553,Z553⟩,⟨Z1659,Z7168,Z1659,Z1659⟩,(R u62 Z2787 62),(R (R Z4026 u76 76) u114 114)⟩,⟨⟨(R u65 Z849 65),(R Z5496 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1949 u46 46),Z7846,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u63 (R u57 Z3031 57) 63),Z4407⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4797 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1145 7),Z6758,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2255,Z3595⟩,⟨⟨(R u71 Z370 71),(R (R Z4960 u78 78) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1391 u92 92),Z6918,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2655,Z3826⟩,⟨⟨Z653,(R Z5377 u106 106),Z653,Z653⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),Z7287,(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,(R Z2872 u127 127),(R Z4111 u78 78)⟩,⟨⟨Z917,(R (R Z5738 u102 102) u114 114),Z917,Z917⟩,(R u71 Z2013 71),(R (R Z3121 u92 92) u122 122),(R Z4594 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4683 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 (R u20 Z979 20) 28),(R (R Z5841 u112 112) u114 114),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,(R u121 Z2123 121),Z3375⟩,⟨⟨(R u7 Z305 7),(R (R Z4854 u76 76) u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u96 Z1223 96),Z6807,(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R (R Z2452 u112 112) u127 127),Z3674⟩,⟨⟨Z453,(R Z5197 u102 102),Z453,Z453⟩,⟨Z1487,Z7036,Z1487,Z1487⟩,(R u20 Z2681 20),Z3876⟩,⟨⟨(R u7 Z725 7),Z5412,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1854 100),Z7499,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2923,Z4296⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4734 u76 76) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,Z6329,Z1049,Z1049⟩,Z2207,Z3430⟩,⟨⟨(R u71 Z326 71),(R (R Z4886 u76 76) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),Z6854,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2544 121),Z3722⟩,⟨⟨Z535,(R Z5264 u102 102),Z535,Z535⟩,⟨(R u96 Z1580 96),Z7088,(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2764,(R Z3991 u76 76)⟩,⟨⟨Z780,(R Z5470 u106 106),Z780,Z780⟩,⟨(R Z1893 u45 45),Z7627,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u121 Z2963 121),Z4351⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4778 u76 76) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,Z6720,Z1114,Z1114⟩,Z2238,Z3503⟩,⟨⟨(R u7 Z342 7),(R Z4937 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1351 28),Z6889,(R u28 Z1351 28),(R u28 Z1351 28)⟩,Z2632,Z3783⟩,⟨⟨(R u28 Z558 28),Z5325,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u1 Z1675 1),Z7213,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2825,(R Z4032 u76 76)⟩,⟨⟨(R u65 Z856 65),Z5501,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1984 7),(R u121 Z3046 121),Z4416⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4804 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),Z6763,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2267 u36 36),Z3611⟩,⟨⟨(R u1 Z392 1),(R Z4975 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1398 28),Z6933,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2659,Z3830⟩,⟨⟨Z660,(R Z5383 u112 112),Z660,Z660⟩,⟨(R Z1789 u36 36),Z7294,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2876 u127 127),Z4235⟩,⟨⟨Z954,(R Z5747 u102 102),Z954,Z954⟩,(R u71 Z2021 71),(R u63 Z3231 63),Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4695,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z983 20),(R Z5857 u114 114),(R u20 Z983 20),(R u20 Z983 20)⟩,Z2145,Z3384⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4861 u76 76) u106 106) u112 112),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u57 Z1239 57),Z6813,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2472,Z3690⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),Z5204,(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7048,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u100 Z2700 100),Z3880⟩,⟨⟨(R u71 Z740 71),(R Z5421 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1859 100),Z7576,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R (R Z2930 u118 118) u128 128),Z4308⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4741 u76 76) u78 78) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1070,Z6633,Z1070,Z1070⟩,Z2217,Z3447⟩,⟨⟨(R u71 Z330 71),(R (R Z4891 u76 76) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 Z1300 28),Z6866,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R u121 Z2551 121),Z3757⟩,⟨⟨(R Z543 u76 76),(R Z5299 u114 114),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u96 Z1585 96),Z7093,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R u1 Z814 1),Z5476,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u109 Z1914 109),Z7703,(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u62 (R u57 Z2971 57) 62),Z4359⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4788 u76 76) u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6734,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2242,Z3524⟩,⟨⟨(R u71 Z362 71),(R Z4947 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1381,Z6894,Z1381,Z1381⟩,Z2640,Z3789⟩,⟨⟨(R u28 Z563 28),Z5338,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1695 65),Z7225,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u63 Z2833 63),(R Z4043 u76 76)⟩,⟨⟨(R u20 Z879 20),(R Z5549 u106 106),(R u20 Z879 20),(R u20 Z879 20)⟩,(R u7 Z1992 7),(R u121 Z3059 121),(R Z4548 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4809 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),Z6779,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u110 (R u109 Z2325 109) 110),Z3635⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5015 u78 78) u106 106) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 (R u20 Z1408 20) 28),Z6965,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,Z2663,Z3854⟩,⟨⟨(R Z676 u46 46),Z5387,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u100 Z1799 100),Z7380,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2881,Z4256⟩,⟨⟨(R Z966 u84 84),(R Z5759 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2038,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4662 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 (R u20 Z972 20) 28),(R Z5797 u112 112),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,(R u100 Z2062 100),Z3326⟩,⟨⟨Z267,(R (R Z4819 u76 76) u112 112),Z267,Z267⟩,⟨(R u71 Z1175 71),Z6795,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u109 Z2339 109),Z3649⟩,⟨⟨(R u65 Z427 65),(R Z5027 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1455,Z7016,Z1455,Z1455⟩,Z2668,Z3862⟩,⟨⟨(R u7 Z713 7),(R Z5400 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1847 100),Z7421,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R Z2899 u64 64),Z4278⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4703,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 (R u20 Z988 20) 28),Z6017,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,(R Z2162 u46 46),Z3405⟩,⟨⟨(R u71 Z318 71),(R (R Z4869 u76 76) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1265 121),Z6818,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2480 u46 46) u64 64),Z3710⟩,⟨⟨Z503,(R Z5212 u106 106),Z503,Z503⟩,⟨(R u62 Z1518 62),Z7068,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2735,Z3885⟩,⟨⟨(R u71 Z749 71),(R Z5459 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1865 100),Z7612,(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u57 Z2947 57),Z4334⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4749 u76 76) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,Z6685,Z1079,Z1079⟩,Z2226,Z3458⟩,⟨⟨(R u7 Z335 7),(R Z4901 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6881,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2585,Z3763⟩,⟨⟨Z550,(R Z5317 u106 106),Z550,Z550⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z7117,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,(R u62 Z2781 62),(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R u65 Z843 65),(R Z5491 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,Z7827,Z1937,Z1937⟩,(R u57 Z3021 57),(R Z4399 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4794 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),Z6753,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2249,Z3570⟩,⟨⟨(R u71 Z367 71),(R (R Z4955 u78 78) u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1388 u92 92),Z6899,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2649,Z3809⟩,⟨⟨(R Z625 u45 45),(R Z5371 u102 102),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1712,Z7275,Z1712,Z1712⟩,Z2855,(R (R Z4079 u78 78) u102 102)⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z5584,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,(R u71 Z2007 71),(R (R Z3118 u122 122) u128 128),(R Z4582 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4668 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z976 20),Z5807,(R u20 Z976 20),(R u20 Z976 20)⟩,(R u57 Z2086 57),Z3353⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4824 u76 76),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1212,Z6803,Z1212,Z1212⟩,(R Z2423 u45 45),Z3670⟩,⟨⟨Z436,(R Z5052 u78 78),Z436,Z436⟩,⟨(R Z1470 u61 61),Z7025,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u20 Z2675 20),Z3873⟩,⟨⟨(R u7 Z720 7),(R Z5406 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1851 100),Z7496,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2910,(R Z4292 u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4716,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,Z6149,Z1032,Z1032⟩,Z2196,Z3425⟩,⟨⟨(R u71 Z322 71),(R Z4874 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1274 121),Z6835,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u57 Z2518 57),Z3716⟩,⟨⟨Z517,(R Z5229 u114 114),Z517,Z517⟩,⟨(R u63 Z1566 63),Z7082,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2757,(R (R Z3975 u76 76) u78 78)⟩,⟨⟨Z771,(R (R Z5466 u106 106) u112 112),Z771,Z771⟩,⟨(R u100 Z1869 100),Z7623,(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R u121 Z2957 121),(R Z4346 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4774 u76 76) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1101,Z6716,Z1101,Z1101⟩,Z2235,Z3472⟩,⟨⟨(R u7 Z339 7),(R (R Z4927 u78 78) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1346 28),Z6886,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2620,Z3778⟩,⟨⟨(R u28 Z554 28),Z5322,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u1 Z1663 1),Z7183,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 Z2789 62),(R (R Z4028 u76 76) u114 114)⟩,⟨⟨(R u65 Z851 65),(R Z5497 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1950 u46 46),Z7847,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u57 Z3032 57),Z4408⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4799 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),Z6760,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2258,Z3596⟩,⟨⟨Z386,(R Z4964 u78 78),Z386,Z386⟩,⟨(R Z1392 u92 92),Z6919,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2656,Z3827⟩,⟨⟨Z654,(R Z5378 u106 106),Z654,Z654⟩,⟨Z1779,Z7290,Z1779,Z1779⟩,(R Z2873 u127 127),(R Z4115 u78 78)⟩,⟨⟨(R u20 Z924 20),(R (R Z5739 u102 102) u114 114),(R u20 Z924 20),(R u20 Z924 20)⟩,(R u71 Z2016 71),(R (R (R Z3123 u92 92) u122 122) u128 128),(R Z4598 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4684 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z980 20),(R Z5844 u112 112),(R u20 Z980 20),(R u20 Z980 20)⟩,(R u121 Z2125 121),Z3376⟩,⟨⟨(R u7 Z306 7),(R (R Z4856 u76 76) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1224,Z6809,Z1224,Z1224⟩,Z2459,Z3675⟩,⟨⟨Z456,(R Z5198 u106 106),Z456,Z456⟩,⟨(R (R Z1495 u94 94) u125 125),Z7038,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u20 Z2684 20),Z3877⟩,⟨⟨(R u71 Z733 71),Z5413,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1856 100),Z7518,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R (R Z2925 u118 118) u128 128),Z4298⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4735 u76 76) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1051,Z6337,Z1051,Z1051⟩,Z2210,Z3443⟩,⟨⟨(R u71 Z327 71),(R (R Z4887 u76 76) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),Z6855,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2547 121),Z3732⟩,⟨⟨Z538,(R Z5265 u102 102),Z538,Z538⟩,⟨(R u96 Z1581 96),Z7090,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R (R Z2766 u118 118) u125 125),(R Z3993 u76 76)⟩,⟨⟨(R Z783 u32 32),(R Z5471 u106 106),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1894,Z7630,Z1894,Z1894⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4352⟩⟩,⟨⟨⟨Z87,(R Z4782 u76 76),Z87,Z87⟩,⟨(R (R Z1124 u94 94) u118 118),Z6731,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2239,Z3505⟩,⟨⟨(R u7 Z343 7),(R Z4938 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1355,Z6890,Z1355,Z1355⟩,Z2633,Z3784⟩,⟨⟨(R u28 Z560 28),(R Z5333 u112 112),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1689 65),Z7216,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u63 Z2827 63),(R Z4036 u76 76)⟩,⟨⟨Z864,Z5504,Z864,Z864⟩,(R u7 Z1986 7),(R u121 Z3047 121),(R (R Z4515 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4806 u76 76) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),Z6764,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u100 Z2276 100),Z3613⟩,⟨⟨(R u1 Z398 1),(R Z4977 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 (R u20 Z1402 20) 28),Z6934,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,Z2660,Z3831⟩,⟨⟨Z663,(R Z5384 u114 114),Z663,Z663⟩,⟨(R Z1790 u36 36),Z7295,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R Z2877 u127 127),Z4247⟩,⟨⟨Z958,(R Z5750 u102 102),Z958,Z958⟩,(R u71 Z2022 71),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 (R u20 Z984 20) 28),(R Z5858 u114 114),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,Z2151,Z3385⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4862 u76 76) u106 106) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1242 57),Z6814,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2475 u46 46) u64 64),Z3691⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u106 106),Z5205,(R (R (R Z489 u76 76) u78 78) u106 106),(R (R (R Z489 u76 76) u78 78) u106 106)⟩,⟨(R Z1499 u125 125),Z7049,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u100 Z2709 100),Z3881⟩,⟨⟨(R u71 Z742 71),(R Z5424 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1860 100),Z7584,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u57 Z2939 57),Z4315⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4742 u76 76) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1072,Z6641,Z1072,Z1072⟩,Z2219,Z3449⟩,⟨⟨(R u71 Z331 71),(R (R Z4892 u76 76) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z1302 28),Z6868,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R Z2556 u114 114),Z3758⟩,⟨⟨(R Z544 u76 76),(R Z5300 u114 114),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1605 u127 127),Z7103,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R Z2771 u125 125),(R (R Z4011 u76 76) u106 106)⟩,⟨⟨(R u1 Z817 1),Z5478,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1920 u102 102),Z7798,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u62 (R u57 Z2972 57) 62),Z4362⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4789 u76 76) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,Z6735,Z1129,Z1129⟩,Z2243,Z3531⟩,⟨⟨(R u71 Z363 71),(R Z4948 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1384,Z6895,Z1384,Z1384⟩,Z2643,Z3801⟩,⟨⟨Z564,(R (R Z5366 u102 102) u112 112),Z564,Z564⟩,⟨(R u65 Z1698 65),Z7226,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u63 Z2834 63),(R Z4044 u76 76)⟩,⟨⟨Z882,Z5557,Z882,Z882⟩,(R u7 Z1993 7),(R u121 Z3060 121),(R Z4554 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4810 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),Z6780,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u110 (R u109 Z2330 109) 110),Z3642⟩,⟨⟨(R u65 Z418 65),(R (R Z5016 u78 78) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 (R u20 Z1409 20) 28),Z6969,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,Z2664,Z3858⟩,⟨⟨(R Z677 u46 46),Z5388,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1805,Z7383,Z1805,Z1805⟩,Z2884,Z4259⟩,⟨⟨(R Z967 u84 84),(R (R Z5769 u106 106) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2044,Z3317,(R (R Z4650 u112 112) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4663 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z973 20),(R Z5800 u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u100 Z2075 100),Z3328⟩,⟨⟨Z268,(R (R Z4820 u76 76) u114 114),Z268,Z268⟩,⟨Z1182,Z6797,Z1182,Z1182⟩,(R (R u109 Z2347 109) u125 125),Z3651⟩,⟨⟨(R u65 Z428 65),(R (R Z5040 u78 78) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1459,Z7017,Z1459,Z1459⟩,(R u20 Z2670 20),Z3863⟩,⟨⟨(R u7 Z714 7),(R Z5401 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1848 100),Z7488,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z2900 u64 64),Z4279⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4704,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z989 20),Z6029,(R u20 Z989 20),(R u20 Z989 20)⟩,Z2189,Z3413⟩,⟨⟨(R u71 Z319 71),(R (R Z4870 u76 76) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1268 121),Z6820,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2507,Z3712⟩,⟨⟨Z506,(R Z5215 u112 112),Z506,Z506⟩,⟨(R u62 Z1519 62),Z7069,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R Z2741 u61 61),Z3886⟩,⟨⟨(R u71 Z751 71),(R Z5461 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1866 100),Z7615,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R (R u57 Z2948 57) u61 61),Z4335⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4768 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,Z6705,Z1082,Z1082⟩,Z2232,Z3469⟩,⟨⟨(R u7 Z336 7),(R Z4921 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6883,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2586,Z3764⟩,⟨⟨Z551,Z5318,Z551,Z551⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z7124,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,(R u62 Z2783 62),(R (R Z4023 u76 76) u112 112)⟩,⟨⟨(R u65 Z845 65),(R Z5492 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1945 u46 46),Z7830,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u63 (R u57 Z3029 57) 63),Z4403⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4795 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),Z6755,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2252,Z3589⟩,⟨⟨(R u71 Z368 71),(R (R Z4956 u78 78) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1389 u92 92),Z6900,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2651,Z3823⟩,⟨⟨(R u109 Z644 109),(R Z5373 u106 106),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1729,Z7278,Z1729,Z1729⟩,Z2858,(R (R Z4095 u78 78) u112 112)⟩,⟨⟨(R (R Z914 u84 84) u114 114),(R (R Z5719 u102 102) u114 114),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,(R u71 Z2010 71),(R (R (R Z3119 u92 92) u122 122) u128 128),(R Z4583 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4674 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z977 20),Z5808,(R u20 Z977 20),(R u20 Z977 20)⟩,(R u57 Z2099 57),Z3355⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4852 u76 76) u102 102) u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u96 Z1217 96),Z6804,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R u109 Z2438 109),Z3671⟩,⟨⟨Z440,(R Z5054 u78 78),Z440,Z440⟩,⟨(R Z1472 u61 61),Z7028,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2677,Z3874⟩,⟨⟨(R u7 Z722 7),Z5408,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1852 100),Z7497,(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2911,Z4294⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4723,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,Z6213,Z1046,Z1046⟩,Z2198,Z3427⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4883 u76 76) u112 112) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),Z6837,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u57 Z2521 57),Z3718⟩,⟨⟨Z518,Z5233,Z518,Z518⟩,⟨(R u63 Z1569 63),Z7083,(R u63 Z1569 63),(R u63 Z1569 63)⟩,Z2758,(R Z3986 u76 76)⟩,⟨⟨Z773,(R (R Z5467 u106 106) u114 114),Z773,Z773⟩,⟨(R u100 Z1870 100),Z7624,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R u121 Z2961 121),(R Z4347 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4775 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1102,Z6717,Z1102,Z1102⟩,Z2236,Z3500⟩,⟨⟨(R u7 Z340 7),(R (R Z4931 u78 78) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1347 28),Z6887,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2623,Z3780⟩,⟨⟨Z555,Z5323,Z555,Z555⟩,⟨(R u1 Z1666 1),Z7199,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u62 Z2790 62),(R Z4030 u76 76)⟩,⟨⟨(R u65 Z853 65),Z5499,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1977,Z7852,Z1977,Z1977⟩,(R u57 Z3033 57),Z4411⟩⟩,⟨⟨⟨Z194,(R (R Z4802 u76 76) u102 102),Z194,Z194⟩,⟨(R u7 Z1148 7),Z6761,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2261,Z3606⟩,⟨⟨Z387,(R (R Z4972 u78 78) u112 112),Z387,Z387⟩,⟨(R u28 (R u20 Z1396 20) 28),Z6920,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,Z2657,Z3828⟩,⟨⟨Z655,(R Z5379 u106 106),Z655,Z655⟩,⟨(R Z1787 u36 36),Z7292,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2874,(R Z4116 u78 78)⟩,⟨⟨(R u20 Z926 20),(R (R Z5740 u102 102) u114 114),(R u20 Z926 20),(R u20 Z926 20)⟩,(R u71 Z2018 71),(R u62 Z3192 62),Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4687 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 (R u20 Z981 20) 28),(R Z5854 u114 114),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,(R u121 (R u109 Z2126 109) 121),Z3378⟩,⟨⟨(R u7 Z308 7),(R (R Z4857 u76 76) u102 102),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u96 Z1228 96),Z6811,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2461,Z3677⟩,⟨⟨Z459,Z5199,Z459,Z459⟩,⟨(R (R Z1496 u94 94) u125 125),Z7039,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2697,Z3878⟩,⟨⟨(R u71 Z736 71),Z5415,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1857 100),Z7520,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R (R Z2926 u118 118) u128 128),Z4300⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4736 u76 76) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1058,Z6521,Z1058,Z1058⟩,Z2212,Z3445⟩,⟨⟨(R u71 Z328 71),(R (R Z4889 u76 76) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1288,Z6856,Z1288,Z1288⟩,(R u121 Z2548 121),Z3754⟩,⟨⟨(R Z540 u76 76),(R Z5266 u102 102),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u96 Z1582 96),Z7091,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R (R Z2767 u118 118) u125 125),(R Z3995 u76 76)⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R Z5474 u112 112),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨(R Z1895 u45 45),Z7631,(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R u62 (R u57 Z2966 57) 62),Z4356⟩⟩,⟨⟨⟨Z88,(R Z4784 u76 76),Z88,Z88⟩,⟨(R (R Z1126 u94 94) u118 118),Z6732,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2240,Z3519⟩,⟨⟨(R u7 Z344 7),(R (R Z4945 u78 78) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,Z6892,Z1358,Z1358⟩,Z2634,Z3786⟩,⟨⟨Z561,(R Z5334 u114 114),Z561,Z561⟩,⟨(R u65 Z1692 65),Z7223,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u63 Z2830 63),(R Z4038 u76 76)⟩,⟨⟨(R u20 Z875 20),Z5506,(R u20 Z875 20),(R u20 Z875 20)⟩,(R u7 Z1987 7),(R u121 Z3048 121),(R Z4535 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4807 u76 76) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),Z6765,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R Z2291 u76 76) u106 106) u112 112),Z3620⟩,⟨⟨(R u1 Z401 1),(R (R (R Z5006 u78 78) u102 102) u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u28 (R u20 Z1403 20) 28),Z6959,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,Z2661,Z3833⟩,⟨⟨Z664,Z5385,Z664,Z664⟩,⟨Z1791,Z7330,Z1791,Z1791⟩,Z2878,Z4248⟩,⟨⟨Z961,(R (R Z5754 u106 106) u112 112),Z961,Z961⟩,(R u71 Z2023 71),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4698,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 (R u20 Z985 20) 28),(R Z5860 u114 114),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,(R Z2157 u46 46),Z3386⟩,⟨⟨(R u7 Z315 7),(R (R Z4863 u76 76) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),Z6815,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2477 u46 46) u64 64),Z3696⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z5206,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R u62 Z1507 62),Z7054,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R (R Z2714 u84 84) u114 114),Z3882⟩,⟨⟨(R u71 Z745 71),(R Z5425 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1861 100),Z7586,(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R u57 Z2940 57),(R Z4330 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4745 u76 76) u78 78) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1075,Z6653,Z1075,Z1075⟩,Z2220,Z3452⟩,⟨⟨(R u71 Z332 71),(R Z4895 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1313,Z6872,Z1313,Z1313⟩,Z2576,Z3759⟩,⟨⟨Z545,(R Z5301 u114 114),Z545,Z545⟩,⟨(R u96 Z1640 96),Z7105,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u62 Z2774 62),(R (R Z4012 u76 76) u106 106)⟩,⟨⟨(R u1 Z823 1),Z5479,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,Z7818,Z1925,Z1925⟩,Z3018,Z4364⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4790 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),Z6744,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2245,Z3534⟩,⟨⟨(R u71 Z364 71),(R Z4949 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1385,Z6896,Z1385,Z1385⟩,Z2644,Z3803⟩,⟨⟨(R u28 Z565 28),(R (R Z5367 u102 102) u114 114),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u65 Z1703 65),Z7246,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u63 Z2836 63),(R Z4059 u78 78)⟩,⟨⟨Z895,(R Z5570 u112 112),Z895,Z895⟩,(R u7 Z1995 7),Z3071,(R (R Z4562 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4811 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),Z6790,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u109 Z2332 109),Z3644⟩,⟨⟨(R u65 Z421 65),(R (R Z5017 u78 78) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1410 28),Z6970,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2665,Z3859⟩,⟨⟨Z705,(R (R Z5397 u112 112) u114 114),Z705,Z705⟩,⟨Z1817,Z7389,Z1817,Z1817⟩,Z2888,Z4260⟩,⟨⟨(R Z968 u84 84),(R (R Z5771 u106 106) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,(R Z2052 u36 36),Z3319,(R Z4654 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20724 ok20724)
