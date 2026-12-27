import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s24985 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026940568519524363) (lf 90117) (lf 90117)) (node (lf 7449485359) (lf 8412634137495366893632) (lf 7449485359) (lf 7449485359)) (node (lf 1108007568621060294) (lf 1044917586317459468) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3162383)) (node (node (lf 112711552966797) (lf 7516782616) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953575583) (lf 136347495825480) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 7969876227838769135638) (lf 15101321375) (lf 15101321375)) (lf 3244369)) (node (node (lf 18143619768329) (lf 8412634117704157593628) (lf 18143619768329) (lf 18143619768329)) (node (lf 48933166964805) (lf 1035951067114553440) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805324288199) (lf 1044931881713664038) (lf 135805324288199) (lf 135805324288199)) (lf 3506557)) (node (node (lf 123708011454621) (lf 8412697176895033917484) (lf 123708011454621) (lf 123708011454621)) (node (lf 7449862223) (lf 792708304429416456) (lf 7449862223) (lf 7449862223)) (lf 679987) (lf 1008906381149601846))) (node (node (node (lf 1335443) (lf 125351439925259) (lf 1335443) (lf 1335443)) (node (lf 4362477613) (lf 9150566950839874437184) (lf 4362477613) (lf 4362477613)) (node (lf 66526426767385) (lf 909804095509135372) (lf 66526426767385) (lf 66526426767385)) (lf 3473693)) (node (node (lf 1302663) (lf 1026940568519524376) (lf 1302663) (lf 1302663)) (node (lf 12953460897) (lf 9150593979034708475980) (lf 12953460897) (lf 12953460897)) (node (lf 123710025179297) (lf 7674593220167616217120) (lf 123710025179297) (lf 123710025179297)) (lf 3318163)) (node (node (lf 10478020867438799962124) (lf 8412724189696705167388) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 99740291179273090748661770) (lf 1071941381562155034) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164705535475786) (lf 1044953871946547238) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 85763786211339)) (node (node (lf 10773348923200854310916) (lf 864791188845625398) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 62128917192777) (lf 8781397851398063046664) (lf 62128917192777) (lf 62128917192777)) (lf 16712130791) (lf 105560230330379))) (node (node (node (lf 73735) (lf 85769020735512) (lf 73735) (lf 73735)) (node (lf 65424633159703) (lf 1026932871938015304) (lf 65424633159703) (lf 65424633159703)) (node (lf 999920078253867162) (lf 7453340366678639755276) (lf 999920078253867162) (lf 999920078253867162)) (lf 3359031)) (node (node (lf 5436088337) (lf 7517061144) (lf 5436088337) (lf 5436088337)) (node (lf 15235375299) (lf 8412724220483030745172) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 1044949473497317408) (lf 1859683) (lf 1859683)) (lf 3457383)) (node (node (lf 6375612447) (lf 7527136367765052981292) (lf 6375612447) (lf 6375612447)) (node (lf 44535388872717) (lf 7453115184498247565320) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 8781587024572645507120) (lf 15906676941) (lf 15906676941)) (lf 7516389387)) (node (node (lf 162730942447624) (lf 918834387058524214) (lf 162730942447624) (lf 162730942447624)) (node (lf 1745107) (lf 7969849198544423469064) (lf 1745107) (lf 1745107)) (lf 17249018073) (lf 9060565064))) (node (node (node (lf 221195) (lf 100063074762776) (lf 221195) (lf 221195)) (node (lf 12819194011) (lf 119854284357704) (lf 12819194011) (lf 12819194011)) (node (lf 14832853197) (lf 765694402843934742) (lf 14832853197) (lf 14832853197)) (lf 3260741)) (node (node (lf 14161240211) (lf 8265006121918684200988) (lf 14161240211) (lf 14161240211)) (node (lf 125908377182341) (lf 1008926170412744794) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307766132963) (lf 127556502716452) (lf 130307766132963) (lf 130307766132963)) (lf 3359091)) (node (node (lf 8191210140627843104918) (lf 7822338316140471222316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 121509793800333) (lf 1044917586049024008) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040706222) (lf 8191327254005001420868) (lf 16040706222) (lf 16040706222)) (lf 94567060275244)) (node (node (lf 90673421238059478307651620) (lf 9150611981338590085174) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14295916741) (lf 7674755336560062316552) (lf 14295916741) (lf 14295916741)) (lf 210014103650366) (lf 981901276059746388)))) (node (node (node (node (lf 548883) (lf 119855828041818) (lf 548883) (lf 548883)) (node (lf 7449600047) (lf 8043735284817523802176) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568620961942) (lf 7010456379322219577356) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3293455)) (node (node (lf 7527046286980976582794) (lf 1008918473160097816) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1581121) (lf 954875278302806092) (lf 1581121) (lf 1581121)) (node (lf 53332690051105) (lf 1044943975268007958) (lf 53332690051105) (lf 53332690051105)) (lf 3424597)) (node (node (lf 1261056275853262856) (lf 8043735265026314502172) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 48933166964745) (lf 1117015860944175200) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266394310) (lf 7674728331454972461094) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408255)) (node (node (lf 1008911880453079196) (lf 9150566939844758159404) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 16040730831) (lf 972852292208590856) (lf 16040730831) (lf 16040730831)) (lf 1859795) (lf 105562176553024))) (node (node (node (lf 1089541) (lf 126451354222603) (lf 1089541) (lf 1089541)) (node (lf 62126769446929) (lf 1008911877164236864) (lf 62126769446929) (lf 62126769446929)) (node (lf 136904298930389) (lf 1044926382410612748) (lf 136904298930389) (lf 136904298930389)) (lf 3244321)) (node (node (lf 1695903) (lf 1117012562409111576) (lf 1695903) (lf 1695903)) (node (lf 4765294659) (lf 1035940071595622476) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961617) (lf 7969786161343779700768) (lf 123709890961617) (lf 123709890961617)) (lf 3440993)) (node (node (lf 10478164998020239958028) (lf 9150593952646429409308) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 120410282221763) (lf 855780694075883568) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355938164155175485482) (lf 8781559999676346351658) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 105562176487448)) (node (node (lf 127005338427555) (lf 9150449851752004452406) (lf 127005338427555) (lf 127005338427555)) (node (lf 101553901350691461298487312) (lf 7969759126551875895304) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16577781943) (lf 112159246352456))) (node (node (node (lf 1122439) (lf 954857684640038936) (lf 1122439) (lf 1122439)) (node (lf 11437512780695877238806) (lf 1117004865827602504) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321755) (lf 7453376395475658784780) (lf 6510321755) (lf 6510321755)) (lf 3277119)) (node (node (lf 11879456909) (lf 7527046286976412385308) (lf 11879456909) (lf 11879456909)) (node (lf 46734412161093) (lf 9150593983432754987092) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181492323) (lf 855775192826560548) (lf 7181492323) (lf 7181492323)) (lf 3457387)) (node (node (lf 6375596055) (lf 864785693569187884) (lf 6375596055) (lf 6375596055)) (node (lf 100344827939109294114947084) (lf 1044912088490803208) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 7305793463174249873470) (lf 1957999) (lf 1957999)) (lf 864776894657298443)) (node (node (lf 11745468587) (lf 954863183674900534) (lf 11745468587) (lf 11745468587)) (node (lf 1794259) (lf 7453367386077380771848) (lf 1794259) (lf 1794259)) (lf 892989) (lf 9329049672))) (node (node (node (lf 1269899) (lf 954868679756480536) (lf 1269899) (lf 1269899)) (node (lf 1392794) (lf 123152416637000) (lf 1392794) (lf 1392794)) (node (lf 15101304989) (lf 999881586956861462) (lf 15101304989) (lf 15101304989)) (lf 3342663)) (node (node (lf 1286277) (lf 864776897878818844) (lf 1286277) (lf 1286277)) (node (lf 1026937276495052932) (lf 1026940568922259546) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1062977070778040516) (lf 127556636950564) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3424633)) (node (node (lf 35736342732825) (lf 8486421102795223040044) (lf 35736342732825) (lf 35736342732825)) (node (lf 8707800064226900869260) (lf 720650709586149384) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792662171696) (lf 7969930297422576746566) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 981879282806915079)) (node (node (lf 97318390292621) (lf 918839882200711232) (lf 97318390292621) (lf 97318390292621)) (node (lf 990910679573217476) (lf 7969930263337716285448) (lf 990910679573217476) (lf 990910679573217476)) (lf 141303889002688) (lf 1008922874092453972)))) (node (node (node (node (lf 1204357) (lf 1026943869403299936) (lf 1204357) (lf 1204357)) (node (lf 16040468655) (lf 954868681233039424) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769429) (lf 8191048000041778364428) (lf 66526963769429) (lf 66526963769429)) (lf 3326231)) (node (node (lf 81605370723245044590002182) (lf 1117004865827602456) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1441187619047702576) (lf 8412697194487219961932) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12986944728738600517712) (lf 7305793443383040573466) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359067)) (node (node (lf 10671595675) (lf 954848890426392604) (lf 10671595675) (lf 10671595675)) (node (lf 48933703852041) (lf 1117018059967430756) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835916005) (lf 7969885243834116915238) (lf 136904835916005) (lf 136904835916005)) (lf 3539327)) (node (node (lf 1335331) (lf 9150593961442522431532) (lf 1335331) (lf 1335331)) (node (lf 14966972615) (lf 6494001586253917896712) (lf 14966972615) (lf 14966972615)) (lf 958549) (lf 954868679756480519))) (node (node (node (lf 4630618117) (lf 9060614250) (lf 4630618117) (lf 4630618117)) (node (lf 105564995961004) (lf 1026926275673751616) (lf 105564995961004) (lf 105564995961004)) (node (lf 12765570287955625001034) (lf 7674611223571009454092) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3424553)) (node (node (lf 1140957193) (lf 123152819290136) (lf 1140957193) (lf 1140957193)) (node (lf 13356277955) (lf 1117004865827848268) (lf 13356277955) (lf 13356277955)) (node (lf 141302345441441) (lf 7305793446681575456800) (lf 141302345441441) (lf 141302345441441)) (lf 3375461)) (node (node (lf 14832345243) (lf 819749695013699628) (lf 14832345243) (lf 14832345243)) (node (lf 981896882577490058) (lf 1071971068376105040) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315742797) (lf 7969876242132420296752) (lf 7315742797) (lf 7315742797)) (lf 119855827861528)) (node (node (lf 1035927981061849222) (lf 1008906378532159542) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912791199888) (lf 7231916385199915925512) (lf 114912791199888) (lf 114912791199888)) (lf 206716307161204) (lf 119855827861576))) (node (node (node (lf 4899086345) (lf 94565113888792) (lf 4899086345) (lf 4899086345)) (node (lf 16577454263) (lf 1035944469373550664) (lf 16577454263) (lf 16577454263)) (node (lf 6510321749) (lf 8781559983183671934988) (lf 6510321749) (lf 6510321749)) (lf 3408193)) (node (node (lf 11879587985) (lf 819740898920677404) (lf 11879587985) (lf 11879587985)) (node (lf 55531042021381) (lf 1035944469642133588) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007363) (lf 972870983906312228) (lf 15504007363) (lf 15504007363)) (lf 3342703)) (node (node (lf 12819112095) (lf 954857684640268332) (lf 12819112095) (lf 12819112095)) (node (lf 130306155323595) (lf 6124994647185017716744) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584211023) (lf 7969885260326791331908) (lf 7584211023) (lf 7584211023)) (lf 981870486713761803)) (node (node (lf 1417261) (lf 8412697182392592056374) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 1044942874816839688) (lf 14698569875) (lf 14698569875)) (lf 2105565) (lf 981896878281670732))) (node (node (node (lf 42334217805837) (lf 105560230330392) (lf 42334217805837) (lf 42334217805837)) (node (lf 1423172670715166748) (lf 125351439925320) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1826911) (lf 7969741119849947774998) (lf 1826911) (lf 1826911)) (lf 3244363)) (node (node (lf 116558702723204) (lf 1026906483658915868) (lf 116558702723204) (lf 116558702723204)) (node (lf 12027628456416746422278) (lf 1035947768579670106) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 129757943210180) (lf 999913472794427428) (lf 129757943210180) (lf 129757943210180)) (lf 3539321)) (node (node (lf 53328528744465) (lf 8043735273822407524396) (lf 53328528744465) (lf 53328528744465)) (node (lf 5436465227) (lf 7231844327605877866504) (lf 5436465227) (lf 5436465227)) (node (lf 974965) (lf 1044953874094030918) (lf 974965) (lf 974965)) (lf 94565113888779)) (node (node (lf 96768634470540) (lf 1026926274868215872) (lf 96768634470540) (lf 96768634470540)) (node (lf 14967054535) (lf 8191327221019652587528) (lf 14967054535) (lf 14967054535)) (lf 3350935) (lf 116555346771975)))) (node (node (node (node (lf 1335431) (lf 123154362925152) (lf 1335431) (lf 1335431)) (node (lf 12819226791) (lf 8412697187890150195264) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865689) (lf 7453205258689818394636) (lf 66526426865689) (lf 66526426865689)) (lf 3244315)) (node (node (lf 1433745) (lf 116555346771992) (lf 1433745) (lf 1433745)) (node (lf 12953575601) (lf 9150566957436944203852) (lf 12953575601) (lf 12953575601)) (node (lf 123710025212121) (lf 972865486348124192) (lf 123710025212121) (lf 123710025212121)) (lf 3490139)) (node (node (lf 14698111123) (lf 8486484144393913319452) (lf 14698111123) (lf 14698111123)) (node (lf 12101460473106039078920) (lf 792708309060026376) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 136355080093924) (lf 7969930279830390702118) (lf 136355080093924) (lf 136355080093924)) (lf 126452897726475)) (node (node (lf 15235113123) (lf 9150620983040286703660) (lf 15235113123) (lf 15235113123)) (node (lf 53331750412361) (lf 7674593206973476683784) (lf 53331750412361) (lf 53331750412361)) (lf 8121147447) (lf 1008911876090232843))) (node (node (node (lf 1155205) (lf 954848888546885656) (lf 1155205) (lf 1155205)) (node (lf 105564995944592) (lf 1116998268758081600) (lf 105564995944592) (lf 105564995944592)) (node (lf 122610379350171) (lf 7305703363693911605260) (lf 122610379350171) (lf 122610379350171)) (lf 3391789)) (node (node (lf 2214731785) (lf 1117018059967332376) (lf 2214731785) (lf 2214731785)) (node (lf 13624729795) (lf 8486484175180238897236) (lf 13624729795) (lf 13624729795)) (node (lf 9445746397716005191840) (lf 7969885240535582031904) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3506533)) (node (node (lf 1302559) (lf 8264961094718503436332) (lf 1302559) (lf 1302559)) (node (lf 44535388921869) (lf 6272523563778688778248) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194605) (lf 8191246178216592326704) (lf 7584194605) (lf 7584194605)) (lf 126452897726488)) (node (node (lf 3288653833) (lf 100063074910262) (lf 3288653833) (lf 3288653833)) (node (lf 6107603027) (lf 8191147077034557440008) (lf 6107603027) (lf 6107603027)) (lf 16712130793) (lf 125351037042699))) (node (node (node (lf 9195012228) (lf 918834384642424856) (lf 9195012228) (lf 9195012228)) (node (lf 1581239) (lf 1008926169741606984) (lf 1581239) (lf 1581239)) (node (lf 6241820701) (lf 6125039690877872898070) (lf 6241820701) (lf 6241820701)) (lf 3522881)) (node (node (lf 1237139) (lf 864776895194464284) (lf 1237139) (lf 1237139)) (node (lf 125908377182403) (lf 1117009263874359380) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134604257418382426180) (lf 127555160375332) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3457393)) (node (node (lf 14966579355) (lf 1035922479140896812) (lf 14966579355) (lf 14966579355)) (node (lf 130305886871693) (lf 7305586267904576503816) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960495) (lf 1044946177378304068) (lf 7449960495) (lf 7449960495)) (lf 85770967580700)) (node (node (lf 24741897609229) (lf 9150566945342316298294) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308436063486623812) (lf 7969885227341442498568) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 7449862207) (lf 1035940071326973963))) (node (node (node (lf 112711552868493) (lf 116553870278680) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228309023) (lf 126451354222664) (lf 4228309023) (lf 4228309023)) (node (lf 15101321435) (lf 7969786155846221561878) (lf 15101321435) (lf 15101321435)) (lf 3440973)) (node (node (lf 10256632915856606773254) (lf 1116978477548503068) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15503777987) (lf 1117012562409291866) (lf 15503777987) (lf 15503777987)) (node (lf 13208400242012121219142) (lf 130857453862948) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391869)) (node (node (lf 123705863954589) (lf 954857686116761644) (lf 123705863954589) (lf 123705863954589)) (node (lf 5302214727) (lf 8191075019440519381000) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 8191327260602071187536) (lf 974931) (lf 974931)) (lf 100060390408203)) (node (node (lf 129754184654988) (lf 1116998268757803072) (lf 129754184654988) (lf 129754184654988)) (node (lf 16577667223) (lf 1071984263790706696) (lf 16577667223) (lf 16577667223)) (lf 3383707) (lf 1117009264881107028))))) (node (node (node (node (node (lf 155659) (lf 1035947770123173978) (lf 155659) (lf 155659)) (node (lf 3154468903) (lf 918839884214009920) (lf 3154468903) (lf 3154468903)) (node (lf 999917878626533526) (lf 6125012663782550487052) (lf 999917878626533526) (lf 999917878626533526)) (lf 3211535)) (node (node (lf 6346382602072256233604) (lf 136347495497752) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819292335) (lf 8043735291414593568844) (lf 12819292335) (lf 12819292335)) (node (lf 14967070927) (lf 1044942875756363798) (lf 14967070927) (lf 14967070927)) (lf 3342673)) (node (node (lf 48930482233367) (lf 918820093004709916) (lf 48930482233367) (lf 48930482233367)) (node (lf 40136939708425) (lf 9150621011627589025888) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608413863) (lf 7969849215037097885734) (lf 128108608413863) (lf 128108608413863)) (lf 3539325)) (node (node (lf 123708011454609) (lf 8486484153190006341676) (lf 123708011454609) (lf 123708011454609)) (node (lf 14027448523) (lf 882780298319003656) (lf 14027448523) (lf 14027448523)) (lf 13651122103079349665842) (lf 1008906378532012043))) (node (node (node (lf 1597587) (lf 125353386180708) (lf 1597587) (lf 1597587)) (node (lf 7583703085) (lf 8412724209487914467392) (lf 7583703085) (lf 7583703085)) (node (lf 15101272277) (lf 972854491231846412) (lf 15101272277) (lf 15101272277)) (lf 3490077)) (node (node (lf 1433735) (lf 1035947767908483096) (lf 1433735) (lf 1433735)) (node (lf 17248559281) (lf 1026932872340865100) (lf 17248559281) (lf 17248559281)) (node (lf 141302345490641) (lf 7969741125347505913888) (lf 141302345490641) (lf 141302345490641)) (lf 3342687)) (node (node (lf 10478164982626875817996) (lf 8486511165991677591580) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 99740291233317385788735498) (lf 792721503199559712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355938164705535475754) (lf 1071984265803972646) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 94560952975371)) (node (node (lf 1368103) (lf 7822284278442500816950) (lf 1368103) (lf 1368103)) (node (lf 53331750363153) (lf 6494019600652427411464) (lf 53331750363153) (lf 53331750363153)) (lf 2040055) (lf 105560632983563))) (node (node (node (lf 188423) (lf 85769423388696) (lf 188423) (lf 188423)) (node (lf 11437260579116744491030) (lf 1035940071326974024) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 999920078253801626) (lf 7453367388276404027404) (lf 999920078253801626) (lf 999920078253801626)) (lf 3424567)) (node (node (lf 5436219409) (lf 136347495776280) (lf 5436219409) (lf 5436219409)) (node (lf 8338874188302428700867) (lf 8486511196778003169364) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 8191327234213792120864) (lf 6913040483) (lf 6913040483)) (lf 3359083)) (node (node (lf 2080595991) (lf 7822284272944942678060) (lf 2080595991) (lf 2080595991)) (node (lf 100344827939109294114947140) (lf 7674476113383164837896) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676909) (lf 8191327243009885143088) (lf 15906676909) (lf 15906676909)) (lf 136348502523928)) (node (node (lf 162730942431240) (lf 8043735279319965663286) (lf 162730942431240) (lf 162730942431240)) (node (lf 14698586323) (lf 1044939576281907208) (lf 14698586323) (lf 14698586323)) (lf 16712016089) (lf 7114129419))) (node (node (node (lf 352267) (lf 1116992771199516696) (lf 352267) (lf 352267)) (node (lf 1556650) (lf 1117012562409111624) (lf 1556650) (lf 1556650)) (node (lf 14832853149) (lf 792716001010810902) (lf 14832853149) (lf 14832853149)) (lf 3211591)) (node (node (lf 1286291) (lf 8412580074508629049372) (lf 1286291) (lf 1286291)) (node (lf 1026937276964839618) (lf 1008926170815397978) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108474425541) (lf 936857579513495588) (lf 128108474425541) (lf 128108474425541)) (lf 3252619)) (node (node (lf 1318945) (lf 8043699245025388494892) (lf 1318945) (lf 1318945)) (node (lf 130305886822541) (lf 5903651732698609958920) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407076245678) (lf 1044953873959813188) (lf 131407076245678) (lf 131407076245678)) (lf 94562832187403)) (node (node (lf 90673421238059478307651596) (lf 9150620988537844842550) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14832836821) (lf 7969903241739952013320) (lf 14832836821) (lf 14832836821)) (lf 17249018081) (lf 1008922871206674439)))) (node (node (node (node (lf 548899) (lf 119854284357643) (lf 548899) (lf 548899)) (node (lf 11879702699) (lf 8265096213702441074752) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568218308758) (lf 7231817308207136849932) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3326223)) (node (node (lf 7527046286980775231620) (lf 1026932871938015256) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35738356260913) (lf 954875278705459276) (lf 35738356260913) (lf 35738356260913)) (node (lf 53332690018337) (lf 1044949472826228758) (lf 53332690018337) (lf 53332690018337)) (lf 3473749)) (node (node (lf 1261056276323049480) (lf 8265096193911231774748) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 48933703852101) (lf 9150621013826612281444) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266394278) (lf 7969876236634862157862) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3441023)) (node (node (lf 8265006124671624773776) (lf 8412724198492798189612) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13893198023) (lf 999873890375467016) (lf 13893198023) (lf 13893198023)) (lf 16510632146) (lf 105557948629003))) (node (node (node (lf 872488965) (lf 1117019160485757030) (lf 872488965) (lf 872488965)) (node (lf 106114751783085) (lf 9150593972437638709312) (lf 106114751783085) (lf 106114751783085)) (node (lf 136354476007636) (lf 7231889365801174908940) (lf 136354476007636) (lf 136354476007636)) (lf 3309861)) (node (node (lf 1695919) (lf 1026943867054456856) (lf 1695919) (lf 1695919)) (node (lf 5033730115) (lf 1035940071998275660) (lf 5033730115) (lf 5033730115)) (node (lf 123709890961569) (lf 1044931881311010848) (lf 123709890961569) (lf 123709890961569)) (lf 3490145)) (node (node (lf 10805813403) (lf 8486529180390187106332) (lf 10805813403) (lf 10805813403)) (node (lf 8043708269824413548682) (lf 936845487368699952) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 7305793455477668479024) (lf 1941613) (lf 1941613)) (lf 105557411430411)) (node (node (lf 127005875298467) (lf 918834384642572342) (lf 127005875298467) (lf 127005875298467)) (node (lf 123709085573325) (lf 8191120055436793167880) (lf 123709085573325) (lf 123709085573325)) (lf 2023607) (lf 112155286896651))) (node (node (node (lf 1237127) (lf 981879282806915096) (lf 1237127) (lf 1237127)) (node (lf 11437512784544503480342) (lf 981901273039798344) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241869909) (lf 7969903243938975268876) (lf 6241869909) (lf 6241869909)) (lf 3309887)) (node (node (lf 14026940557) (lf 7822194192156302082076) (lf 14026940557) (lf 14026940557)) (node (lf 55530505183301) (lf 1026937270387376212) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023779) (lf 891803990382395428) (lf 15504023779) (lf 15504023779)) (lf 3506539)) (node (node (lf 6375858207) (lf 864785693971841068) (lf 6375858207) (lf 6375858207)) (node (lf 100344827939107644646129676) (lf 5682272789415183171592) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856929895) (lf 1044942878440718398) (lf 62129856929895) (lf 62129856929895)) (lf 85770967253020)) (node (node (lf 11611234467) (lf 954863184077553718) (lf 11611234467) (lf 11611234467)) (node (lf 1728707) (lf 7674728314962298044424) (lf 1728707) (lf 1728707)) (lf 761917) (lf 136348502523976))) (node (node (node (lf 1400971) (lf 981890277923356696) (lf 1400971) (lf 1400971)) (node (lf 4362575917) (lf 123152819290184) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 6494001593950499291158) (lf 14832804045) (lf 14832804045)) (lf 3457353)) (node (node (lf 14295474309) (lf 918820090991411228) (lf 14295474309) (lf 14295474309)) (node (lf 8412670172895966150788) (lf 1026940569324912730) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 129757943210210) (lf 936859778536783908) (lf 129757943210210) (lf 129757943210210)) (lf 3449251)) (node (node (lf 53328528777241) (lf 918828889097732140) (lf 53328528777241) (lf 53328528777241)) (node (lf 8707854109071898132620) (lf 6125039683181291503624) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510795824) (lf 8191291226307494019142) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 981879285827190828)) (node (node (lf 130304007577771) (lf 954868679756546112) (lf 130304007577771) (lf 130304007577771)) (node (lf 14967054547) (lf 8191291192222633558024) (lf 14967054547) (lf 14967054547)) (lf 3227907) (lf 1026937272333533268)))) (node (node (node (node (lf 1335429) (lf 1035951068658057312) (lf 1335429) (lf 1335429)) (node (lf 11745452199) (lf 954868681635692608) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332377) (lf 1044919785340747788) (lf 53332287332377) (lf 53332287332377)) (lf 3424537)) (node (node (lf 1187979) (lf 981901273039798296) (lf 1187979) (lf 1187979)) (node (lf 1441187619047702560) (lf 8486484170782192386124) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 12986944728738600517664) (lf 8781559990880253329434) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3391835)) (node (node (lf 10537361555) (lf 9150539909450900865052) (lf 10537361555) (lf 10537361555)) (node (lf 12101460473106039095364) (lf 1117019159479009382) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 136355080093924) (lf 8191246172719034187814) (lf 136355080093924) (lf 136355080093924)) (lf 9060286475)) (node (node (lf 2885984291) (lf 1026915280154820652) (lf 2885984291) (lf 2885984291)) (node (lf 16040714439) (lf 7010510420318724866056) (lf 16040714439) (lf 16040714439)) (lf 2023543) (lf 954868679756480523))) (node (node (node (lf 4630814725) (lf 7517061131) (lf 4630814725) (lf 4630814725)) (node (lf 97318457409680) (lf 9150611986836148224064) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765570287955625000986) (lf 7969759128750899150860) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3457321)) (node (node (lf 2214731789) (lf 1117015860944044056) (lf 2214731789) (lf 2214731789)) (node (lf 13624713411) (lf 1117004865827897420) (lf 13624713411) (lf 13624713411)) (node (lf 141302345375905) (lf 7674728328156437577760) (lf 141302345375905) (lf 141302345375905)) (lf 3391845)) (node (node (lf 10805813389) (lf 7527091331768779194412) (lf 10805813389) (lf 10805813389)) (node (lf 981897982089117834) (lf 5682227753418909384712) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742765) (lf 1044942877501194288) (lf 7315742765) (lf 7315742765)) (lf 123154362794008)) (node (node (lf 1035927981531652230) (lf 1026920777310076982) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 123159329751184) (lf 7305703361494888349704) (lf 123159329751184) (lf 123159329751184)) (lf 1693419988264583256) (lf 123154362794056))) (node (node (node (lf 4899151881) (lf 94565516541976) (lf 4899151881) (lf 4899151881)) (node (lf 12282290327) (lf 116555346772040) (lf 12282290327) (lf 12282290327)) (node (lf 6510321741) (lf 7969930265536739541004) (lf 6510321741) (lf 6510321741)) (lf 3440961)) (node (node (lf 14027071633) (lf 7822239228152575868956) (lf 14027071633) (lf 14027071633)) (node (lf 97926090784102505085681668) (lf 1035944470044786772) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 855780690384781348) (lf 15504007331) (lf 15504007331)) (lf 3375473)) (node (node (lf 14966595743) (lf 981879282807144492) (lf 14966595743) (lf 14966595743)) (node (lf 114912724082829) (lf 6493929528659879837704) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210991) (lf 8191246189211708604484) (lf 7584210991) (lf 7584210991)) (lf 1008892084880637963)) (node (node (lf 26941055131685) (lf 8486484158687564480566) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 8781532959386884407304) (lf 1744981) (lf 1744981)) (lf 1941725) (lf 1008918475777507404))) (node (node (node (lf 80999653353768227677749252) (lf 105560632983576) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1564735) (lf 125351842578504) (lf 1564735) (lf 1564735)) (node (lf 6510338139) (lf 8191102048734865047574) (lf 6510338139) (lf 6510338139)) (lf 3260747)) (node (node (lf 1237015) (lf 1035913683047874588) (lf 1237015) (lf 1237015)) (node (lf 98531217785703672605851654) (lf 9150621008329054142554) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 127557308121124) (lf 1892455) (lf 1892455)) (lf 3187075)) (node (node (lf 53330676293657) (lf 8265096202707324796972) (lf 53330676293657) (lf 53330676293657)) (node (lf 5436465223) (lf 7305631303900850290696) (lf 5436465223) (lf 5436465223)) (node (lf 958563) (lf 1071984267951456326) (lf 958563) (lf 958563)) (lf 864791193073483830)) (node (node (lf 129754184655018) (lf 1035933474257174592) (lf 129754184655018) (lf 129754184655018)) (node (lf 16577716441) (lf 1044953869933281288) (lf 16577716441) (lf 16577716441)) (lf 3449251) (lf 116555346771979)))) (node (node (node (node (lf 1597575) (lf 123152819290123) (lf 1597575) (lf 1597575)) (node (lf 16040583343) (lf 8486484164185122619456) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769417) (lf 7969714092754625363980) (lf 66526963769417) (lf 66526963769417)) (lf 3375389)) (node (node (lf 1695889) (lf 116555749425176) (lf 1695889) (lf 1695889)) (node (lf 12953575585) (lf 8412724216084984234060) (lf 12953575585) (lf 12953575585)) (node (lf 123710025212113) (lf 127554086535200) (lf 123710025212113) (lf 123710025212113)) (lf 3539291)) (node (node (lf 8043492070650799079562) (lf 981870487788011548) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1663051) (lf 936823497136144392) (lf 1663051) (lf 1663051)) (node (lf 16644907238) (lf 8191291208715307974694) (lf 16644907238) (lf 16644907238)) (lf 9060565003)) (node (node (lf 124256223805603) (lf 94565517049900) (lf 124256223805603) (lf 124256223805603)) (node (lf 53331750395977) (lf 7969741112153366380552) (lf 53331750395977) (lf 53331750395977)) (lf 974951) (lf 1026926274868150283))) (node (node (node (lf 13221601413) (lf 981870486713761816) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 1116998268758130752) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 7453277316283856453644) (lf 122610245001371) (lf 122610245001371)) (lf 3440941)) (node (node (lf 3288473609) (lf 126450951569432) (lf 3288473609) (lf 3288473609)) (node (lf 14161600707) (lf 981901274113589332) (lf 14161600707) (lf 14161600707)) (node (lf 9445746397716005126304) (lf 8191246169420499304480) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3359079)) (node (node (lf 2214846491) (lf 819749697698054188) (lf 2214846491) (lf 2214846491)) (node (lf 51132458688581) (lf 6493884492663606050824) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315693645) (lf 7674755358550294872112) (lf 7315693645) (lf 7315693645)) (lf 126450682494987)) (node (node (lf 3288637449) (lf 1116992771199664182) (lf 3288637449) (lf 3288637449)) (node (lf 5704933443) (lf 1044931879700398088) (lf 5704933443) (lf 5704933443)) (lf 16712130777) (lf 125353654517832))) (node (node (node (lf 9664798854) (lf 954863182198259736) (lf 9664798854) (lf 9664798854)) (node (lf 2039991) (lf 1026940568519524424) (lf 2039991) (lf 2039991)) (node (lf 6241755165) (lf 6493974572352735019030) (lf 6241755165) (lf 6241755165)) (lf 3547567)) (node (node (lf 1269907) (lf 7527136358968959959068) (lf 1269907) (lf 1269907)) (node (lf 125908377247941) (lf 1117009263874408532) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604257418382426148) (lf 127556100014116) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3482023)) (node (node (lf 12819095703) (lf 94565114118188) (lf 12819095703) (lf 12819095703)) (node (lf 121510062301381) (lf 7674521149379438624776) (lf 121510062301381) (lf 121510062301381)) (node (lf 110620845065368920025317422) (lf 8781560013969997512772) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 85769423388683)) (node (node (lf 33538124898317) (lf 8412724203990356328502) (lf 33538124898317) (lf 33538124898317)) (node (lf 12544308438262509879364) (lf 8191246156226359771144) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 210014640652382) (lf 112157300195339))) (node (node (node (lf 95118293049477) (lf 123151745351704) (lf 95118293049477) (lf 95118293049477)) (node (lf 11732417495893667069982) (lf 1117019159478976584) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025195727) (lf 7969849206241004863510) (lf 123710025195727) (lf 123710025195727)) (lf 3457357)) (node (node (lf 12282159251) (lf 7822338307344378200092) (lf 12282159251) (lf 12282159251)) (node (lf 15503843527) (lf 1026943867457142880) (lf 15503843527) (lf 15503843527)) (node (lf 13208400242012121219110) (lf 7010555472807673069606) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3416479)) (node (node (lf 123708011454623) (lf 954857686519414828) (lf 123708011454623) (lf 123708011454623)) (node (lf 6375989323) (lf 1044923083607244808) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 1044953874765119568) (lf 974899) (lf 974899)) (lf 100064886849590)) (node (node (lf 3288719403) (lf 7822338327135587500096) (lf 3288719403) (lf 3288719403)) (node (lf 14967005383) (lf 675616912335618060) (lf 14967005383) (lf 14967005383)) (lf 3227913) (lf 1008926169741606923))))) (node (node (node (node (node (lf 286731) (lf 1035947767908483083) (lf 286731) (lf 286731)) (node (lf 4228243495) (lf 918839884616663104) (lf 4228243495) (lf 4228243495)) (node (lf 1108007568621060246) (lf 6272586616372495335436) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3244303)) (node (node (lf 7526974222789667537028) (lf 954875276826345496) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819292319) (lf 8265096220299510841420) (lf 12819292319) (lf 12819292319)) (node (lf 1008928926708908190) (lf 7969885235038023893014) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375445)) (node (node (lf 48929945346057) (lf 918820093407363100) (lf 48929945346057) (lf 48929945346057)) (node (lf 48933703852103) (lf 123152819372128) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143526599) (lf 1044939578295173158) (lf 131407143526599) (lf 131407143526599)) (lf 3359103)) (node (node (lf 864779649745649808) (lf 981879283881033772) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14027448519) (lf 891787497707962376) (lf 14027448519) (lf 14027448519)) (lf 2023651) (lf 100062672109579))) (node (node (node (lf 1597603) (lf 125351842578443) (lf 1597603) (lf 1597603)) (node (lf 62126769446957) (lf 8486511185782886891584) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711885013) (lf 127552744357900) (lf 16711885013) (lf 16711885013)) (lf 3522845)) (node (node (lf 1695879) (lf 119853881704472) (lf 1695879) (lf 1695879)) (node (lf 17248559265) (lf 1026932872743518284) (lf 17248559265) (lf 17248559265)) (node (lf 123710025113761) (lf 1044926383752790048) (lf 123710025113761) (lf 123710025113761)) (lf 3375457)) (node (node (lf 85837127663781805736280076) (lf 1008892085552283676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 113813212455107) (lf 130849736343588) (lf 113813212455107) (lf 113813212455107)) (node (lf 13355938164705535279146) (lf 7969786166841337839658) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 100064618266648)) (node (node (lf 6912663591) (lf 8043645207327418089526) (lf 6912663591) (lf 6912663591)) (node (lf 62127843385361) (lf 7231889363602151653384) (lf 62127843385361) (lf 62127843385361)) (lf 16712130743) (lf 1116998269764829248))) (node (node (node (lf 319495) (lf 864785690750451736) (lf 319495) (lf 319495)) (node (lf 11437512784544503578662) (lf 112157300195400) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 990912328639266970) (lf 7969876222341210996748) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244349)) (node (node (lf 9731940489) (lf 136347495825432) (lf 9731940489) (lf 9731940489)) (node (lf 1613893) (lf 1008922871877861460) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 1044953871543894048) (lf 7181475939) (lf 7181475939)) (lf 3391851)) (node (node (lf 4228112411) (lf 8043645201829859950636) (lf 4228112411) (lf 4228112411)) (node (lf 100344237589254090412032012) (lf 7969624018563054534664) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906480301) (lf 1044953872617635888) (lf 15906480301) (lf 15906480301)) (lf 774704900767711243)) (node (node (lf 1400875) (lf 8265096208204882935862) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 8781505937789120135176) (lf 14295916739) (lf 14295916739)) (lf 1153058410315186392) (lf 9329000520))) (node (node (node (lf 614411) (lf 105557948629016) (lf 614411) (lf 614411)) (node (lf 1556634) (lf 1026943867054456904) (lf 1556634) (lf 1556634)) (node (lf 15101305045) (lf 882787994900398102) (lf 15101305045) (lf 15101305045)) (lf 3227975)) (node (node (lf 14295474323) (lf 8486367050803601473564) (lf 14295474323) (lf 14295474323)) (node (lf 954875284410613892) (lf 9150593986731289870426) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 130307497681093) (lf 972886377069330468) (lf 130307497681093) (lf 130307497681093)) (lf 3375481)) (node (node (lf 35736342749209) (lf 8265060173910305767468) (lf 35736342749209) (lf 35736342749209)) (node (lf 8707854109071898132676) (lf 7305604282303086018568) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856716849) (lf 1044957172494745668) (lf 62129856716849) (lf 62129856716849)) (lf 94567328710700)) (node (node (lf 90673421238057828838834188) (lf 1116992771199942710) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564368581) (lf 8191264170624869285896) (lf 14564368581) (lf 14564368581)) (lf 17249018049) (lf 1008922873824018516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119856096477274) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879702695) (lf 8412670166292385923136) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 7453178237092054122508) (lf 1777753) (lf 1777753)) (lf 3227927)) (node (node (lf 139275) (lf 112157300195352) (lf 139275) (lf 139275)) (node (lf 35738356260897) (lf 9150539935839179931724) (lf 35738356260897) (lf 35738356260897)) (node (lf 53332689952801) (lf 1044953870872805398) (lf 53332689952801) (lf 53332689952801)) (lf 3490133)) (node (node (lf 1269787) (lf 8412670146501176623132) (lf 1269787) (lf 1269787)) (node (lf 44535120437257) (lf 125351842627684) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076843046387410583718) (lf 1044942876830105638) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473791)) (node (node (lf 1008911880453079184) (lf 1008900881645305900) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14966972619) (lf 127552475922440) (lf 14966972619) (lf 14966972619)) (lf 991349) (lf 918839886160166976))) (node (node (node (lf 4630585349) (lf 1117019159478976523) (lf 4630585349) (lf 4630585349)) (node (lf 106114751766673) (lf 8486529200181396406336) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 7305676342096147333132) (lf 1794139) (lf 1794139)) (lf 3227943)) (node (node (lf 7600842271574581133446) (lf 1035951066443415576) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 5570617411) (lf 9150621000632472748108) (lf 5570617411) (lf 5570617411)) (node (lf 141302345441489) (lf 7969849211738563002400) (lf 141302345441489) (lf 141302345441489)) (lf 3514795)) (node (node (lf 88521223397517) (lf 1026906484061798428) (lf 88521223397517) (lf 88521223397517)) (node (lf 927853687049044106) (lf 127555160940592) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584194667) (lf 7453367408067613327408) (lf 7584194667) (lf 7584194667)) (lf 9060286488)) (node (node (lf 819750800901554310) (lf 954863182198407222) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 123709085556881) (lf 1044928581165465608) (lf 123709085556881) (lf 123709085556881)) (lf 2039929) (lf 116557292929096))) (node (node (node (lf 1368199) (lf 1008900880973791256) (lf 1368199) (lf 1368199)) (node (lf 12819292327) (lf 1008922871206674504) (lf 12819292327) (lf 12819292327)) (node (lf 6241869901) (lf 8191264172823892541452) (lf 6241869901) (lf 6241869901)) (lf 3350935)) (node (node (lf 11879456905) (lf 8043555121041219354652) (lf 11879456905) (lf 11879456905)) (node (lf 55531042054213) (lf 1026937270790029396) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 972868784883023908) (lf 15369789635) (lf 15369789635)) (lf 3539307)) (node (node (lf 10805829787) (lf 9150449846254446313516) (lf 10805829787) (lf 10805829787)) (node (lf 100344827939109294114897932) (lf 5903633718300100444168) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584211051) (lf 1044953873557159998) (lf 7584211051) (lf 7584211051)) (lf 918820090991050763)) (node (node (lf 11745452195) (lf 9150539923744552026166) (lf 11745452195) (lf 11745452195)) (node (lf 1728659) (lf 7969876220142187741192) (lf 1728659) (lf 1728659)) (lf 1711431637323710524) (lf 954875280248963148))) (node (node (node (lf 1663115) (lf 1026926274868150296) (lf 1663115) (lf 1663115)) (node (lf 4362575901) (lf 1117015860944044104) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 7231871356900223533078) (lf 14832803997) (lf 14832803997)) (lf 3490121)) (node (node (lf 1745053) (lf 954848888547246108) (lf 1745053) (lf 1745053)) (node (lf 1026937276964839556) (lf 9150612001129799385178) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 127558718603460) (lf 972888576092618788) (lf 127558718603460) (lf 127558718603460)) (lf 3473785)) (node (node (lf 53330676293661) (lf 918828889500385324) (lf 53330676293661) (lf 53330676293661)) (node (lf 8707854107422429315212) (lf 6493974564656153624584) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792661942320) (lf 1044949476047454278) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1026915279751708683)) (node (node (lf 130303739125901) (lf 981890277923422272) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564352199) (lf 1044949471886704648) (lf 14564352199) (lf 14564352199)) (lf 3252619) (lf 1035944471588290644)))) (node (node (node (node (lf 1597573) (lf 1035951066443415563) (lf 1597573) (lf 1597573)) (node (lf 12819226795) (lf 9150539929242110165056) (lf 12819226795) (lf 12819226795)) (node (lf 66526426865737) (lf 8781343810401557757964) (lf 66526426865737) (lf 66526426865737)) (lf 3490073)) (node (node (lf 1187975) (lf 1008922871206674456) (lf 1187975) (lf 1187975)) (node (lf 1441187619047604256) (lf 981896876067078220) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12986944728738600452128) (lf 747685501624156192) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3440987)) (node (node (lf 120407060603027) (lf 8265123215508996046876) (lf 120407060603027) (lf 120407060603027)) (node (lf 12101460469257547055112) (lf 1117019159479058534) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136355080093924) (lf 1044943976341749798) (lf 136355080093924) (lf 136355080093924)) (lf 123154362793995)) (node (node (lf 11476983971) (lf 1026915280557473836) (lf 11476983971) (lf 11476983971)) (node (lf 16040845519) (lf 7231871349203642138632) (lf 16040845519) (lf 16040845519)) (lf 991351) (lf 981890280943468608))) (node (node (node (lf 9463472261) (lf 136348502524016) (lf 9463472261) (lf 9463472261)) (node (lf 864788446912544912) (lf 9150620994035402981440) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765570287955624935450) (lf 8191120057635816423436) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3309867)) (node (node (lf 3288473613) (lf 125351439925272) (lf 3288473613) (lf 3288473613)) (node (lf 14161584323) (lf 8265123246295321624660) (lf 14161584323) (lf 14161584323)) (node (lf 9445746397716005191888) (lf 7969876233336327274528) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3424613)) (node (node (lf 14832378013) (lf 7822239236948668891180) (lf 14832378013) (lf 14832378013)) (node (lf 1679437) (lf 5903588682303826657288) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 7674737344151785357360) (lf 7584194661) (lf 7584194661)) (lf 123151744958475)) (node (node (lf 3288653861) (lf 1035927976699035702) (lf 3288653861) (lf 3288653861)) (node (lf 123159329734800) (lf 7674638242969750470664) (lf 123159329734800) (lf 123159329734800)) (lf 206716307144792) (lf 125351037042695))) (node (node (node (lf 79791760533807327459983364) (lf 1116987273641295896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16577388711) (lf 116555749425224) (lf 16577388711) (lf 16577388711)) (node (lf 6510321693) (lf 1044949472155140108) (lf 6510321693) (lf 6510321693)) (lf 3473729)) (node (node (lf 14027202705) (lf 8043600157037493141532) (lf 14027202705) (lf 14027202705)) (node (lf 117111747289283) (lf 9150621005030519259220) (lf 117111747289283) (lf 117111747289283)) (node (lf 1035953273856082082) (lf 891809487940616228) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3408241)) (node (node (lf 10671579287) (lf 1008900880974020652) (lf 10671579287) (lf 10671579287)) (node (lf 121509793849541) (lf 7010438362724686807048) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449960551) (lf 1044943978355015748) (lf 7449960551) (lf 7449960551)) (lf 1035913683047514123)) (node (node (lf 33538393350187) (lf 981884781439172662) (lf 33538393350187) (lf 33538393350187)) (node (lf 102762974726248130400632900) (lf 7453376393276635529224) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17181802716) (lf 1008918476045942860))) (node (node (node (lf 81000834017446539126980612) (lf 1116998268757737496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362592311) (lf 1117018059967332424) (lf 4362592311) (lf 4362592311)) (node (lf 6376087631) (lf 1044926383081701398) (lf 6376087631) (lf 6376087631)) (lf 3375437)) (node (node (lf 30238247673875) (lf 85769021095964) (lf 30238247673875) (lf 30238247673875)) (node (lf 12027736546106405347334) (lf 119854284488794) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029808136231) (lf 127557845057572) (lf 61029808136231) (lf 61029808136231)) (lf 3219847)) (node (node (lf 87046200935750735069642768) (lf 8412670155297269645356) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6376005711) (lf 7674566185375712411656) (lf 6376005711) (lf 6376005711)) (node (lf 958547) (lf 8191291228506517274698) (lf 958547) (lf 958547)) (lf 100060390408199)) (node (node (lf 1062946280693907596) (lf 105560230395968) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16577667271) (lf 8781623031379431981064) (lf 16577667271) (lf 16577667271)) (lf 3482023) (lf 116557293158484)))) (node (node (node (node (lf 1335435) (lf 1117015861950873696) (lf 1335435) (lf 1335435)) (node (lf 1450033) (lf 981890278997311552) (lf 1450033) (lf 1450033)) (node (lf 53332287234073) (lf 1044923083875680268) (lf 53332287234073) (lf 53332287234073)) (lf 3391773)) (node (node (lf 1302667) (lf 1117009263874179096) (lf 1302667) (lf 1302667)) (node (lf 17248559295) (lf 1008918473831350348) (lf 17248559295) (lf 17248559295)) (node (lf 123710025179345) (lf 6494001599448057430048) (lf 123710025179345) (lf 123710025179345)) (lf 3162463)) (node (node (lf 1286173) (lf 981870488190664732) (lf 1286173) (lf 1286173)) (node (lf 58829979623499) (lf 1071931485957505032) (lf 58829979623499) (lf 58829979623499)) (node (lf 16644907236) (lf 1044949473899970598) (lf 16644907236) (lf 16644907236)) (lf 9060614155)) (node (node (lf 6778298403) (lf 1116987273641803820) (lf 6778298403) (lf 6778298403)) (node (lf 62127843418185) (lf 8191102041038283653128) (lf 62127843418185) (lf 62127843418185)) (lf 974903) (lf 1026926277485690944))) (node (node (node (lf 1613957) (lf 1026906483658555416) (lf 1613957) (lf 1613957)) (node (lf 30239992635415) (lf 954875276826345544) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 7969786150348663422988) (lf 120410684874907) (lf 120410684874907)) (lf 3457325)) (node (node (lf 5435957257) (lf 126451354222616) (lf 5435957257) (lf 5435957257)) (node (lf 15235342531) (lf 981901274516242516) (lf 15235342531) (lf 15235342531)) (node (lf 9445746397715736690848) (lf 1044943975939096608) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3408231)) (node (node (lf 2214846487) (lf 9150404810258172526636) (lf 2214846487) (lf 2214846487)) (node (lf 42336231399437) (lf 7231754255613330292744) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 7969930285327948841008) (lf 7315693613) (lf 7315693613)) (lf 7113736203)) (node (node (lf 162730942447652) (lf 8043699250522946633782) (lf 162730942447652) (lf 162730942447652)) (node (lf 5704933395) (lf 8781442887394336833544) (lf 5704933395) (lf 5704933395)) (lf 141303956185305) (lf 126450682888203))) (node (node (node (lf 1138699) (lf 981884780365135896) (lf 1138699) (lf 1138699)) (node (lf 2040001) (lf 1035947767908483144) (lf 2040001) (lf 2040001)) (node (lf 15101305051) (lf 7010483406417541988374) (lf 15101305051) (lf 15101305051)) (lf 3195205)) (node (node (lf 1728659) (lf 7822284264148849655836) (lf 1728659) (lf 1728659)) (node (lf 117111747289221) (lf 8412724223781565628506) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678076771388835266596) (lf 891820483057057828) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506545)) (node (node (lf 14966579351) (lf 94565516771372) (lf 14966579351) (lf 14966579351)) (node (lf 130306155323589) (lf 7969669054559328321544) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040902862) (lf 7969930296323065118788) (lf 16040902862) (lf 16040902862)) (lf 819749693805658123)) (node (node (lf 33538393350181) (lf 1008906379203444790) (lf 33538393350181) (lf 33538393350181)) (node (lf 12544308438262711230532) (lf 1044943974328483848) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 210014640652350) (lf 112159246647372))) (node (node (node (lf 112710479093893) (lf 125351037042712) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953575607) (lf 7517061192) (lf 12953575607) (lf 12953575607)) (node (lf 123710025195679) (lf 1044939577221431318) (lf 123710025195679) (lf 123710025195679)) (lf 3490125)) (node (node (lf 12282224791) (lf 8043699236229295472668) (lf 12282224791) (lf 12282224791)) (node (lf 1035941177349128326) (lf 1026943867859796064) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13208400242012120989734) (lf 7305703377987562766374) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3441021)) (node (node (lf 106113677893777) (lf 9150539918246993887276) (lf 106113677893777) (lf 106113677893777)) (node (lf 7449731147) (lf 8781370829800298774536) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 1071984268622544976) (lf 811091) (lf 811091)) (lf 981884780365135883)) (node (node (lf 3288719399) (lf 8043699256020504772672) (lf 3288719399) (lf 3288719399)) (node (lf 14967005335) (lf 6272568601973985820684) (lf 14967005335) (lf 14967005335)) (lf 3178765) (lf 1008926172627337306))))) (node (node (node (node (node (lf 286739) (lf 119853881704459) (lf 286739) (lf 286739)) (node (lf 7449468967) (lf 9150503900445091135552) (lf 7449468967) (lf 7449468967)) (node (lf 1108004269683425430) (lf 6493947545257412608012) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3260687)) (node (node (lf 7527046280383705464964) (lf 981896874993221656) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864796144030826654) (lf 8412670172889455689804) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843297) (lf 8191246163922941165590) (lf 1843297) (lf 1843297)) (lf 3391829)) (node (node (lf 48930482233353) (lf 9150503880653881835548) (lf 48930482233353) (lf 48930482233353)) (node (lf 44535120453641) (lf 1117015860944126048) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941383) (lf 7305793449980110340134) (lf 135805726941383) (lf 135805726941383)) (lf 3383707)) (node (node (lf 1008894837821505680) (lf 981879284283686956) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14966989007) (lf 936823494652755976) (lf 14966989007) (lf 14966989007)) (lf 2023635) (lf 100063074762763))) (node (node (node (lf 7158066364012550996100) (lf 126450951569419) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583834161) (lf 1008911876761583680) (lf 7583834161) (lf 7583834161)) (node (lf 16711950553) (lf 7453232280287582666764) (lf 16711950553) (lf 16711950553)) (lf 3178785)) (node (node (lf 1433759) (lf 119854284357656) (lf 1433759) (lf 1433759)) (node (lf 1153027620231053472) (lf 9150611993433217990732) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 141302345490593) (lf 7674638256163890004000) (lf 141302345490593) (lf 141302345490593)) (lf 3408225)) (node (node (lf 10478164998020038606860) (lf 1008892085954936860) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 120410416455883) (lf 1071947978631921702) (lf 120410416455883) (lf 120410416455883)) (node (lf 13355929156955920744490) (lf 7969876238833885413418) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 100059182202891)) (node (node (lf 88859811120685952352403462) (lf 8265006136212335362102) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 101553310987325458780586000) (lf 7305676339897124077576) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2023655) (lf 112155286896647))) (node (node (node (lf 581639) (lf 94562832187416) (lf 581639) (lf 581639)) (node (lf 11437512784544503578646) (lf 112157702848584) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810525) (lf 1044942875085275148) (lf 1810525) (lf 1810525)) (lf 3277117)) (node (node (lf 10805715085) (lf 774704902646890524) (lf 10805715085) (lf 10805715085)) (node (lf 55530236715075) (lf 1008922872280514644) (lf 55530236715075) (lf 55530236715075)) (node (lf 6778806339) (lf 1071984265401319456) (lf 6778806339) (lf 6778806339)) (lf 3441003)) (node (node (lf 4228112407) (lf 8265006130714777223212) (lf 4228112407) (lf 4228112407)) (node (lf 100344827885064449117683724) (lf 8190984947447971807240) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307430383788) (lf 1071984266475061296) (lf 130307430383788) (lf 130307430383788)) (lf 819740897712504843)) (node (node (lf 10994466657705893576714) (lf 8412670160794827784246) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14295916691) (lf 7305793433487435923464) (lf 14295916691) (lf 14295916691)) (lf 893021) (lf 9060614216))) (node (node (node (lf 1155211) (lf 918839882200645656) (lf 1155211) (lf 1155211)) (node (lf 12752076954) (lf 1035951066443415624) (lf 12752076954) (lf 12752076954)) (node (lf 15101305037) (lf 972859988789985302) (lf 15101305037) (lf 15101305037)) (lf 3260743)) (node (node (lf 1745043) (lf 864776897476165660) (lf 1745043) (lf 1745043)) (node (lf 1026932878448541828) (lf 8486529214475047567450) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307766132933) (lf 999907975236206628) (lf 130307766132933) (lf 130307766132933)) (lf 3408249)) (node (node (lf 53328528793625) (lf 8412634126500250615852) (lf 53328528793625) (lf 53328528793625)) (node (lf 8117504253868195217548) (lf 1044919785072312328) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657386792662171728) (lf 1071984267817238596) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 918828891043889196)) (node (node (lf 90673421238059478307602444) (lf 1116992771199991862) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832804037) (lf 1044946173351772168) (lf 14832804037) (lf 14832804037)) (lf 17248821441) (lf 1008922871206674443)))) (node (node (node (node (lf 1106053) (lf 1117012563415990362) (lf 1106053) (lf 1106053)) (node (lf 12819243183) (lf 8486457142587358347328) (lf 12819243183) (lf 12819243183)) (node (lf 53332287332425) (lf 7969687071156861091852) (lf 53332287332425) (lf 53332287332425)) (lf 3277079)) (node (node (lf 253963) (lf 112157702848536) (lf 253963) (lf 253963)) (node (lf 35738356162593) (lf 8265123241897275113548) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287299617) (lf 7453250302382673575962) (lf 53332287299617) (lf 53332287299617)) (lf 3539285)) (node (node (lf 10404098780955983101962) (lf 954848890023739420) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 48933166948361) (lf 1117018059967381604) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870067985174806694) (lf 7674737338654227218470) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506559)) (node (node (lf 1008911880453062800) (lf 1008900882047959084) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 16040714443) (lf 6272640657369000624136) (lf 16040714443) (lf 16040714443)) (lf 958565) (lf 918839882200645643))) (node (node (node (lf 2483134469) (lf 1117019160754192486) (lf 2483134469) (lf 2483134469)) (node (lf 864788446912544912) (lf 1026926275271098432) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52233044189259) (lf 7453250294686092181516) (lf 52233044189259) (lf 52233044189259)) (lf 3260711)) (node (node (lf 1187857) (lf 123152416636952) (lf 1187857) (lf 1187857)) (node (lf 6644359235) (lf 112157703094348) (lf 6644359235) (lf 6644359235)) (node (lf 123709622460577) (lf 1044939577892519968) (lf 123709622460577) (lf 123709622460577)) (lf 3539297)) (node (node (lf 10537361549) (lf 9150620974244193681436) (lf 10537361549) (lf 10537361549)) (node (lf 981897982156300426) (lf 1071953476190060592) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315742821) (lf 7674728336952530599984) (lf 7315742821) (lf 7315742821)) (lf 116557292929048)) (node (node (lf 1035923583015338118) (lf 981884780365283382) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123159329751244) (lf 7010555456314998652936) (lf 123159329751244) (lf 123159329751244)) (lf 1693419988264583256) (lf 116553870278667))) (node (node (node (lf 1630343) (lf 1026915279751708696) (lf 1630343) (lf 1630343)) (node (lf 12819292311) (lf 1026937269984591944) (lf 12819292311) (lf 12819292311)) (node (lf 6241869853) (lf 1044946173620207628) (lf 6241869853) (lf 6241869853)) (lf 3375425)) (node (node (lf 14026940553) (lf 8264916049926136627228) (lf 14026940553) (lf 14026940553)) (node (lf 55531042086981) (lf 9150611997831264501844) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 127554489204772) (lf 15369789603) (lf 15369789603)) (lf 3285391)) (node (node (lf 10805829783) (lf 918828887084433452) (lf 10805829783) (lf 10805829783)) (node (lf 114912724082885) (lf 675614713312362504) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211047) (lf 7674737355146901635140) (lf 7584211047) (lf 7584211047)) (lf 954848888546885643)) (node (node (lf 783720904639398026) (lf 8265123229802647207990) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698569923) (lf 8191237149027105013768) (lf 14698569923) (lf 14698569923)) (lf 2105581) (lf 981896874993221643))) (node (node (node (lf 1155085) (lf 1035933474257109016) (lf 1155085) (lf 1155085)) (node (lf 4094009373) (lf 1035953265466703944) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 7674593214670058078230) (lf 14832738461) (lf 14832738461)) (lf 3195211)) (node (node (lf 1745029) (lf 1008892084880998428) (lf 1745029) (lf 1745029)) (node (lf 1630279) (lf 1035947768177016922) (lf 1630279) (lf 1630279)) (node (lf 129757741859012) (lf 972891874627551268) (lf 129757741859012) (lf 129757741859012)) (lf 3506553)) (node (node (lf 35736342700049) (lf 9150503889449974857772) (lf 35736342700049) (lf 35736342700049)) (node (lf 8707854109071898083468) (lf 7010483398720960593928) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657386792527724592) (lf 8191327255104513048646) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 1035922479140667403)) (node (node (lf 130304007577741) (lf 1008911876090298432) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564352151) (lf 8781587002582412951560) (lf 14564352151) (lf 14564352151)) (lf 3293443) (lf 1035944469373550603)))) (node (node (node (node (lf 1204359) (lf 123152416636939) (lf 1204359) (lf 1204359)) (node (lf 16040452267) (lf 8265123235300205346880) (lf 16040452267) (lf 16040452267)) (node (lf 48933972287513) (lf 6272613637970259607564) (lf 48933972287513) (lf 48933972287513)) (lf 3522841)) (node (node (lf 1302673) (lf 1026937269984591896) (lf 1302673) (lf 1302673)) (node (lf 1441187618913386528) (lf 981896876469731404) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12986944727638820388896) (lf 792721498568949792) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3473755)) (node (node (lf 14698127515) (lf 8412697168098940895260) (lf 14698127515) (lf 14698127515)) (node (lf 12101460473106039095304) (lf 136347495825514) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15638249700) (lf 7674755353052736733222) (lf 15638249700) (lf 15638249700)) (lf 125353386082315)) (node (node (lf 15235080355) (lf 9150611975841031946284) (lf 15235080355) (lf 15235080355)) (node (lf 1712209) (lf 7305658325498614562824) (lf 1712209) (lf 1712209)) (lf 8121147495) (lf 981890277923356683))) (node (node (node (lf 1122437) (lf 85766739034136) (lf 1122437) (lf 1122437)) (node (lf 105564995960976) (lf 105560633327680) (lf 105564995960976) (lf 105564995960976)) (node (lf 12765561280206010400794) (lf 7231916387398939181068) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3375405)) (node (node (lf 5435957261) (lf 125351842578456) (lf 5435957261) (lf 5435957261)) (node (lf 15235326147) (lf 8412697198885266473044) (lf 15235326147) (lf 15235326147)) (node (lf 8302034753247350751392) (lf 1044942876427452448) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3457381)) (node (node (lf 990879889489084556) (lf 8043600165833586163756) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 44535388921925) (lf 630578717038575624) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194637) (lf 7969885249331675054128) (lf 7584194637) (lf 7584194637)) (lf 125353386082328)) (node (node (lf 2617548809) (lf 100062672257078) (lf 2617548809) (lf 2617548809)) (node (lf 1728595) (lf 7969786148149640167432) (lf 1728595) (lf 1728595)) (lf 17249018103) (lf 125353386082376))) (node (node (node (lf 79174032212100) (lf 100060390408216) (lf 79174032212100) (lf 79174032212100)) (node (lf 1107989974220062870) (lf 1117009263874179144) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241820749) (lf 1044953870201716748) (lf 6241820749) (lf 6241820749)) (lf 3506497)) (node (node (lf 1812127763) (lf 8264961085922410414108) (lf 1812127763) (lf 1812127763)) (node (lf 125907840311491) (lf 116555749605460) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 972874282441244708) (lf 1876069) (lf 1876069)) (lf 3441009)) (node (node (lf 12819095707) (lf 1026915279751938092) (lf 12819095707) (lf 12819095707)) (node (lf 130305886871749) (lf 7231799291609604079624) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960527) (lf 7969903274725300846660) (lf 7449960527) (lf 7449960527)) (lf 85769020735499)) (node (node (lf 26941055131661) (lf 981884781841825846) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308438262711230546) (lf 7674737322161552801800) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 7986733119) (lf 1026932874287022156))) (node (node (node (lf 112710479126669) (lf 112155286896664) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228309039) (lf 126450951569480) (lf 4228309039) (lf 4228309039)) (node (lf 12913153249393756454942) (lf 6494019608349008805910) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391821)) (node (node (lf 10256524826167014998022) (lf 85769423749148) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12027736546106338197510) (lf 1117012562409242714) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 65427854647335) (lf 1071975465952673828) (lf 65427854647335) (lf 65427854647335)) (lf 3375485)) (node (node (lf 87046201075363972919787536) (lf 8486457131592242069548) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7449747535) (lf 7969714090555602108424) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 1044953874362466378) (lf 974947) (lf 974947)) (lf 100064618414134)) (node (node (lf 129753983303820) (lf 105560633049152) (lf 129753983303820) (lf 129753983303820)) (node (lf 14564253847) (lf 1044957168468213768) (lf 14564253847) (lf 14564253847)) (lf 3514795) (lf 116555749425163)))) (node (node (node (node (lf 1597579) (lf 1035953265466703883) (lf 1597579) (lf 1597579)) (node (lf 62126769446959) (lf 981890279399964736) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526963769369) (lf 8781370831999322030092) (lf 66526963769369) (lf 66526963769369)) (lf 3440925)) (node (node (lf 1695883) (lf 1008926169741606936) (lf 1695883) (lf 1695883)) (node (lf 141300197744801) (lf 1008918474234003532) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345490649) (lf 7305658338692754096160) (lf 141302345490649) (lf 141302345490649)) (lf 3277151)) (node (node (lf 18143888236557) (lf 9150566931048665137180) (lf 18143888236557) (lf 18143888236557)) (node (lf 99739700883462732043010058) (lf 792710508083281932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 8191327237512327004198) (lf 61030076604459) (lf 61030076604459)) (lf 136348502523915)) (node (node (lf 6778363941) (lf 1116987273641852972) (lf 6778363941) (lf 6778363941)) (node (lf 62128917192781) (lf 1044926382142177288) (lf 62128917192781) (lf 62128917192781)) (lf 7986798647) (lf 1035933474257109003))) (node (node (node (lf 1105927) (lf 1035913683047514136) (lf 1105927) (lf 1105927)) (node (lf 34638307581975) (lf 1008918473160097864) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253867210) (lf 8781442889593360089100) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522861)) (node (node (lf 3288604689) (lf 1117019159478976536) (lf 3288604689) (lf 3288604689)) (node (lf 14161633475) (lf 9150566961834990714964) (lf 14161633475) (lf 14161633475)) (node (lf 9445746396616225063072) (lf 1044946174962384928) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3424615)) (node (node (lf 4228128799) (lf 864785691287486508) (lf 4228128799) (lf 4228128799)) (node (lf 59928820162629) (lf 7305541231908302716936) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 1044949474571059248) (lf 7315497005) (lf 7315497005)) (lf 9060614168)) (node (node (lf 162730271342600) (lf 918834386655871030) (lf 162730271342600) (lf 162730271342600)) (node (lf 6107586627) (lf 7305766411889671651336) (lf 6107586627) (lf 6107586627)) (lf 17249018089) (lf 126453166161992))) (node (node (node (lf 106507) (lf 100062672109592) (lf 106507) (lf 106507)) (node (lf 16644571318) (lf 119853881704520) (lf 16644571318) (lf 16644571318)) (node (lf 14832853205) (lf 1044923084546768918) (lf 14832853205) (lf 14832853205)) (lf 3227973)) (node (node (lf 10403111059) (lf 8043645193033766928412) (lf 10403111059) (lf 10403111059)) (node (lf 125907840311429) (lf 8486511200076538052698) (lf 125907840311429) (lf 125907840311429)) (node (lf 13134604257418382180388) (lf 936856480001851428) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3539313)) (node (node (lf 14966841503) (lf 1116987273641525292) (lf 14966841503) (lf 14966841503)) (node (lf 130306155323533) (lf 8191029983444245594120) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040902830) (lf 1044949475913236548) (lf 16040902830) (lf 16040902830)) (lf 864785690750451723)) (node (node (lf 26941055082509) (lf 9150593966940080570422) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564368595) (lf 8781541966586139164680) (lf 14564368595) (lf 14564368595)) (lf 210014640521278) (lf 112157702848523))) (node (node (node (lf 112711552835717) (lf 7114129432) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953575599) (lf 136347495776328) (lf 12953575599) (lf 12953575599)) (node (lf 15101321423) (lf 7305793441184017317910) (lf 15101321423) (lf 15101321423)) (lf 3178833)) (node (node (lf 819742003734659206) (lf 8265060165114212745244) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 44535120453701) (lf 9150612004428334268512) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608643271) (lf 7969786164642314584102) (lf 128108608643271) (lf 128108608643271)) (lf 3473789)) (node (node (lf 123705863938193) (lf 8265123224305089069100) (lf 123705863938193) (lf 123705863938193)) (node (lf 6375989319) (lf 765686706262540296) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 1071984269159415896) (lf 811059) (lf 811059)) (lf 981884783653765174)) (node (node (lf 4228259887) (lf 8265060184905422045248) (lf 4228259887) (lf 4228259887)) (node (lf 16577716423) (lf 6493929530858903093260) (lf 16577716423) (lf 16577716423)) (lf 3260685) (lf 1026940570868416602))))))
set_option maxRecDepth 524288 in
private def p24985 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xadc15a858a8dc7170c28d46db807204cc72846d180be3852280c04f0a01100e2018404828b08140a246cf80be38fa364c3111ba10156020805489bb163c26e410f80c2043a03ac05f00e90bce02382f28643019419042f1808e0bc217bc04705ed0bd602382f4834f01140d340f9808603e218fc065063d0f662c883d887bb16441ee43db8b220f6a1ebc59107ad0c8e03283228b6316342d845b58b1a16d21eac59107a91afe1358d8289bf163c26f44d98b1e136226dc58f09b51ad637586be8c871bac32146318dd618c2309c6eb0c251ab637586b48cef1bec37b465b8df619da31cc6fb0c71187637d861c8bd71b8c2f546018de6180232cc65b0cb118fe32d863e8c4b196c31246178cb6185a355c6ad0d551a6635686988d1b1ab4346467d8d5a19f2336c6ad0cd9188e35686228d871b6c36446c18db61b0233dc6db0cf519ae36d866a8d6f1b6c35b45838e0e160a35dc7070d851a8e38386ba8c9b193436846a18c9a1a8a315c6a10c5509c636782708d3f1b3c34f465d8dea19722e6c7030b991be638085cc8def1be42e646e18dee1732323c6ff0b99191637e85cc8b071b842c142718c8e09c22f7c64504e100362f7800c8bd717ac0064e2b809a38aa6f1c06b1bc536f60698dbc8117019c045408780ce021a0d6c04d03590cb6036832c866301b419841b1809a06c20d7c04d035d06ce02681b2839f01ac0e742fd809e0bf207fc04b01fd016e024805a810b019c042408380ce020a044c067011136360348d8c823701a408d4e5d8a82175272dc10702e939660a7862f809618ba31ec6db0c7939460638067010a020c0c38e510309395e2f38d9a9cab012c0a780fe9ca715140f94e518bce3672727c4b10ba939362428e4b87921112325c6a10c95392603481591c91181e12b825e81230e4428740578c0e024201ac0350092015a724c0d5070e02b270ace1500e9391e6ea850e9b2716346c9466f8dea19ba721c06b041602b2197c06d065d0cce0368332828b05140308e429c8b026c05582328d8b1b1437d87090bb5390e06b823f0bd9390604d82369c7f00ac03a40739c2a01ca71ec38f0ac138ee10b85608c17182c0484e3987ca10aa71bc097014e08ca71ac2d709dd180630080908c9319240484e058152029c2b046498c0e1b3c3244177812238140bb4e33812e029c11b46198c1a186231ac6a10c69197e371865e9c63036431646698c9a19a270ace150121180e30180908cff02441d3867f0c01071e03181c6837b38940de86330dd938962c68e249c5f09ac11082968be717cc31846298c1a18a270ec0491c3938b606882368d071ba432945f18be21a0a715c20d035938a62d88e278b9a1b9c37d86f88c671b6c3194e13812e028470945b38b1a0ee420c844b0b6517de2fb868c9c4b16542d84e238a22142a710c7090d271bec3494e1f844e0a42374c6eb0dd1182630480908d0f1bec3434e1d819a384a70dc181054d1b6606386d89c130e242b0421b84361582316c04b02b638222fdc6e30c5903de31486e30bf5031602180f680af031402b45ed808617b270cc7050bbd36a62c68dfd0e0b17346d487049c2f363c3584e158c021bcc2fe45f1812217c430546058c0a0242332c6e30cc922f645e85551181384e01b80569c2301b41c180ac8c1b1b8c30645ed812218142f6860d01f11b6603381330db1381670286269c1f025c117462f81b203fa307c60f0d9e18ba706c7091c171bec3624e09849e03fa703c0c90465381637986008db300e404145f58bea1b626c8c5950bba36442d74d938b2a364a6ecc41b07423762701c46b07d1065e0cb858a82fb11bc0be45b387ae1a342d985f78bee1bba700c45502d6124a6ffc5970b5d17e637285f90e0a37f62ca85de9bf7195c1494df98c9e37de2fc87051beb16742ef4df38c9e190638386409be312446f7c6870df61a9a2f9c5f30ca537b623085d48d131bac34446918d221c1c30d46158bee18526f5c6851bd31c1c3484de7830212fa6f2c46f00ee05fc09b417d82fa01dc09b4229845205bc14b4de38426073a6f0c46b0a820b6c1b24ddf8852178c2e24ddd8bb6159c6edc7050e0e1b4a6ecc5af09220ed637486eb0d510ebe1d7809b0769375e008802305c90166024805886570ae41954dd580da0e2c15c83329ba713fc2c54dd1860a2f726e7c04f0b4e0bf2280c2fd09fe14042c54dcd813e02940134dcb8b9a1ad437586fc8807169c201804f07160bf26e4c5a30b89371e2e1842a9b8b119c1b54dc38b0a16242024dc188e6125234ec6f30d39063e233836e8313063c04b81889b7f15142ea4dbd894a0e1c1d94dbb8b42162a6dcc0d1054208da33fc6f30cfd08461088562865701b41c5832a881310242c384029b6f128c24d85d49b6b0e1c1d98097090936ce20284030b4e0e146d8c04f05620bf26d7c5cd05221be437d86509b5b166420f85b29b5711bc2ea4da98e0e1bda6d3c531063a14926d2c58d0b62136c6d1c6e70d671bec3594da183c2367e2e6863d0db61bfa6cec5451b37119c2ea4d99889a0c7421b4d97889210ca6cac58d0b2a143c2a48d938b6217746c8c6e51b1f1c1c3824d8d81c2046a6c5c58d083616d26c4c58d0b3216ca6c3ca1304d625ea1e3c3c5078e009a6c2c539044a15ba6c1c2250a7207822d7c58d0b5d36061ce83a11541) (q (ReplayFast.packedGroup 6 0x209c16583469d1f019402f8063105214e411181e30c6e1aec76d434b88ca0d143f742ed85da0d2c3f782db103e0b14413852f098a3a2c743c4d906c71ab4363434b85da0d2c3b78545058a1ef4032806306c62054228840f07ba1a2c3618edc86c70d14773434b8f7a0bb41a587ef1d4a0d14091882d00ca017c743826b0f3e179439d85d5082e0d8a743c2c50f7a3a3c3de83451d4e20542c88ee91d0d3a9e2c88451081e3a1e77583dc86970b6c779881f0a7a0d2c31b86bb1d4d0d2e29e805f00c63a1a176c7d905da0d2c22d8ec2868f0e747458ec7068d0d2e162805f00ca1f64767834b0cea1aec33c4ef384de3b0a33cc06500c63b72176c7d9007a0b143de806500be1fbc172845705660bb4767834a85db018403286790cea1a246f483dd1cea103c4028e6710290b8e171801505d93bc63238eef8bea15ba1b1c35706c6312a776c0cb010d3bae34686f89dd3171c22b87d91dce3a342a088270d8e207c26286ad059a1362773c123105a3b962f185d49d1f105c39d4345888e0d1440a8e8f08ce117434a87d9100a1a241648ebf87720f6a1a2c44700c2019402f840f1d7e39d440284610fb20e6c16483450cf21a241ee4ebf888e019402f86970cf63afc40284610fb20e6c16483449d7f1a4c353840f088e11cc75f84909dc714bc7454ee1822e09a276fc6870d6613642be83d49dbb20a476dc8270a4b14b42924ed78b8e172c02f80631d253aae03280630a563aac4144ed185360992767c5371051091e13a82469d5f191c36185269b531aec31b412382463abc3f784570fb23b3c6d483b70b123b4440f85411dae3b6637385b49daf1a1c1ec82c509dd3b4609185c71da21b9c7058ea69b53048c75787ef08b21d546d48805088e3b443728d8f022e39dc22084711bf93b462da8ecf9d5e3b643f74eaf8b2a03b42d881230eaa116c3ec84470b8e1b9c7058e8d1d5e1752766c2db09dd3abe09185cb00be018430e812108aa20542f3879f02d21cea753ce8b104d36a6091844f08963b32091c06100be048c2e48da9024e3b426d4ced30c3d048e6d48805024620547678ed71d5e1d54136879f0bce17542328ea69db3106439d4ed79b5220142c6806100ca017c37086f91bd2188c73a81271d993b3e6d488050246205476788289dab1914769c6e91c493b4675787549d9f174c2e7859500c2019403188270a9a149436386cb1c161ba434c86d51d9e10d2757cda9100a03b4753c7ef0e76106475b4da99b523b444144da987923a9c091881508ba16546d485d50bce1e7c1368755022e03b422087ef0e7611c420c8eae9b53163437c862308ba018402f81270eaa39dc08b8da908e21102768c5cf1d4e048c40a845d0b2a019403188270a9a149436386c31c161ba438686d50bb63b3e23885670b5e0e5c20684b49d9b1d54765c0ed0fdd3b2675c83d69d57209c292c54d0a493a9e413852d10513a9629988269cef09cc354c11704c9048e75387ef08221aa40918ea70fde10447628eb7100a0194031849108e23aac373861d0d0e382c1eb857d1cee018402f8ea49d573a9c75587ee9d8f1aec33a4ec59d6e0f244024ebb8d4e1242753cea701da1d540b5873a9d4f048c2ca873b083e125c1da85ae8247048c20f873a82473a9c3f785950b5e1b9c37786ab02463aec76141239d4e1fbc30e806100be12340918ec381da1d52760c7bd1d7f0e844144ebd899e009a758c47308693a9e032806308223a9c35386871c160f5c2be88270a5215344144ea788223adc4028ea7091a3ac43aa8ebb9c021cea75cc68d0dde16ba75bc06100ca39d41dc8eb58d2a3ace34483d69cef172473b4eb1891a10442ca81171d5f16bc2ca86e51b1e177c756c27304c93a9e2088ea709253a960938ea49d5710442da4ea788e6201420885951d4e3aa637385ae9d4f0f24238806100be18740918ea58eaa3a8e2318ea1822e1102354c6a70d521a1c37483d70af216ba74fc39f0a6e0d2274ec2c509b13a6e26784cd004d3a0622a8e809d331aec3704e97878610fa73ac44b1ce91a0e34182929d2b05fc0bc80ac9d2708940f14e9184d61e7a747c06100ca111c22e8465100a39d43f74e279c4e16ba746c541104e3a2c40f4e8380ca017c7414e8b80ca018c73d4e898a56019402f80630b96114c3ec85450a821dbc413881f098a149c366863f1d0f067c0f24e858dd21b1a741c39f06913a06030805f04da05b40924e7f8d2a39f637485ae9cf713142934e798bce175273bc527104d39d61dc84369ce719ec3104e7188de05f40568067026d39be2308444807700ec042418f865e0ccc159818e978b2f145d782091779192e304864b04f52f1610081ff178939b66988d37061e34aa698c303061234c2624cc5109ea3122735c483079210fa734c54506d912f604d80990ac112de25e85d1096d05560aa80fe9ccf0f2422e8479087d399611980ab07610036154800c8c5712b42ea4507810204da282c5050a0e162a15dc2bd0576162a006c62b0019398e37582e49cc30e1417e4e5f87820fa2728c2a30ba938fe06a82369c2b0a641174dd182ba03fa6c1c46b0ba91c1e10782368e070a0405647018dd60ba237fc2b105c918a601282e68917122c0ba862901890bce15482f28dfb056c31746fb8cb2173237bc5350ced1bd62a08daa8de7173432c82928dd7) (ReplayFast.packedGroup 6 0x123c7b28b7898b3028404a818d0e52028c024810316d206d411b8b6c8e531c940508095009a012c024818d0e5231645a8810316d53166026804b020a041c62c4729812a028c11b80a1031a013439487330e7e123c1138c9c99fb089c14b4ccb999606ec67e4f6f8b463da27b6c04f009a01241828311172d3dae0da81b7176d3d9e7b58f691ecd3dae399872d1ed2103c3974ca3809601246338b8902023262638c04d009601245cd8c710202328a7b4c04f00960f042034f679ece105c20987b29ecf1f9420e87ac9a8738fc6a14d399c7e34e2392c72504963d9605280a1009e012c24285a30792101a392cf650e49183e0d3860f01f13d967b285c31ea23d9c660804b0202322a7b3c04917d93d96050809504ba06327b1c2750f111c96399840d1ec6096c3924f6384ba1ca413a8df50e1e1aac2488f63044e1cfa7b1c5cb1ec609743944f6384ea37d47b0c2911ebf196438847738f0205cc3b94f5d8f661cb40b987889eb708fc6574f598146025411b4f5788c617527aac04d00922fb4679cd1d036e33ca7a9c4cb0a193aee7958eba9ea3029404a83b28ce316240cd42f185520c04178465f86e20cdc18f82d30cbe19c2650cdcd05f90e4e1c982fc993f327c1838ca09e9f02a404d818c9e9b065c0d64f4b8536098a7a4c3cb0582162a735c461064e39aa7a3c3d70d12194a7a2ce951e613d0e1f2836e9e831b0c34b4f3f8dce1acc26c46918d22049279ec53f06853cee1e08f398b56162a79bc03700b13cd61668f33898a1362798c46909753cbe1e4843f068e102a796c151104d155e29684730aae15f42bc86c50a41155e239852d0aae10c2795c53508a2103c1668ede9e531b542b74f278ba604dc01c80869e4b191c33d834c9e4716ac2004e878a6a15342628e870a4110c62248473086107d62a2808103e93c8629e826b033e08840f34f1f8aaa13ea78ec4db1e371ab436b4f19833e137a78bc39d0acd3c56036806908c6110a789c82909253c466c785dc9e1f1a341ea4f0d88de0daa785c5951c513c26033806b1e0f150c0fb4f0580ce01a47824e298b1a38a2782c469030204da781c6450dd216d2780c4131dff0ee41eb4efd80da01a422f8efb8786111277cc5d3026d3bde26284da9deb3a642914ef38c8e17d42b54eeb87660daa774c4730865392e03680691c9517de2fb83d69dcf17d43234eb39d66191276eceeb07a93b6e2c68e269daf084c0ca81ae9d9f14cc2aa86770e123b02765c1990b153b162c5819904d1182603181fb0c113b0e2308216966b02d405f8b349d83166c2ee415382a602b275bc20b04653aae1c283b09d4b008c40f83c701e13a4629a876e9d1f13146d24e8d9b4616c2744c26b05250ffe1e583ff057a162a125c04b0495324e1e48ea089bb131426e47d799261ea416687d699270b3c16487b698a709ac1128dae982715a4590c5f50dd919f634486c68af719f40a88185025609a2125c04f0811090e121857b049520b6107828690531aac37c482780d608540564619843206b2087c143021e1864062481f89a220562d4858a868f0e2c1a348058a461fbe13987d9838a098a2abc6990e1e1a5c361854d0a4208e62bb85da846308e404c823088eb11d42ab85da8f7b0e54108479f9b1e176a3b7c4c309b51d5624986ab0e1d1cee2f285d48cf3178c23285d486b3119473c434b88ca0fa2176c5950b65085e1e484408247048c41682170eaa0bb4136834a868b15342ee42ed8cf21b2c176862300be085c3aa8061024d0bb610b8755024620b422c845506b1085e1768217100a0d1440a8473081a112403280611d621a4c3538ec109210d1609184271059085e091882d00c2017c23183450baa178c40a873b0b7a045c3b787ef08a2085c609476f824620b4212873b822e048c4168463068a17542f1881500c2017c07687ef0e7611442098217181d19f60a88349842a0a1a1a2c829024620b402f80630a560d1440f85431d561dbc366863f04463b0c0f143458a5620a4091882d00ca018c1a28545104e1f6429286cb0cfa0d24744845706b320543f7842905d90d26032805f06920e743de4345824620b43b78ec30ede163c29583591d1a1f643cf863f068a17323cfc76f0a5620a4091882d00be018c0f1822506950d662c7852b1052048c41686cd0d8618fc3238ed706950d1622b8eca842f118c091882d00c20194031812f104e20a429685250a9a1b2c361867d1d061f64040876f042e0c9c1ac855d0baa2c842f28e910c8d085e6478c93042e157a176c06500c620a417686a71c163b6a176c123105a0d142f1881505da1fbc22887bd081e3adc402882907423b142f2879f0ba2017c24b849102da11c43aa8441087e04bc2d18c5308020e0c1a3c2b905f90bb61a285d105da397a1a2c7bd00c2019402f8347102a3a3c22383450fde11ac236845f0fb21d54402839b1d621a5c34d867b0c4a0d242e481269d1f0bb4091882d1d1e1dbc75287ef07d2161c2e285d50a86145a752c347102a3a3c3b782ed0f7a103c2ea85450a861f641d7881f10520b2c1ce8d5c9d1f0bb47478e5f0fdd3a3e7478347102a164475284510c8e1b0c75585d49d1f048c761882c868f048c41683470ede3a3c761c26b069709743cf43478f7a0d2c1a3881f1d4f150c2ea43478f7a0d2c032805f0baa14ac2a287d91052))) (q (ReplayFast.packedGroup 6 0x123e1ae83b0848304d40248241091e127425784a9095a2de45fb80490b8612845dc88310ba91286025804916be04f405f80a5012a0ec40248499179e175419a8049009a2e740fe804f17b6028c01f80190f3e15141af8be5039e2d1c1bc8bab0062127e0eb86d089330f94300448f848204d4024801b001e1cdc2478beb05fe2f3c1f282e50ada208c2f38f590d49123e09a82410e6e128424c849f09c20bfc2fe804d0092006c007848f172918062b688228bfb17f42ea80950092003c2b68bd10b8614742a08543010e2e0c0178b3c8bfb012c02485d50ada2f445ab8b71027a03042e1807586e6012401f87eb174a018c10186010bfa147405280950092006c00785410a86021c1968b83167a2f240ec833900e91fae0518019039e150c28e456d87ca15b2270c241009204d42708bec8fcb2f8419e8b4289c3170c24f84990baa0fcc1f584e08f9b1f5c3e682cb0fd51cde0248241009e2f6c1f582410092013c5ee81350e6e2f6a3e9c44b1dfd1cde2e1849f09320fcc2ea84e18b16138428e4241826a090421187368f3f029404a835107611cde181830d014a0254027804b0f3e127425784a9095a321c65d81010e5e175416683b10a821cda3cfc04f009a343c3c0c1b719c5090609a8241093a127c24c8423009e01342ea856d0f020c1c68381b719b91e060268d09036e337a2b6c01b001e0ba42a082e489ef32c41838cb2891f0f94157c2e905ca15044114241809e01341208d13036e339a120c307048212a42568423014a02541578d650b8617541ccc3b10a821472157c01b001e0ba472e82e48483013468d81b719e104d609a83990f02123c12080a5012a012415784f7091e146a27bc241091e38e409a8781048213dc1cc848f009215b47a88bcb10320e743e98d490a3915b6120848f009e169c09a878109ee0e64206881d014a0254026804905fe0ecc40c8b990b6a1bb42fa851d0996143c2a48c89036a15b227bc399091e029404a8049055f38e45e882ff07662fb2120c781026a0abc120830706121e7c02684f71ea23462120c2af0f0204d4026804904822e6c27b879f8e52204a27bc48f103a13dc27a873f8b5e1e7c37242af8f0204d4247881d014a025402487e5082a1cfc1578bcd05fe0ecc5f442af809a04d4247881d0fca1054024873f1736012c5ae804f058a16d437386e50d0e363c1ec83b70af2101c2d582af0bbd1cfe09a848f103a1f9420a8781060e1cfa3c0c781197204d42478f19009e012428e8bdc9e33013c0248bdd014a02541d9881917ae0e743e98d498a822d9265cc135009e012465c83971e320f9467782411a913c661cb848f103a013c02487e5082a38e46a48cee9973123c7a88cb8848304d424782409973013c02680491a1e2f5c71c8cb89a932f6465cc1b7197133be027804d1a223db46874cb999ca0c446714c919ada0c446b84781826a0e62398c7310ee7389422585838dce1a1c1ee439980a61cca157c23f0f010ab60528095076109063998421103908f627a82070c0a199417b8009055e0ab42f68241047a16bc2c186e4826b121c1cc8135014a025402780490ee60ecc5eb4773826a0e643b98c89814a025402483b3170d3216262852f09b51dce1cc80a5012a0ecc3b94c59899613aa5dfc5890b0a101a411c017001e36ac0784773826a123c05280a3009a01245cc882317d2106c3b9882b171713d42b18bee9047012409a848f1c722fb44118bb510622d9628e851b099613ba418c0a3012a14742a182329047012402681b517310e6609a8399104620c4181848f1c72029404a804d076606dc6844831814a0254027804d076606dc6874823826a208c18180a5012a013c1d98ce290470e642478e39026a029404a83b319bd0e661cc8309026a1cfe0528095009a0ecc68c81b719dd0e66247873f026a029404a804f07311dce20d840f0ff21ca62d38f6887330ecc6b4413587320c34188877307360e84247804f00961ca409a8c591c7231fc0808cb0826b123c0508095030e063409a82a51062208a0a2cd49028a3242418c5d50a821f72411c5d50a5620c441a8823098a3cfc2da47598b2a176a1ccc48f07321cfe20d841d0e850e8e21d84848733013c3b98049009a2e5c0258b5907320e8c05080950e7e2dcc0c3818d05362efc0a2812b16c91cfe247804f0ee601245ec842b07421cfc0b587588feb1514040836e8ee70e84247830505fe20d42da86e70d0e1dcc3fa845107b91dce1d083050e7e123c41a85b50dde1aac700875981da1d62392c45f0ba91a960268049173a2e2c0da8bb8891f123c2e1825d091e10343928c85084a096c3b98c890f663d743d68cc30d4a363c7b18df49913028404a818d1912028c04a804d00922e7c5c681b5046e2eea3b9c0a1012a06343bb8773191232e2661c45109253226027804b060e32240808cbc997301245bd4ca38a7a3c62642c7250e7e1cb2247c25d091d2fc60db81b919460a8466b448f9eca028404a818d17e2123c7ae8cc297e3123c3928f65009e01245f883071add3166027804b060e32140808cb88e7f1ccc394c3a10e7d123e12e872918b206e43928311091e3dc4082872c9ee3028404a818d0146012c11b8c5a891f123c083873298b31c940508095009e012c024818d18b22d645a683051eb9316639280a1012a01240c68c590e66) (q (ReplayFast.packedGroup 6 0xc542568313843e17520b7c24102de0c4c1bc8399895a12a42ea43799ea20c4e0b780c5061a03e40048241009e0c4c6b64315802e003c1f180f108d210aa189c5c316c905be07c816f009e06dc674416f8482031418680f90b8620c40b7821f814a02541cc416f809e126a0a2c52b0e3e1c5c2da86e71c163a2c38d40c581f2002412080bb009e05bc6aa85c3028a031465884ab09621754027804d1a0e20c40dc8d2a818b013c6a78375009631fc08080c4828b013c6a78375017a012c63f814509ee12340808732828b013c0268d07009631fc0508095031a061c14d812b028905be052809502de0eca0bac4cb09d105be00480f9009e012c63f8241095e32c40808397081a355418985c30cd61d0c37685b481f3014c0048303060e029404a80bb04820dfc0b780c50766357c23880f90dc503160a4840d090e109c21187430e5e16d4373868707b20ef41dc80c508ee1a8430840f98bfa1034027804d0096169c205850d07be170c07c849f0e8505be026804b18da06dc63240f9881a1cbc2fe85a707b2002e1db858a8013090400d800f00120f94172400984820f9400b800f00360ba42b680bb08e217f427585c31c7203c418a82c5081a126424e85f102ea189c02b84a10016002202bc04b009205040a48b4c8017015c120840d07ca005c007801b05d215b405d84710bfa13ac2e18e39093205d42f380f108de123c24e8315009e0134025800b0b4e143c12f854904ae09cc6c88049106a1e941d2816f16e9002e07c80a5014601242b1821f09ea002a10fcbef01822df207cc04d00922e640608b6a8013179c1bf803f043e1814332860d0bf6002428d400b90560bb43f64009809a012c02484f305ee097c004800b047603e40d38b50843f179c027804d0c0e09cc1bc85ab0b16146c1db850f0a92365441a87a50ff2087c1ec868b0d1e18562fa86590ad2172414846079eb20294051804d009601245e285630213169c303405781760c541bf82410ada0f9400b800f01e2006c17484710bfa13ac2e18e390932179c7ac840d0be205d43138487058a0294051804f0096012401f88090fc2203c2da86e70dda1bbc343866b0c2a0f6418c8109076e0e940a4840b08ee169c2d5869f0ac60de45e280568c4f11bc2388c928be3018c032871f0e3a16d43738e0b0a4a1c6a0bac315002e09041f2800f00360ba42b680bb08e217f427585c31c7203c4243811d06fe0b1420685f10172014c0a084a102ea10b4313869d08ed17c605d831504820f9400b800f01e2006c174856d08e217f427585c31c721274237848f0932179c7ac8307009e013464f81b9194d13e610386d0875317c41d44315848202ec238801b002e003c1f282e5093203c42e88c9304820f94007801b017611c4172804f09321704162840d0096128418a8809101e1f842ca85b10dce1bb434386c107b20edc2be840b0b4e200c2a784f88bfb013c02585890b0a102a18ac2410036003c1f282e509321704162840d0bfa1fe422583dd062a1a2a2fec241058a10342ca85b10dda0c563358053062916f62a782751d81128639787310e85127e2ca8eb8891f123c315449d8036003c1728499096216f4215449b837234d21bcc0a30142179c1434241848202ea182cd55061e35c2157c3030612358a09ac30902690906238824a826b0c1c6bd40bb814604d412083050bfa0abc183830306120de405d849b1b7212fa24dc30706060c241bc85fd014a028c04a881907610de63528d610936357205dc305055e04d412085fd093a0c2418180a501460254026804b007e00642ea848f1ac232046858d31094a1e7c05d81fd196a0ec46ab813d066a15141af8379039e311424f8d26893b0c24183804d1a3206e469e42af826a090418285fd009e127467782af06221e02157c04f192235a418682af1aa112761828241009e12740268d11036e3392247c0a5012a123a24ec305061e04d4120849d093617f405280a3012a013c1d884a10fd639b440ccdbf04651fae027804d0372341a24fc02b093d128604a80a5076204d41208305093a126c2fe835d0ba912762fe80a5012a013c6b7830f0622354c6b584a1093917f6051804f0bce17f43f58819094634e240cc04f1eb234d41888d368fd7179c051830706121fac2518f591a791fae6a18d788bfb01342fe8307061206e468f84a31a3117f6027804d0372344c2518cee860b090409a804f009217f41828bd919de2f5c5ee830b178e2e1415785e71eb21cda182c049014601341828b9b17d20bfc5e686a51712206425f8db90fd5206602680491736179c7ac87eb836a2eda182c049009a0c141808b9917da2f2c5c382af0bce3d64394c1b5176913862fc8e24855f1a9415785d509ce1382157c01b001e0aba352c01b001e0f9c23382e48bfb029404a85fd076118065ee830117a117f609a82410496180419a84a50946126c0518095009e012c024803f00321ca45ec8b5d16ee2e245e6813d006617543cf854506be2f8c11981cf168a0de45db86a5016617f436847298946126c3948db70092013c5c2804d172e028c04a854504661cde0da8bb28e53028c04a804d00920c045ca8b830baa151411981b517611a96026804903fa07ec5c7460186ba04d41208db7049517f60eb81df16fd13863948f6f0a25128600d800f06b60f9c172449d8baa) (ReplayFast.packedGroup 6 0x2df620d841f10f92de6054828696eb05b442047cb80121f2a3c4c0090f111a0e13a86828f8300243e04b7396ca13c25b8c5351e052d7e2968eae96b70e842b34b0180362c025abc3cb004d2d1e2978e7a966b1aec3694b1b8b3a09d42ee4b01814a0cca47ec2c1066520d621385a3080120c634686b88abf157c2b985750a4e3d0421b455f8dc23abc6f4855e90570664275476f8b2a104473f876e90533b4c38548238822206620a8a689027104420a8a6a9023034c1d9480381e6102233ec67d07ad1fd67a4833282eb14440ba47ed9c161fae36a85668fc3166c2a785da8fbb3a442b481b509f51e9656b854f15a11e7e2a6855514f11e362a6855516011e062a6855515a51dc62d18f488edf0ee42184767804e1d2e1e6858a8e870ee473a873f9bd60f5239cceb907b91cce26585a11c451cc61da85b48bf317e42d7452989921554294472f8a9a0ab2394c31f14f91c7e2a68d908e3b14942a6871b8d861c342ee46838d063622331c59d04ea198a38cc54f1d811c5e0b681448e2b14d42e646cf9d0a37fa1b1c36309b51b26207841114fd1a96292852d1d311a8610582368d3f05ac436469d80121d2a340c0090f5919762c7865c8cd30e842b74663834a07f232ec52f0cb9197e35d85248cbb1314757448b8282122a31ac2ab0cbd18ae05c8e5a80af0e5c02b4305881a3d9a157c2af0609189e2258f008aaf15342ab46118a5e3cd2087c0d51d55035e06b810e8c1b112475846098a6e3a0a303c4491b811576231855c85530dc41544241829a090211ec159047903e60ac80f88be311bc3fa44dd8a5e13722bdc2751be905562318c9281bf037c0aa40b181621b3a2b1c58d1b59021e2868563010d15b6197832d057e3a822b1c013002a073c055832c8abf15f421b455d822e110a286c0990136073c012832c89ef0e7c24844b1843a0a9a257c7710a862082255c06100ca0edc1e184370ff512a60c08f30894310a43dc82cf0f5d127e6cf81e2893b3c8c72c449b8c72078a24cce0b0daa15a2247c19f0a7a1dba23bc20d03650f7e29a84d887b315bc59085b487530a6c2bd43a7819602221bdc44b06f50e961d283a70a6e14d455143a7874a2c3429d8aae874b14b4298852f15490e8e4bc853915ad0dee22c845711f90de6449844f1071015e1838056863f153c2a68a76826b04d45f686c917e504d609a8c90862b2b541678aac86273c6c2b442f78b161bac178c4d3004d0ab62ca873e85530aac19b831e848b06546f142418256363200bcccb0372005a11ec38d074508d606f862c843f056c14342038aba02ac2af41fd8a9e177438586430d6a09142bf84fa80630c2c1a08031016e0dcc15482f10cc6199432e868105a6104c1d341c78a7613620b8c59709863cfc2d8416f88960ee41ea4149973e2eec0da8b8c828b20a424b40f98876046a062c1c70c6a182205dc27309c101d6112826b052d015e6aa830d1ad9005e0db8cd48013029404a80170766002406280b5002e090405d8471009e01340258049007e170c03a842b00ae0f7c07c840b0b4e05140a48bdf178e2e5c5eb8381040e0304246871510263c642a7881105960ea20a4c009018a02d412085c3017611c4027804b002e10ac1ef840b0b4e051403a80f900ae1034026804906fe0c540a482ff091a2e545e984f5102505260268049007e2e6458d8bef09ea204c39c882b0e3205c411e4145814a028c2b140f9809e01245b88b7505fe2dca05ac04f00922f745e882ff17d901d612080a1002e02540c380ed1b8d005e0628009048202ec05180a1009e012c024803f003203e40a28017178e2dcc5ac84af02922f5c36d8375167e00c405b83411b722ecc0fe86d103a2075c0e78ba6802f005c050804b009202d45ab8b71029212bc7278bcb0db6109c5e88b3d016e01d40178b82816b012405a84af16f6170c25680170baa11c410f40b585520bfc1bf80a501460284024803f062a2dd40a486db168636e45da80b50cd20bdc2798b8a816b017c0fe80b50c15051607c80c50012090405d804f0092005c0a28bdd009e01245e3816f167e00c4059814102c611c411a84ad040508d6024804f167e2f1c25d8bd70b9e179c1a0836f1eb21f743c681f9176608943b3416f8b86058c238816f0976173c5b2416f895a05bc2ea42038baa02940518095009e012401f801907620cd42a28351039e2f545d3837b04061b440eb8233176505be052809506be0ec20a2c241017611c40b18009018a005c11a8049084e051410f8bd0828b090406280bb01f2109c2388163002e08d42e784bb06fe050420680a3012a006415482ad0a8a15041af8145039e098c0b78e1502c6012401f83130c162cd40598b3a862707f4189416f86fe058c23880a50146012433482f709e613d40b7856317f1005e00b800f08ca11a40784315809601245ab82ff16b508d605d84710bfa002406282410baa108c27785c1062a08d43e6431580922d945e84235817611c42fe8009018a090407c85d5095a005c007842309de03c42f385c10146025402487f5046a0c543948b86862b0bfc28e8bd0843f173c2e9821f09750c4e1018ba282df029404a85cf0ba612ec1d885410a2503e606280090482013c0268049172e2e5417f8b99173e12a425685c306250316120804f009a03e4062830d02de343c68a85c31ea2)))) (q (q (ReplayFast.packedGroup 6 0x29e203ec25d1da611bc03e85411dd62c0416b882a9f5f15341128ef290571504415826304d2055c0898faf17d13e766f484329e6b05cc7894ed381d203b479a8ed31f563e727d7c01904b63af27d6c31d0aae29527d5c3cb1f553af676e80271d7a028c14382629f57168c769858a9f530b241cd840f1be337c40b74fa79d822af27d2c78115162d6c51e4fa3957a08944b84fa19496224c1cd81449f3f0b140b74f359e6a353c00980251f3b0b942764f9b8a9a2c6a580c07d08de15045808f6d09d13e661228f81849a098a6b4cdad0cee1be436a87090d3235a47748af5143a3e5c4c24ad38692025c0a88f2692ef35ac37c86990cee1b544bb8f811f3125de569897712c20c744b8434984d20d241324f9988a23ba44c38f6112a53e5e1128d850ad20e8418f4f8188a21b8435d86f90d3219dc36a8ecf1dd22bc47c0854d1f213e56113856895a71b8435d86770daa3b3c3c08ad31f22283a351c6a30da53e4e11189649f1b3dbc4c68a9d160a088c7c64f91844215a27c7c3af046225cc5428ac7149a088c1ce8d409f1b3bc41ce8a689f1715a4402c6d50da6382c6c785db0bc215dc4024f898daa1b4c7058d8f0a4a1fbc6e34f878a9a16742ed4f85879216ac7454f83871a0cb2678c26904ca08546784f81928a3b3c50d4f7f899613b2767cecf0aaa13244024f7782e60a5a63fcc7f1eed19ee1dc831d081e0b241cd83d5068619ec3454f7d844a0a5a7bdcf7b0a7e14c44bc4f7b951214cc4b04d978772365a678ccf1039e3de6009802505c93dde7bb845308922a0a7bbca85089a2ad27bacf3509d53dce26588149ee328f42298a4c9c9f393c298853312c53ba61dc8ee89edf3dbc298853312c93dbe54e853f13193db626784cd1d713d9e73d86769e833d044594f658822105420c887a87470e8c296853312f53d8e1358ca680fb11bc2a0801500fa0b7c5c14ed588963b527b0c54d16b53d06209841714d93cfe2a682231bf507f62ce81fc9ad335a456b4ed38226044408b8069099e13346e68ed31d7136ce72c8db29e6b133c6a74f2388a2112c5724f1984420a42787c4510896285a459c8b31106103c44e4f01844a3bc2775c06700da024c04f8eea8e5b0024396474388961d0a415c82b1d793bfe00c819b039a02b275ecebd1d713b76034801d1a9d2c0604a80a516020ecc1b24ed3890a17f2760c31d08613af605181ce9c0f082c703426780d201ac1334eb9804e3ac60898d4e9d5f133c0cd4ead831a04da5c1cb8306d93a864c68a27044a0a4274cc20b039d3a46159832c9d1b15343ac4e8b899e162a742c31d0aad35ae6b585310a6614b44b64145883a0512741c39f073629f273fc4c90aaa20147604e7b9cf62bd429989869cf714b429c89849b6f36dc299852d133d397672e85310a6625ba72ec99d0a7e2ac272dc57904e6148c6cb8c65838a3192727c9850a7e2a52658c31d1961389e7b085dc9c47133c2658ca08d4b0c7422686a50c8e1b840e286c31b1e098c1398dc69c2b14b4299898e9bff153437386e51c16363c292842f0eb137ee6098e249bf30f0421283e89bd7057c1324de3963609d47b04d4383a615a2218c4490dc237a432386c308e61834218810d0afa15e42938e19038a350a6e3c54d0a4215dc2ee4dc18d121b5a6dcc41b1e0536de58b8539133935a655d8d6915a136b62288449157535ae6b58aaf0a7e266a6bcc45508a6240a6b7c2b3066135ae29b853912d535a623987e0961b2c3429c853513252c36586853d133535962298449152135864ec82751441355e2d484d30b15355601c80c90105354e6a98ae5089e24a26a9c44908aa247a287c5890b0e143a5cacb9501b609a26a8c2dd06dd353e1348265042a073a6a4c44908a627f2287c1ab0a1d350e13982669a7b04341344d3988a6248a69bc58d1e0534c62d3858a9a4f188c6fd4d1f8506098a341cdf90525122613a8d890d061b942448df69a37346c22984551201346e54d845b124134662d482f69a2711cc34a870b0c1a34466fe8d0f821a3ab2685c2751b5d34261108dae9a0f16942c54cf19996073a677c9c308922712673c971089225ca672c52f1d1a3cca367c52f0d9e2f62658cbd91c1a32c2671cf3319bf3c3c35c4cd5859e0b345224ccb899e13ba65dc44b08a22b8265cc2cf17bd32ce08681c504d132c62aa859b0bb5329e1dc8bde993f0b3c76f4c93833e3692648c41119131654643c26b1c4d320613586f898ff112c22b8451151d31b60e281f698cb04341334b9584d22e5408d4c458b46162a5fbc1c5168d2f1e5e386b897df115c3234beb9d0a148246bc45111ad165e26185971b492fa627884eb05be3af25f2cf61163505160b9814497c319647174bdf8b223b72347c68f0c2e042a5edc7ef0bb925de4b089770a62191c3618bd897ab14bc5ea4bd989921554290427d84fa0992551caa30a7a14ec4b54aa3932614fc5514bd58a6614c44b348ff876e0f5a0f2cd9f03c923ee47f8bd511f6114c4854bd588aa116c54248ff88ae114422c88fe97a705b43794bcf84ea0a4a5e3c68d07b92f1676f8ed897730f4408c8440975701bc0fc4ba785720e2c1964ba584ea270a5cac28504c5136e262852f1b96136a24ec49d08112e3e1c183b29717168428748ab82da05a44554b878b4e143a5c1c33307060dba34fc69f11c5) (q (ReplayFast.packedGroup 6 0x21e23184430ada021c28680a91d59296651b839f1405292e2998c8092ef118c08b8281053a0a6c2ea8f2701361434726855c901f107452b47d98bea19523cac59108a23c0a3b9c2730fb207821d1c3a30b222af23b5c227127d1b263b5858d19121e52334c41f0ee5160e112826b1de50e8e4c388a7016a287a0edc5690daa2b4c369414584d6104c79a40b584d605cc5f085cc80fb0e34197400b81da01f400580b5028a2b8455d8a5f130a1b242ca85af0dda17d457a8e7b0cd1051605a800b01da05145348977158905162ca844908e61e345298dd915ad02d6005814500fa03b456c8a7f15ee2c1c22880b508e6160a005c07d0746076c076800b14b225fc55a8533082a16d437685f515c61534404c2230ad1002e076880f0836002c73d85b510121bb44b88abd0bea19a611186689013114473d841b0b6a1b9c37686e50d0e382c2fa8d8f1cfe3d842a080e91dba20245788f6d163220aa005c0ed101e106c63f8e4f00162a0c4b887731579002e4078e4f083616d437386ed0dca1a1c70585f51b1e39fc7b080e91dba2a5c4048af105923db42d3800b07a9203e4a98a4b0a66104453085b50a9a088c60941db874601f40748edd01da262455f880f14c62b942998451081e3db40ed85411056146c57c854d16b61b543438b198b4e162c1db83d5058a2d920edcae514c603b455f898915322be41cd82c9081e11442c885330a9a088c5ad8ef10daa196c3438e0b069a0f540ed857d0a452a7e1e5858a903b0e0c1974773873e197e11183d8874701f4076865f0ee60e8c70a881d12e63cfc56349ff8a9a37ea40ec81d12ef112c1dc8415129f17dc2da481d9c2a255479f8a6a87471504237844908e61e341d1881d083625dc2da831b0dca1bbc6c786ab1bfa1244139839704ca04bc1b5481d92a219ec52a477381da31fc40e8f6f0ee625cc542831d129e2b1a3b9cf6f0b2a27fc20a8e7d0dae105454f82c90ee52a7e54f854d1f2615a24ffcf6f147e255418e8a6b129f15341118f890ad120762ca80ed08e61e3440e8dd908362a2c18e894e903b03b43c68fad1479197e03e814501da197c2a08db713fe2644564881d161220ac2a682230ad21b543438b651e823e7a4ffcdb701da11cc4ff80b515b60e84580c54d100a159a05ac4490dea150420780b516ca0b140b78685053a37a4132810d1dd127fe6db8a8112be19ee2a682231f15197e03e80ed18fe397433d8aa1132229b456482c90b222c2418e839d0a9a1a947c48f3d0ad619d40ea865e8cf703b433d8a8d14ae0c744bb467b9cba27fc33d840f16621a9a33dc47313fe103c33d849107422aca4ffca491d0a2a020a2c07d028a17a437a49659a1e3ba2415c54101d23b747b684ea8f1b11cc2288595082239f434a870b1a223ba2218c31b058a0d9205ac40f08e611440748edd1eea043477486950d261a24353816f09220b14186839709d202d47b6414580fa03b40a28f6f08622b244b98ac5156a282c542858d04d61a945634431828a3dbc0768c7f00fa1e342188b07144e2a74534898d10460b247b1478d8b2229644bf8a170f1a2b92218c591028a3dbc0768c7f00fa10c441585910592259420a877292cb2644515826b0d4a2c22415caa113fe25943c6c595082a321a218c591105505160768c7f00fa05147bd8b19086225e45298a110f1a2b62218c43112ee0c7458049778aae2b6c20d894f8b6a1ba4689414581da31fc03e8591028a1b244a78af71c9e28746448984929f1b242398b310dce16d453f85839f522ac20a2c0ed18fe01f40a28e4f0b2203a44bb840f0b0627f454c8c8912c5160e20782c9129e160c2da494f8b223b744c4880f144209ac7b686e117be1aec1db8ecf0b16169c579414581da31fc03e859108e605142078fa916621b9c2da8e5d129d2cc61dc868707ad253e4b78a0704d63c4c0b98890828b051452489e9129e1654208853304d63b6a0a2c31d02892c6655f8a09150625c42c6826b1f412c064fd8a8d12c21e362c6878c886327ac51e895114ae0c74135858d08612b4e7058d8f1cfd25de2c88a6312a632444f6478d84d636e23b7c26b1f5d05162ab876f150101f612e807d028a16fc37a414580fa144410180ed028a1e3456287811f1d1e360a28d6b01da31fc2c8878d14b225fc50b8a8f15c609ac1ce8f008f1b03b463f81450b221e34513898d04d63e323c6c07d028a164441580e900b208c428882030f1a25dc4b289ff153e22241128053177925de0768ad301d201f42888203063a0b247d5833105ca356a415cd6b14d227bc51f895514d609ac352414580fa0ebc0768c7f01d201641188511040620ac0a28a0914962a0c7d18abd15760e6c2a68d40828b35ac118820308e625dc5808a8912f2284444c8e8315ae09ac0a2822500a62c62580c4730f0220147d2831d0736155c5988d871f4d25de5298a3d19622942415c0ed15a6043463f807d0a2216444158d6b12ee35a2415c0ed00fa144463f8ad3021a20ac58089fd04d6258a580c0ed00fa144463f8ad3021a16444158b01081e0ebc07482c907363eac17285c31ab92c0652f895313da09ac4bb482b877220ac2078eb51dd120ae4158ee895a70994678825b15a520ae6b586970d321b0c2fa870f160239fc4158a429603256c4fa8f9714f920ae34c870f0d2e1b0c18e8e7f0aae) (ReplayFast.packedGroup 6 0x253e16783dc89b71044228894e86c714f42c783630cee1b8426d86d50d7615a40e98eb4932b20ac51c41fb833e26542da40c583f60312518c9711056282244ec0b5113927764158a1493b73a240b9889c934f14f42978978933716bc4cacda31ded264e0378f2092cf09ac37d8e888eab0b3c1668a468747097412d87550746002c4ed896701da2b024b3c7550746002c4c58a2315f63ab456e822112cd263e78886d292cf09ac29985910896342a4a4c2750521251e13a854d17c91d5612e80ed0eaa0e8c7568b05131a289c135853d0b1e2b1465d86770ca2251c12d89dc928f2634513826b04ea3a823b9c2cb14991d5675683a301da09743aa877312fe25cc426844b077225244aa477381da14bc2c7894712ce28a4563844b0c8e18f40cf82210ee620aa4b3c94701da096c4b3844b0a9a282c4e282251bc5259e0cf8b18928f285c57182250a9a096c4e7884f17c91d562978967128e263c2a682270ad21b4c6c7825b16361d524b3c26b1452254e2a6867c929314bc166841719c524e6297822706263bda430c5470ba9217e0108eb089bb131429787090e1a1acc31c8e0b0bea13740f385211a8215aa427c275139d20ae1358d088eab269c1358938874709741d1466d80a619b4651467d8b920d8e0cf8ef71e360d8a33dc7550bbd181e2a685db1c2e3bda2f0ceb51c1a17821d1c00b1d5a19f41d18607154619ec4278d6501da20ac42f85911ad22b3242fcec1129222d2415c88b150e20ac23981730b223c4a427caa301da396c57546079902181c135896713263a144ca4607945e181c500467b945e280450c8607863a155c51843a38c0e163c005867d15463ab433d83a301da11cc430884f1182217c760484f8b1e2524135899b109e25ea4a4c17308e611247608f13082615b2430c88f0892163c0b9882b1e2609ac4b6482b882620aa42fc26b10a50e8e756867d00162a8c30383a28cf7181c33e867b01da28dc5028a130e86104c439467b9d5a287c303c00b0cfa2a8c756867b01da31fc4a9847310be365c430896b10a20e7c16781730826343c303486188e632c242fc4730b1e09ac65986770ca21c242bd8f7d02e6096c42f467b9546352407688610cf6250474289488cf711cc33d8c65140621c452c82cf082637c2687cdef02dd31962398efb196521867798944909f104c3a1467d9d5a002c586867d109e28c4575899508e6112413580ed116e2b340b985911a1d213e33e800b161a3ab40768e1510c2396c6b48591109e264c45a814588e60512427c4730a9a08e41358e4f109d08e623985910cee319438482389ad325d444b8acb044a35a272dce151302228455b826b02e616447694861961a28bc50c854d08e620145ad89f08cfb3ab40058b0d0cfa0e8c23980ed10c2214c4a58e4f12f521860058b0d01da3ab433e83a308e611242c78861146e23040a28ad69a1f104c789486180162c340768ead0cfa0e8c23984490b1e343c1358a4b0cee1a34384857b1cb6096c31388609cb702d444d4d0f80162c340768ead0cfa0e8c4398a13082611245868d0e874703b472683a2996711242c786770dc21c246f486bb10b711cc262854d0bc2396c2ed467d8cfa002c5868ead01da254c239885b1b2e32cc4288e4f82e6104c66186a78d4e1a1c3134cb380162c3433e80ed1d5a254c239885b1b2e11242c784c50a9a319440285690516178438486931c163ba465985229b2f25e4658c54d100a3e5242dc4490b1e11bc13586770dc219446f48f7d02c605cc42d8e4f1dd1216e23984490b1e09ac33b87090af6096c42d49539b2e25c44c2854d1962254a6cbc58f04d608946cb84510cee194436a8f7d02e622942a685689b2f08944498abb1ad305cc2a6856904d63b3c36f4c6588e6112433b86e10e1237a435d85e11dd2148c1398c648cfb002c58685a31d5a03b46b48845128a25244a18413089211cc2a6867d021a365c34a86890c4d35a60058b0d01da3ab4779844908e619ec7808871082635a44fa4f0180162c340768ead1de611cc33d84490b1e153478086770dc21c246f489650bc13c06756800b161a3bcc2398efb8a9a20141b1c4c50ad207540ee83631d6919ee33d8a109de72874262854d177a3c74404467d84d239740e283b70cfa3ad2775c26b1eed393e0868269026e07140378e4e9da719dc3288f7c961b2c3429685330a5e26526a0c06f058a0c6c6a04ecf8cb23df2762c45119dd3aee2288ce68e371c6c75ac4c50a453ab608b85a31cfb0f2472ecec51a9d372e6e58f329c9f09ac24fc225093d39362288449157938562288449156d185e30b86ae9bb308946c28db98fb20a426b4c3a11d75356e2688eb89a830e5c1b34d0f946227dc50f8cf1859a0ee46714cb187423cac3f5456d9b5a15b2648c4c90b3e152c643c1a509f50786328863903c1320650c826b13012fde1c787f490630f6c4188f328d73184c329446d88da045c77d466d8d7219b418c4743863a0b3c0b787430d1604343618bf704d12f5637582e695472f545514bbd833e251258cc58f09b5137e41884de8adb2b2c50889790ada2262572cab712e228242b68892905722144fd8961150e15b62c780b486870e741a1408788e21382005c00b022e021c37a8d4f003220ac2df8265053a17a2043c00b022e09a46a7826512ee021c6f58f850691))) (q (ReplayFast.packedGroup 6 0x1b9c37286871c16363c73f8ae70b4e120c088848908e212141ca83911bea02ac1398263048a073c0cc8b868913217c168800b028a021c55b80d708ea1b9c34384db0a66382c3728d8f1cfe2b9c2d38483022203fc1d18489076e10ac202448985a2002c0a28087156e035c2fb8474890723fc72e42d181ae021c0058edd0906172c2e3844909ba0b441e08a190ffe22840758595083e12242d789d10dce1b947058d8f1cfe067457344dd810e002c1dd8e14890703b406b808700160eec24184db0a6634dc208841f112d136e4ba878d1301120e2418c8104d61e344ba4491938e1e344e84483941a1e3450c447593a2158c45044438896273a1dec5a70b160bc626882f08643355c01342d18786045c168408781da035c2ca808706422b141de88af083216bc3738687028a2b840b782cd14d10ef60438321131a14f456280d70b1e20644c68a2704d62b1478183bb19750c8606b8595010e0c8413b83bc877f112c44e43bd92e6106442643bb822e0f24168432181ae021c19085950b5e1b9c343827b0fa625ca190c0d703c21654043827b12fd07862ca811708c609941348273038a0782168c2651cba094430340d781da035a156c8291d190a361dc86e70dca1a4c6c78d11086509f60e28e0b1d6909ee297819f133509de262852f192508e62ca85f883c316bc37386e51c16363c5a38dfd063611c4221419d903e355c75c41459dba045c6a78269048a0512043c3a301da035c0438451082207843c6817d04b206744c288a513aa158c37386870a7a10442288595033e36942be83d683f728841358988833b0a24228841102fa1e342ca811d0a5e1e544cd85af0dce136c7058edf07760ef477182d1033e1da42f7819d0bd50786228841102fa1e340f08985143a14f4135879483c31144208817d0f1a165476e852f04be1e544cd85af0dce1b9426d8e0b1b1e03a41db8e7f177a1b242d5826b0b16260c2698d5a82fb165408b826504e616bc37386e50d0e363c1eb89db1bf9021e06b89a7010e05f412c81e115761fc43f98dad11322724239841f0ac61b9c37286ef0dd21a4c6c786ab1a2637f43ac8493092209cc13b827906ee030413286030c160434337864d08660efc190839f066e05c42ad41e1810e269c06b81fb083e07820fdc4c5134e1654649884883c316542d786e70dca1a4c7058d8f03f625c442d897a82fb021c4d3800b0ada021c4d380d70b2a002c0be81e10892339c504889302e6107c2d78be10de107864d381e1083e2124434889304d632cc44d41e18476269c2ca858d0b5e3c0c37386e50dde382c6c786ab1dc62b942398475055a37f424984910ab20a3409f80c104f61e44324417d82fa107c4248595033e3a3a0bec59503c205f42398edb0e5e361a0f0c5cb08923b142448a0882fb16345048ba51461021e06b811704ca09cc043815481af002c1d180d7159e2bfc0be8a3303c22bb412c88b90bc227820f0c0d70746002c57f817d0d4e28ca0becacf0b222c3c4cb853308a209ac33b86e10e121aec73f8b0b02fa2bb411c854d162105f608b83c90b4e39720a2c11704d2066401282650502118c0aa83c90906111477f817d0659035e13e83a301ae2c1c4c8814503c20e8c12c89df0b3a2644583811708c60994134827312ee067c584854d044619f426e85dc828b0e8c06b8b07132209f40a281e19e46227458441458746035c4c88a2b04d6259c08b826504d209cc0e2819f0442078414840d7874609f40a286a704b2035c49e88550bc2262206bc27d028a1a9c1d180d715ee279446185e18bc21a1431345e188e611446c78de912ca37d206bc3a304fa2654239845101ae043477486950d321a24387862710c63e1c46240d788e6217c4b3811d04ca09a46a782730c5a071412281990bc215242a6855513ce218c45f85a7170e254c0cf8e5d07f6035c63449e788e6189c3428d8f1bea279a4cac3a304fa05143538451132929661e584d11a61265657c889d8a9a0d8a353c11704ca09a46a7828104fe006414d89771cd639c20a2c27d08a20e8c4b3889d028a253442a841302e626544c484730d4e124a4eec3c90b15051622883a312ce163c4ca89dd14722bdc0a288c293bb11441d189670b1e27741358a4b0d322964774810d04ca09cc6844a5988a202d445449dd874628841d1896713ba1a2c35b89a9833e3bda4cac11704ca094473e49678a7a14bc4ce489d84fa0e8c303889d1312253449e84730af61c24343862710a922761d1827d0c0e22744d489e513b209ac65989e6913b11442c7889d147209d44ca489d8c0e163c4b38263038a296413a889c94b3131451084730ff228ea4eec62710e9259e303858f04e622724a9c45108e63ba47108df4913b11442ce889d04d6259c70c817308e622a244ec8751442189c2398df70d09181e08b83491bd6055213ec89d07462b2413e8abf0c0e09644e6460788e62b64262897d134e181c1398263038a2b6c3fcc54d1f0e383429146078b3a11cc224858f1c32254c56d427d913a0e8c3fc8ad912fa269c08b827d04ca09a44e6828104fe167414d8977033e39c41938adb0aba11c4303489d8746227456449db88e20edc751489d92fa28544d3858f13b62afc224889c93b7285456c897d134e163c08b826504d209cc0e289db0ca227747058453168e2a3418d83c91cdd) (q (ReplayFast.packedGroup 6 0x154c2fa86591b0a3df411481650cfd120e06b83bb090617aa145c28b1b25120e2ca8276877706a458680d700ef096c03b897d10aa105c4af407784b61224206825b0bf2156426a832704b6163c2a685e102c601dc1cb84910896160a03bc26b0b560c9c005825b0b1e11a4241856d096e01dc23884dd08fe136c08683ba8bc30894135858f052e194433b844b0ad915664fc841710e90c9e0058117064e09946f283ab050a1782193c11704ca156414183268bdf106442845eb8bd6105420c88468bd7254421088488b5f16bc20a841910fd16be5298421113115660058deb02f212da26fc2cd1b95136e1dc844b09b50eee1328d4f077609a226aca81082e23120d4c5eb0352097a258c5a70a15122656c88c3082e29fa23dc00b08d2179c2ea8181097e0d7472f4475880e374420043bf89aa0444095812f1d96347c1df443380121d821dfc08709050eee00c88268747026404b8286833b3b740ce41e199a233b428f8cf683bb131429040d781da077412c8b0d03c2002c0ee85e701ae11a42ea854708ea16541d183bb089612221ddc9850b6a1b9c359817d14bd0e8e00585e7030211a456b8979139236243728d8f0cbe0e5c25484bf08e20fac1f987e109c2162c568827309a60a9c13dce9904c507860f081dd04b2002c2f3818101ae09ec21983a30896137c1dc844b0b323b221d1c52f130e1c7c1eb8273096109ee12c852f0016179c13d897b126a362437685f50e5e15342388567072e12a213dc2590a5e0e8c1dd827b139616542da83d7077e266a1ddc4c50a5e270c2cc8c928747096413d889d139509ee2cc827a83c3078406b427d8896115c54a41dd961a035c0ee827c85a32af42268a8a84fb0b441d1844b077609f457a8433130d09f622585cb04fa26142da822508f50eee50e8a1f04fb15346c885b504e61b9c13e8262874715641d183bb130e0bb442943bb8ab2163c64443a387760e8c2da86e71dbe0b344ad43bb8b1e0eea26fc4df126d15662ac8a370866252a2acc5590b6a1b9c76f82cd13e9156644e894509bf1654244c3b91d910b461688ad7142225e4112826b0b6a11ee37386f10c721964148827304c607140fd42d1898a0b44219897112f61cbc2a685b5085e2faa219c59504f50f5e2a68c130b690efe0e98dfe85a3163c168897b12860eee2a68f030e3e0a2c6fd42d18b1e322416843a384d6163c5b842d1913a284a0fdc19f0d7d07760ea800a828b0b3c16840d7801611a40a28aa30ab207540ee81fb133a2bdc1dc83bb03aa0e8c06b41fb801605142ac81d5074607742ad800b03aa2a8c2c781fb0e8625bc503826b0c8a1ab44d441fb8b1e07ec54c86450d12253a0eec1450ab2002c551846912fa2b6454681dd0777179c43041dd942a09ac0ea8abf0b1e1a9456d41d588f205520a2c5af077605144b381d515b2267457b8b1708960efc1cb8a7f059a05bc0ee84de877f051457b83b90896002c2f3818108d212a425f847107d60fcc72e8a7f021a12220eac3bb04b205144b3800b06c60efc22583b908f6002c4b3814504b20efc1dc844b0b1e10cc1cb83d70d161a3435b86c30bea1be43088a810a9a15ac0ea8eb488670ee4225800b0bce060423484a9097e11c41f583f31cba043421986950d321a24387816f059a2a047c389ba877f2be44ec854d077e0e5c531861107ab1acc3f543bf8bce12a42388f8714c61c24359861086c725f455f89cd15b615341df839707aa0d8a1dfc54d098a179c25484710ff23e1c40287090d66350c77b43bb92ce0eec2fc83bf133a28e457b826b0896329c1668a7e877f17e41dd83be890712dc25f847f0b9e1fd46e243bf92ce0efc4c4844b077211ea1dfc9670b1e0efc1cb848304d6124422583b917be0b343b78a8089232be453182250a9a184478d856a890728842f789f8877f259c2c7800b08d212442d583bf04d615b422583b914962f7c323868d0d320b1431e8483021a39d418d899306cd15b62b68af88923163c1df849108960ee4525868d07ad12461358d6113b22be42ce8490877f28841df8a3a8bf3285456d897d0ada2b622fbc26b0b3a09d424845af84ba096c2d745ef889633c22f0cedd04ca353c134824d03323bfa2d7c00b0bc206a600585e30b46109c2e2846910be3b7425c84bf0a2e11fc26e83ad01fe16bc074858907963af400c8eff0352021a2f5c00b0bc305e4095834887ab0f542b345af8b16101c1ff84ff1cc115b62a6819f127111ee23d895e8ab7179c23488608ab3002c23485471dc913760888dea89b73e7437044918a9a089471343d58a9a20142178f8883bb0ee41ea868b0bea329c0ee856e89130b3439f843288f70b346714475822e099413f8281064f3b7400581171a9e379400c80ad064e11ec2ae43a38746112c2268a8c87472afc22b8a9885a30b34524417d859a328a06bcad914722ac41358cb8810f0eb41d580ac8017021c06b800b07462bfc57d898b0a663cfc57e40d7810e0e8c00580d7161e0b440be845101da2b2a168c41f116905f6076800b0746021c06b8b0f15960b4400583a3010e035c587817d15950b463c68ae881af03b416880870016035c0a28e1481af0b4412c82d1028a035c043800b0922122455b841108e912263c68473112e158c3728d8f1d1a2b3223ac00b010e035c16881450922136c2998ab708ea) (ReplayFast.packedGroup 6 0x36c0a6811a818f031c042c03901092c865908b2b16da06dc64e4b2b837606d45b54b21992e2da40dc8c94862714e42a78313091d2c6674d84ec96230e7c2b34b0f9a4633e40db8bf8961b2e742468b9893530b3c0e349299b7215a245cc4591d65054e036838d02a5183e2a283b08c0b0f044d441e584de14fc038845b03c917ee2a184ee8bdb0b1418d83be8a1f09d42f744839252116422a8ac88873151400543738a8a120a0d3c0db117102fe05f81a685e710e408d4201832a07da0d3c2010c0902e61b982ff05e501562878d56800f02e40838054800b08140a38043047e001430285ed0bf6001c0d34005800600143074b07887637521d4c3a30751136e2a18b648923124426d8f650842106c44a4355837633d20ecc3f507da162a0ebc3551ca1074e0eb81d903a62ffa0ebcbfb03ae318a582c0fd0b56101238bc26d0e2d2c06134815704c52bfe62f8f5b19492bf6135826d118d2bee18382ff17a12bb61e08d308ffb18f40f147d5873e125a033c54108d60b6c03347d18ffa1f5422487d08ffb113422987fc95cb15146d54adb8a72314a56ccad915b62cdc0e98b3a95b7075c0ec8b808e2f115438b4ad996722dfc0ef8ba295af15045f44ad18a9a217a274c54109d12b3622d86769597168c2f4407980f215140fb81f9039603546a880269563282c22a88dc9253244c228892895431154228890c86d70dbc1b582c506363a1a54fca9f095b072c131436587860b541a584ad06c92a7e013811904c90a7e08b8137053e0992531c1f7149b03240424a4b84de115433b4a39859e212251bc5350ad10d4e1a980cb07060ec2519c181097128c617d8408945716a412b4a078b3e321a43ac21d10e9279e1ce8ef093cb067c64249e184323d324efcedf1d51276e0e582688c53004c31449cd843209347a649cb846227262a18c58938f0e742b749a988d60b6c1f444898912009a4d3c1591bd50526230843e828705240a181b9036e33620a1cccf03763402023c0410086011c5ac413b828604ec5a6499b88ba11a408d4997867a07644b5499588ca108c4c9c03d07d1148e2a6852284370e5410d49918a8213c24c6c35300723bb2382c52d131a1b0c2908dc70ae61c124c6c70d0c8e15c42ee40d3896a034c25c498b8b22116433b487990f215ba4bbc977020e040463c497793162d4a472c34f11c922664bb81071131262e0818bb692ef2e240818b4e832f06cc0d78255032d00be015802f171925d6216811a92df17541ae80d50761259e29c853512ad248e04b80a9076123961c18e90907f390c131480580c601846024719924620fc0b988e48c2b178c25f4213899614442754195832a084c0d644458a9e1c64113870d0c2a1c42220c5e310090b062c48441088a0b047c1468f8d1e0f724b2c26d179d254e1ce82cb0ace3c6c0e3464b82960dd4325494f8d821c3243ac6c310e919362a6864d054e08746fd47ed8fda148249cc545046122e6097811a9167065c0d8489d80d6084c056429f853e175244cc10118cd13de22984f6912f0c0c6af4879964216c243ac84d038a07ca3eec4c30a6a1c24385870d0d661ad42fa87dc90bf088c29c8dfa90b706ec0da8ba08f6700243d948058b4620121dfc081077d077629781dc909b14bc75a44a98bce12a2424c52f1e6520a62a08ecc8c13114c304421788ba085a413c5430eb10da60128ea486cf0da42e98366904708b411580ac90331134322480f807a375c0784805884e17123ffc2271b5d1fe601e82e48feb14ac2ea47f19046294c20d8ac48fd711cc6fa406780ce01b41b647e1855e2fca07dc0fb0f2b101c1c884048f23133416c84e88edf13c427584cd05c91da67b8845108ae28fa3acc4cf09d51d0e1fa82ba8e7f009c08982648e0716ac54f46f999ea2fcc0db8d208d9309940a88348842f11e410b46bf8b4e1d2a353c06900d609a2352c6a51592114c54646a588a2115c550460b80da182a346c68d1a4a30f40ec8cd68d1b1a340e981df18651a3661181d719a11a2e22884968d0b03440c6467d87923ce2316c0ab0c5919361398d928c9309441324639814e383a316c09b045d189e6f4860c8c170acc01345f9834a2b0a2f7c26b1e31178610c81ae87230e4417e4583861a070a1b2c32906c90eee5da8d2f060634d208ac46307a204541dd8f8308890eee23183bb08820cb408a8dcc8adb13ac26684cf0ab3038c01344dd81520bf21fcc3f907de162a26dc4db10f2107c52644db8832104443d44d588a60e6c24b44919e8222cc4078ac8891316ac3a540e581ca009a241c0811e1911ee2348ee4877f11bc73443bb88c610fa193c39d064d0d8e5958ef0864f14dc77841a990521d620cec27f0e05035e2348e7880ef01dc12c80d700ee06740058469081a179c0c084b9035212fa114c54d1bb906a6238800b03020eb42f380bb054e3adc131419d81ae103403b847b033a0974244419d801611a406b840d00ee179c0c084b903aa12fc5868471072e11ec12e83631602135203bc0d7081a06a403b83271dba002c23483c10b563cec07583e91cba3da40ce82d5077d05962ca8ce480ef2c3406b81a9090605944bc85ef00ed059606b81a909062c341dd800b090e0cd4206816508320c9c2c78871114a09ac76a416595ae2844112826b0fe21fcc44c84211c4a37ec37686f10aa2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f02051c0a3012a08cc026804905cb14740a1422f84b200620c6c4711465006e052801b0a8a0cb2084c1a503f90286050810880970134024804b02022c32025c04d009631cc2468c6e821301340258049164225dc57d889881430064025804905420a646388bf116ba08fc5e04019992600642e187cb192600642e180a1021209cc20680090f1216d43788659031a322414a418d8f12324c00c85c301420424139840d0b6a1bc432c85ef08661e2439681690146025411b80a1192600642e1801b001e147434e84cb01da321c17285fa8143324c371801880632c844bb8107020622640da8b5080331cb400480a1012a012400c818d1eba00c45bb8c71036e3262018c7b30e5a0c1420f85a30f9500667ac80190e5a00243c480a1012a013c024801b001e08bc62d8c63030a11a43e382271766092c09984a5094e2cec5da85d515ca00c42a182e71761318e024822f0e5a00243c4804b0f8e089c4bb8b6c98b7012411780090f1232245db422f80121e246448c6280331cb43c480a3012a012c024822f086608844bb801916da316c0828ca880331e242198221012a028c11780a1009200640c2813318c6073c56c4c638e5a0134631810519ae06dc67f4c63809a012c63181b718d5325e64d8c9596f606dc6524c93809a01240518095046e050a644c2270f8d2bee026804915f5321e040854503f132062a1847a93bf14ec4ef47d796361f3638685f51f291eb63eb87cd0f5931e623284b498ef14b42a5856682130134025810895f706d444bc1bb1735015e02b8bed112e35b202bc05715f62f7263acc910d4615a219fc33f0acd31a629b8f168eb31d640d8437d86ee0e041be8d7498cf0ba4172854118b1303602f806518191c162a6870498372cdc65f4bd38442089c4cf4b6380c6017c0328c2e816f02dc0608c1a89131c0c2444b4b8b160f461e883cf004d148613a826d0de513d66638cbd09ea32921b0ce3f01562f4a0a7c45d0bc60f242d18479029e10121a1c5e3084e12d201dc361007504f629b82cb068504ee09d8b63027a2d2a19fc33f066e1482341c6831b85010e021804518e931961e48404985b0f0c1e880f097a703541d94b0580c6017c6164ab1810215145c14a3f8a6e1b822efc59b08e6177a503c4250c0915be1cf856e8993132450348e189022c12341c391177d053e25c814f11c10dc613a868286730ce41b84a3d87820d2a1b8c3710da1238606981850971230622a8bd2916f2ac422c845111c12216560852f1589103e2078a85147a1074442440f881e28fc2098876881f103c20b8888915f22bc45b852f118122be29a852d116921c64388a27124a05a44574843916221cc0b6884298c323640b988ee98a70e442034a8f87420e745474bcb8a723e42463c53b17950dfe2cd88c685eb0dfc17a45238a5a148a08ac021022901de26b80769467179c5194b2b8a8a37b20f4c1e91c0d0e3e1c78e3a913b013444e445f88be3a5a063c133018d26560958b2a900b017c40243698782265200fc01f06d11c6e297871a987b09ac6ec411580220452611c5390cbd19a629c8668983b114c74f4b75890e3aea179c4cd1c4504c60ac80db02620bca245c1030915239e10c81b290e321c40b5817311cd21c65ba887093bf114c167841113bd1cc620f87311c011f5622987d49827109407f4bff8b4610942e24bfb95ca002a1adc35b1ca115962b28296939b05b44e64b118a6e2c425f5c1730826330a5f4c1ab03352f9623280fe8af715ec1138eef0e192f8660985b0979f11a46f34bcb88ae327a2eec5dd1bb615aa45cc591117128ce2348a32975f130c503464584de14e432247ff84da1ffa58bc26d0c89211e423834a939b15ec7af8964931f034c1d884b487af14b41eb48e591ca2c542aa8b1691cb15342a78b129177153c45d438987120eca463c4c91e3d079e137807108b6367c0f3431384460c4a24ec58f0b22293a1eac5350a9a0f5442441df931e159a0e9c1df03a62ff2159c3c31dfa108c23c82171cce265406d824b0566239420184b71cb2127468c8346908f12d46d984b88ecb101c06c8474875306540d9821904c50576423815d04ba24fa0aec25b12ba0a2479b8231044e0574206824112620a241d4827519f62ebc0db8cd2875338c44bb83a9164109060ca826304d208640ab828682bb05744a8895d1e6e0a2411882270b461d942e18bb719ae06dc67f819504c609a471889cd12ee0f241208ca88ecb168c220814312aa06540b9845104c609cc4e68295076e3d1a0aec42502ba174c2e780e701de1d943b085a3078237e41de85c509ce145a0aec3c112ba211c07688c702ba097449f823102d2089c6558679031105760ae80e701de1d943b0851705e236ea0aec0e701de1d943b08e9b09d613bc16c83e1004e16e474540ff87820fa401e82e700460adc1588401080e057479d80fe9793115446546c58a9a1b125decd3b19d606d468b4ba3836e34323aac75514aa0b2c54544df8a5e137a5d0cbcb06722f220efc06f03a631840ef8c76973b004c01080f0804b00840128f7915ae0ba25ccc0e901c60bc25c0c03d0e012dfe70b884896e30dbc230833306cd2dae2a6884c96d300e409b4831859e20c25abc0dd16ad2d6623f84b716a70e142044321903e0c825a7ce9b0bf52d3606d811a966f307419e8cb69657) (q (ReplayFast.packedGroup 6 0x291408b8506805b03b401640b1873e290a016ce250dce0bb4145802d0f922954058840d102628cc0c6848108fe09cc3228822816329542e585c91c163b7c1628755077e1514040831b14fa31b45a3402d9c4a1b9c176828b0496124414582ed1c4a1b9c12582890a2613cc28e85cb023a074421580e904e2016433385ff0cc219cc5f9802d066a02040588c56805b0b8c1d78d631af602e40168d71174e35dc15582a9066e2cc416946078a9a2c42289c513063e080c2158d7e8497172c2e4859508d206042f3864d0496208c10e8879072e12fc2068a531dbe0b142f88cd4849717240c085e70c9a3c14139828104fe13840c68471081a12a40438a5304962912291c9b90eea1de44758a371b2606a41c0c56703fe030c32542ed9c4a148c3738a7307020bb45278607131623c2303ca4f0dca363c539859510fa29c420c83451cee1f02291ce2514e617243038a4f05db1b946c786e71c1616541768a6f14e20d141398263038a148c2608aec8c0f172c71286e51b1e1b9c7058a730b2a29c41a2827304c60714291857d10fa106476442ed8dca363c3738e0b1cfe29c2145c28b0b320bb44f889f71c4a1b9c705860704e6098c0e28b6b13e918d65dc83bc85db0a2c17686351c4a1bc432c877b11ee25940b488808ef73894378865904ea364c374858d0a6a15343bd85cb0f951dee58b88f48c0f38943728d8f094b0d144fa42ed8c0e03b43bd828b0b320bb44f689eb0b662192176ce25094a298452a82ed110112963728d8f04ea16641a28a5f0b3209d43728d8f068a16f437886590dce1a1c3f587cb0b9609ac4ad8a6914a629dc23483b907b633542d384a48ef70a2c4f8863584ea0d9653987e51b250a2e4dc89b3134214d414587d9134223441368e251e161bb422387010c6a116c2fa80ef13560d9449888eb17950d963bd88eb0a8a36fc6c9836504e61a723ecc8d104da26e429a87d913590a2e076860705151ece08b86a9009e057c1a4428b937226cc29a87b30b2a2684475828b17c123ae2a689b6908f0f042328846918f108c51e48478846211a44cc467097d21d6040846f026d20fe2f48daa9047179c70d47e58a9a29c23d9c7b31e151f6622c8f0a8f97089c4a447c78a9a07ba3e0c6e70d0e293c3e98a5a831b063427047b7868a29c23d9c9ad089626ba219c43312ce29ca3d8c4930f5b0e0453947a998f62f040808cac8d231a4421b41d383a6041456c46b18d621aec426478987820ef23bbc5d303f11d9e47c8837083e23ba3b0ca7516fa2992380c8d108aa26c231ac8d1089e26ba1c0c4930a5a29c205fc0bf0702290200cc0190fca0cdc1a08b40885f3bb425f4305843a321a0abc4dd0c5d05462178634813b027405380a902ae0544182870106be3be2044c0c9011100260048b4a89130024244473f80122c62396c009169d054e0048152804b0024012471380122d5a380c0091e890bc600482f0877b00241de46e380122e62190c00906411a860048e108d3b002454f468180123a6a03cc00900f119a600487668ccb002441f46458012208a307c0090e7d15b6004856c8c170024305419d80120672072c00901c9021e004808685ef002417b45fd80122b5a2b1c0091e5915660048e42803f002400f44f780123a52253c0091c9102b600480ac804f002401343c780120f1a0c2c849058a061214bc26d02d20a5a252c0e90e020efc7a48ab0856b2a0452480a5056a29b2249c52f0a6a29f2246cafd11b209bc49f44338a7a14d44ae43d99b7e01da1e8c2cf11d50e0629d852f14890c1600480a912463d1217ac17310f9092e2e582cf049615dc2bc8cdf07bd0b9e5ef85791db50afe2a2873a838f115c16789df0aee15e466f81c6856b0e7c6ae424b918e3aa20b3c41902cd08be2a2808103ed07be2fa853510ea15a20c2c5f1077e321c06a8b8e82cf231c76c414d81960ec205fc5370a7629ca045c039011502ee28d84ea814b295c0a28a74809f03a402740a3859e27aa050c0750fb22f2a04ac0df1e5d020e0e5846f0102020c15a82bf1cd1020e00480dd004d013e0048ee11d46072c1e8404d829a04ac0c2404b85aa380a024c00901d2156201fc0d10d4100665d08b3c8013006412e80088037150472b400f88e202ea004c7cb00321cb4004822f0eee166400786810832362437386e90d0e00fc3d985e70f8e006c34e84690baa0b9c2a285430f821eb467287b6803700642f384190b1a1f4c22c87b11cce117432285d500361d8201fc72d001e1a0420c8009045e1ddc24384510856362437786ab049611c424981630141003e396800903de1ecc01f843305ce029404a800f0f8e0ecc05186690f5211ac16d836f01da020a01fc72d001208bc3bb81ef0f66158c37786ab083e1c4c0528095009a1f1c1d9803f0f520b6c2f8869d1c0211c42fe8828807f158c37786ab0dda17d420f8009009e012401f84f7162214dc1cf87d508e20e041ec8167009602fc0dc81a50cca0bd45eb404d801207bc18287b3014a02543e383b30a3a0064026804902863d54151839f1b061ea2182c7b300123d442a285430f5214743e3839f1ea907be004822f0eee166400c80a5012a013402485e708ca17541738ea70a8a006c30787b70a3a1f043d48ce502863d540f783370682313a173c52b001208bc3bb859908661f1c1118be10a9a) (ReplayFast.packedGroup 6 0x1356464844f12c510c654389fd089e236a20dc8dd089e28220eec6b31c16212421881dc876b106c26a83b51b15204e409845108b2249205cc6b30d0e02e426c41498792052251bc459146d0ace15988c6842f117410b8e6708f204645d384b91caa10223bac2171cce11e43ba40a38596028a543c45b089a237a3f8c7f11c2a112c56e47d19dfa1f4251bc44b11bd28ce2a68c689447072c4efc26916022d324d4c54116ca26424c5c85f110125de4bc85b313090f5e11383d692cf146c4a9c4cb15d924d640d8e810eb524860b485fc807f321c01f822e91d316b412f437f834a0dfa455c19504c5182e2f8860b06e520a649a87d3126d209e1d08c768f230e8454d469f9e12150c2b64671903209cc3548abc8c9709b413588ca8adb03a42b642ab839619c2033c82900ce0aaa2fec8e902e6249a210c0e701de131a208cf090a861e44413827087b31084455869f144505ee22e817a8553132c154402d8b5a00b2027cf15009d071e20881c6829f11bc1ec401d884e053a009c01d002511f623e85fc85db0bb432541158bce2f3a011c023022911f6266847c91c701846064831833a199203cc09300f11fb62d18c128e5b14ec41840258a5a1fb2009c01300491a7629d8952898f3c24396426784ce1a72163c2c7098e1362210c8e3107a05cc49044158842106420a8864884321a421089ea9297250c13788dc929310ac6e148ff802a238603f803d17050bae01e82ea91af03bc5ea48d38b161bac1f087f8915b0f041b480e70779217e20a84211135205672583c90779204e5628455121d0bde35382f68fdf1fbc22c844b11a91fbe4e1844f11a51dbe65d87ee85f3008c17c876e888733bc22884428fe3385456047ef9b5a2b123f2c7e51236113448147e5889e116c54a47699af21da422d8a9c8fb3060423480db026d1ce62e587388fab24441368a128f9704bc0f847c991fe162a3e2c6e303251dd606f8774877f112c1df47c190663b8c412463585e20a2a2ffc63508b617fa3c6c78d121e115c481478d88b2116c54445238a461e323d3c7a71222115456347a788a21164493478d9516116c488431f84c62c04143429f863e0a7c486477b8232353a3bcc023002a03c23bacba708111dbe1e584748a27144c4e2845511a50c7e22c8457120105ee0bd831e8503029c0e7828104c51da66bc89248e63280422d88e284972a841258ac08e071aec73f46ef88b634e2339c479108d199e2a28d828cc31984482844d1239198622d844f152d192e24088468c6b245c22689008bff113c54845338bfe29f4299895c8bff14b429c895a8a47116422b89048a27116446b450785e2142a274c54309e112c65ba8ce7089625fa23ec2d709d1107e3a580f087b7009c340870287a714e429b8968878f281429f894a877f115c54b438987f612e2170c54303f10aae26682aa8507132c1708282866f12f41c4431f88fa12ea17ac0db04c90bb61e0842311c10b4e278803d0edd03ee2d580fa855b1c640b4816d11590aae267827085531334341418b813602a40c542a587fe0e4214fc45b150d0a2e1e1858a85070f1c40a40ad85060a14056401f802a007a138c0ef04e109e617a8a6483cf14fc0f3427181ce009a125caa108b224820dec26d1315064e3898d3082a30f2c1de402d805a0bb42ca8151031b257413b8a7c82a3389437686c1005a10cc1768595018a26dc4ad851d10be088c0a8819f0a9206f46d281a3098212c2062c6e51b1e1b9c7058b6b0fde0d1205fc0db01e101665f986f906aa38ac6a2402d85da0a2c2c68e250dce00b402c88f70926063405f85450189063671286e705da016453e859519ca0b14249802d11ee1f2437786ab0dca363c705828b0b9639fc4408a790326151472b8a6b083e1cc40b5847108e6125c530839708c22ee41e4818c83271f243aa80ef01ce1e22062c6771316115452a819314d502fe05f8acd148d01660168e250dca363c37685f50dce382c35981d105da0a2c144858d0a6a148c02c8677018a15143e388f5131611545298a690327179c6c140c5818a291422d88f480b30a2c14482ed1c4a1bb42fa85350a4600b436086e70b9601642a287c711ea1f1472b8a6902a2064c23580ef10fe1cc4238847314be0f0c31a41938a8a395c29a8a530fe23b7c16285451cae29a4529878d14be2cac1e481930fe229a4215887f0e6205ac14e82a50bb232b20c9c4610f8a15140d4856708e20e5c5dc818d86de01fc1de4151863e2ebc53b40598b960a2c14482ed1c4a1bb42fa85350a4600b437786ab0dca363c3738e0b0d66074406288f5148a054402c8a6910fe107c0b587d4818b14d42ca854d055a33946428b6b068a077451b856706ea064c13c80c3066e1e9c06240598516119473c85e701de147402c818d04c609cc2708471108d06360f58185832a050a0a8c6e70d0e1acc5228a5319aa26a405cc57d07b500b671286e70d660bb42ca828b0b1a00b405c815114d6124c53e8677030a114c52341518bce29f40768ce515ca1d5205cc02d1c4a1bb42fa86e71c161acc176828b0b1a14d433b8447017206341e9815114d2092c224854501020a7c52f41518a6a16542a682ad19ca32142b381dd00660542125ca6908a629120c6c769030a29a42288a52817314d40c085e70c9a02e40768a528173111c225845714be))) (q (ReplayFast.packedGroup 6 0xcac5a384f300ae036c28283bd00522c3c104837d000a2b34029805100be1b440bb8c1a800b2e7c5bd8bed018200120f3cb2b005a098c1328a49137602140ca80df06822bfc5a38101047d02260c182990176026c185821d04ba09640f3805707ea0fb41fb820d01120eb41a383e3173a3914108839887c7060c151809b07c621821d6c30b0176096412e8183043a0a8c14c809b03ce015c35383f507da0834044831108560a841f884bb08ba0cac5ce83f70a0a0e6674c8600841b08347a641e7805a29d447c8a4912be163c0f3431181ce03bc1de430b8306026c14c83ab075e0e640f2c1eb04c5026e188830b03ca02ec0c186a704b2055c2728543101e254c16c8477040609c40cd820b0466026c17e81350e522c3a0abc4eb18b2055a185c1e50176096418543ab953a060a185c4ed1efe055a0f2c0bb03060a6415182a10d4e097412c830b05c618a41f38b1104e2175415883ab097e04d413181c503d61be401681e50ec2067c4af43ab92de0eba185c0bb03060a6415182a104ba0964188830b04ca036c1c88b2b005a21ec53688f902d633021c8c4bf096e12044cd431183060a6412c80d51d560c3613182650416037c2538408817706cc353825d12ce2e74186801b085602ea186c1b304ba060c4b3880f173a0a6426d827a85db13fc0ec42df8b4e374c3b2419d875a0eac0ce42b5826a1bfc18542af96962d82154c2af0fc10a9e265819284330ebc0c341b384ba14720c3c2e30569061618683071a55060e0c38185003606140d9818704b2060c2118b9d101e3dfc5ab4183830a06cc0c385e70d4e097412c82190306396406382a905c213b416f880f18f20b6445684710722080c09a872903522cf210cc187030a06cc2f386a7054e38c415484ed101e0f0445682188503222442a41b3830a09740c381b30a36132c2d38423173a203c26d858b07920a0214ec8630537167448841b3830e09640c281b3173a097440784db0eea0a0210bc5eb12bd06ce28f88c6830b097428e8259030a061c0d98423173a097428e85e704b22cfa0d9c18704ba179c0d98259042e2e743bc829d0536396442883c908f2100c733429d8a3a179c59f42179cae119c2f382590ce60bb44638b4d06ba3b4425f41b3830e06cc2118b9d04ba14742f38259167e097428e8259030b06147a541b384ba061c2f3825903662e7410b829c86172cc4188830f06162fb2188cbd10622357a16fcdbd16a60ec210bc29b0bce096410b8850853b147459f41b384ba061c353825901ce0da4463878916b9065e2f58196835b2f4467081bb1a65065e4be841710a9061e353825d032e061c033842b173a02ee2a089a905ae0b7c01380d905521afc05d41578b12161426682a902ae1d920c3c18704ba147414e82591155061e12e8259030e10ac0d641878d4e097412c80e701de0fa40c381b287d303bc07383c10d4e097455082a6832f1a9c12e825916ee26fc0c38197085638e407380ef07d22d443c4851a87d3039c0d9419796ee096412e81ad16ee26fc0c386a70782039c0778b7d0d020fa45ba83bd032e2e0e273814296eb2ddc4df83c1030e09645be80e70d4e03bc34083e907ce09745ba43e987d2174c2774b7d81de039c353825d04b206ce3c485190366050a5bbc6a704ba09642e785d1053a2dd471c8b65115722ac0a14b75875e2dd4248880f16ca13c415acb3105692dd61e080e701de0fa41de851b16ba1a042754b5d8a3618a45ab4aa1877a147410c49bf84ba2a8421580ef01ce0f0415386a7137d2d1665b8bd10202320a550c25d04b22a840d6c491173a06b444b4aa181de039c1e082a70d4e09744dfc3bd0a3608660a18219032d02760af809c932f03b417142b5805a0ebc15a487b950229241cf8a6c835b2c440c381ac8c032d1c54d823f003218044df4851854e265413242819a9e0a045a6435586aa2fca28fc25d1541078634681e1179a2ea428f8be3168a265c5c441e19cda014c0dd81e110a121de4408877073e21ea5abc1b102852d46077873e95372a6c5a7cba319c1079e0cf81e69697322c1868c82968f336c68281b7178508fe5b0823f173d2d0e1e28270967f2c440a1471f90fe1c7c4404b3d94fe257c52488f91502088c038854d187d22c64dd89b912622b444db488990a21c7c42941e5805a257c53a8a4911f2163c0f2439b873622c41ce88889663358c5f9830d1af51e7e6bf87298f3e1ca21cdc39b0742223a161c58705852cae01688828683322c641834118012c666628bf302023232588ce2b0c320a9a44bc8971ed62e240dc8cd6912f33fc44b8ccc961b00f420f42e9807a1de41744afd807a0ba20bbc0b302ed061e04c80a7030d002635380088a8f0e64043854695f72cf45a182ff167d147e5d48bf50a3e2f8a56bcbb105fe2eca566cc55061a311a300cbe7175a147c5fc42af855e1802559c40d061e0c2473681bb19b925be2f382a112de2ac61c384b89543119428e84e71cf12a7e4728b0e953b03547324a9b861a33ca543c1b71a39258e1838d7c922315340ef46b788b20b345e386108d17086c70484b68c8f1164225891e8c2f0e6c55944df8b1e137a2bec3a102d6014c3458617021513662c886470d6e0b3426c857d17bd0efe55e844f12210b461df82d091b71a0479d48c988a6113422d891489ab135422d844d1199) (q (ReplayFast.packedGroup 6 0x9642d68f3705010a6e76b8f80853309ec07780e70d4e236a140c23104ff146c0a1427b8b5a08fe002825e847b13fc5df42339e720fec5c3422d8dd60baa115c8a9063a224210cc0170e6e2e5a10bc26d1181082e5e98a3b17a6082a108c6b1190908366a781831b19082e111894c840b146c2084201927614fc4e041f183e2247c226890683e3116c2278a9883cf03bc3c441858776061456b41e5810e37120f0c21d175502de1ce8790814b02dc0524187973a061a0eec69f0015075e1cd887683a70b6413841bf807203c20d9c4c11d3906c616482cd1201068e1cb81dc83430efc22c844b1239065e0cb8459089e25c20cec39f0e2d065e465844b1199064e506841910d906467268ae308962b1a0c5c347054a117a0c3cd4f169a060e05381cf160102160f8812f0109056e06f834902b60992098c9a702620d220c0c181020e040c5aa418196de041462e4101820231f20bdc39d187905de5a288c30a9a23120b0cb43009609c20afc8ed07a223c20abc18b102105461b78147971e0db20a2c0ab16f104e61e58c44826b1e043d2411589a20b0c28440f58a6e14d452040bb94c607ca05bc0b701762b3a06bc647157e113c48940cb946e106a05dc2c9059a2a9a05bc2cb059a2a3204ecd8110f50226325894a80b3037c37e8264808f0ab4437403b86f21164225883a800b3cdc002402b8576101a00dc42317c900366b9896317f1001600286a704ba0964006802b0bce03b400d8d9d0a3a016401d8e450112011c25483f107e62e0402b4059805a053c53a40478bce060423784bf09720354240883080771a9c002800d0056395c41185e7013a00ec12e801b0a3a367412c804709520fac1f989e10285011e01d827f0a8d00ee2f3818108de067425f402b8056003400286f50546321c005402b801a001401582a317f500ae12e80050a3a03b421584911a8a14741aa400d800a00341518299005600ec0768f79008e11a4753827a808f0974353800500760ebc07180ed01d238e43fc849102a2146c15a82030f3d00ee12e86a7000a00340158047153a00ec08a84a907d60fcc07180e900a31a042c5404789b61a7a01dc00b000900ae002800d0056035c14c81e50ab500ae00280ed04ba096421584910a3a0862006c00504b200ac006803b01da208c06b8f790c322e0a01dc00d00560014353825d04b203b4215849101da3de46eb80e90d02064c0d88896801b001401580ed09ae1a9c12e80e301d21cfc34084c709de146c2e785d3054e0ef40a888150662002c006811507d612a2006c005104638c413981810322038c074825d0a3620546b58259072e3bb409b827f04c238240cd8b630346140c01d840d001a22c4028871f0b32011c4bb864d12b9014653f829b1501011e38f8c230b322954019c5b314c100360238d6b00a20a0400685b5133e24f414d899c801b014c37386ed0dca1a1c319866b0c8220a40df83170632090c07a8033001a0682028cad900a60144462829d1185014632f888f11360b442ca82c90e720b9a01dcd6b097211c4028803b042e074c44088831e7e21fa028c1e1032e2acc56c403b8d1a25744af872f12b500ae0028997000a097412c802b01da10ac0c084690bce208c01d84bb07d60fcc4f082e48077248c12e8005005603b4215851d10461a9c13f85470bce00140c0800504b22cfc0e587cb04d100ae002825d04b203b40158115092206cc0c3402b800a03b4353825d075e060423485e7104612e40af83870a3a00ac15483fb0762032c3ec80e9077a0ffc730402b800a060412e8259165600b453a8a570c5e05145a240058306097412c80bb000a014402c8139005637842a0801b0856055a015c02b00a2097471c842305d100ae0c1800500a204e402c80bb05320a8c150825d04b2226409a81d10a8a08b46df8d83007612441008d7b198a35345f98c571a4235dc05b813f008200ac1028338826b060c002805100b202ec3538259026904e61ab81d6826b00f417480e705aa1e24722847705fa04d4060c7290137080c587405986ba0d6a028c0050176264400280bb03060a64151825d04b201446ce85451b0610ac248826303960162028c18305460a6405d80510136001415086a704ba09646aa83670182015c1318265032a082c06d8139173a3a6209cc0ef1c7a00b43c48a9e81830d9c1f683f707e20d1c0ec83111292119c25d409b83061a9c044c0d51c8a0222028c18304b2014471b862e80a3060c6aa800500a20a6415182a101360d9c13280db07220d1c15c823d0716169c63283328137060c0028051070a035435380898466029c418405185320a8c1508259061a098c13280df01b610241c8823d03d20d9a002c09b000a0f944074005800a02ec27480bb000a026c0c182a305421a9c12e825909da3dfc27883ab099e133472284770ba609c417e842b00ae12ec39487bd161d001604d800507ca0b8a002c183011208b4042830b0176096412e818305420a64044822d03ce015c002809b04560fb41fa8f4d00ae0d1c1fb8043055e0fd40e882bb07262d1c587814704122a6c5c68b7b17da2d245e88be70066030419c400584b2060c044809b061602ec12e82a1053208b40f3808500ae0fdc1f8829905421a9c17d864502c204e412e825904560fb41fa8f4d00860abc0e882a305120c44215848702f6) (ReplayFast.packedGroup 6 0x144fb89b904ea22041cc8543009a0414681838719fd013610e804d172606ec664404d8746056c0268030820b087c7198105105a2e4a082c105020e090c6f98294843f07cc67d8b91042a041410f8c6a873327dc4ae8231044217bc44b8b910ca6041432182428183096c4dc859d000a27dc13a85a31102171479b8bff0882103452a8a6b02e6114433d847314c20f241cc88b301810e66265858a872b1b547ca43918a7a20221c6c5a90506398a1c3c3a30e0d08062c38200870b08844c340838e32020c0b58a2486fb17f40b5892114510de65fb8e468207040c0828b7a86db13146cc86950d5a0f7a1afcf1b13c90d762c88bee86b7118408b8ea304d2157409b8b6900d626321aac355108a089c110885286af0d5c113822312850d5e4bd82211425013602686c886ab088c1108872830306043d440318062225a1a3c35f097d0d0622e8131096e265436440ab81563902107c685014e38b2066c5e31b39016e131820f063d00d601a80cd00b50cfe2a08d9a867731840b5816913dd02461ca80908673072c156432b871a121218cced70bc2098a18bc543199502de05b839f148108e611c83c68623108c302430d965a3bc2175c5390a9e0baa185c53905d73b9c40442e78a9e3772165c47314b5007e00f82708587080c4728d46854b116c4f342a187aa17b4012429f8a9a08420d1c1a312e611644674147828e0eba145c7c70e190276248842b014a0b8c04e83af1ab90a067a4833084ef012c07580e483cf2dfc1a241e18a6a136204ec09d1612185c54041b19d9602ea0d1c4511791059e78781668327151400d4171859a0b2c4fd41679412112450541658a9a0d1448881a30e11057e0cf8da08187030c33f412982521124227892682532b8c22a891c8037001407d801b02522804480826d1c4a1bc432c888b02d233f4552412982ca04a40af80fb0036059c0738f0b04da1a9c4968e2503ce1b9c3728ad31255059e2ff82b31a35057e0948165003603ec14f8f0b1c4a09b4373890d107a1a1c20c83dd0362057a094c165003603ec2e4852b0b8e14c4551892d1c4a1b9c37888b50c3a19640b4829703c204a20b2c01b000a03ec3ce8165078223a451785311c4a1b9c3728e0b1b1e039c0778e7f064228b20b2c00501f6006c3988a0d032616d4373868707ba0b244f8401b803609dc002816504da0b9a0b2c5950616389200dc00504f609dc2d6816502ce1a9c07380ef07820c842d585c901f6006c28c818911ae0a041658171010632da140c27b0b56001413b85ad02ca059c07d86a701ce03bc1e0832111ae09b400d82810312146479b829b106e1d9c47788f302e6050c3678a4d166d0a0643888f5076a24920b3c27702ca09b400281670502165471280c50fa9059e487816710810a0616782a30af233920b2c27b04ee16b42e4800501f63cdc140818905160f0407380ef0d4e0c8414d85190542059416588d913e627bc432816b192a165a150c9f510e20ed4513428b800a09dc0c485cb0b9203ec2d680a305c610542158bc5196a21a4505816b11b90a0613d85ab01f6006c13b85cb0b9200140518415178a16546728a108367231c0d98f3a84ef0bac07780e70d4e0a0413d82a1000a16547128f0b04ee0c2c15285a905e20c841458a2316850a9616186f10cb21b946c786e71c160c3406282a4861b2234557816919f90c2e50180c514090b0e161890284ef38943728d8f0dce382c3598595061616a4178828b0fca09dc26a430b861625ac73f8968861727942478aa885d70a042ca8e251e160bac3c642e79206165471282c3818a2412150c30b04f614ec15082c30fa223242ca8e2507861b9c705876919ca039c077833b06422f6437742a186160b0c29d8e250dce1bb470585f505661f9417384c505421982185c2c30f1a165471282eb818a148a173c1650fc90b0e29d8f0a855f144426d42ad89a62fa2025c3c500950a36225828c85531a9c3d942a7889e1a4203cc46b00f1020e14482ac80d701ac04142a388ae1cb2150c54d067d003e027800f0d510a0607d83a484fb153c63442398a7214dc4a04219956212fa106c53f152d08262aa8870802f005c10c8b84840306ac12b413f8a5a27fa05ec209008202f409f833882df080429c85371265033606681f8826b169c33440fb800a083405f85ad11d203a478482990bf6038c34f80ed0a3616a41908e63010608ba05fc20d0a8616b45b980050b5a0b14106803d11d20a043bc80f1017e09f406e8265099609cc09a840d01f504d62da86e70d0e08e46c98471026a05bc1ee844708b22ee448e854f12310a06784820503a60f846ab427d807a02fc3248b0c841b083407685ad0d4e0a6414084ef0a561504002825f054200142da86e70de21a1c32c82a70546115c13e8a0505a225b473b85ee84fb115c005827d12820f5c4b5427d95a2075413e42a7800a16d437886590dd216341538a131b0e25ec54586710bdd0a9e2da86ed0bea0a9c32f8ad115120e7452942a792a225845198978854b39fc55542a38b561f22140c20d01da0a04150c5af0bd62b4414ec98b10be106452a42818b5a083414086a7053203a407680051e6e097c11885a91ee61bac63380490356225c17683ef05390a6626684cf0091083613d828109960a647b98b9d0cfa083214eca2b04e63652140c27b0536)))) (q (q (ReplayFast.packedGroup 6 0x2b43324215815638cc06a8e3f0ab2347a107c511139108162e18bba80ef144403b41fd8d4632420f7c55506fe253c58d41d5910623e40b4835913f1071e11588c28353309461481b7169106760e68d1e804300843bd40bf8a9a11bc2a280be83030e840de41018c5a18e42ac405988ce3b92004c00904b606a2004c005158e271450581a903aa25cc0048ac10a86084c0e340099416271413a80091c66060470e8059112a083c4168bc3020232ba0c0ce330352170c70e8059112a083c4168180801307544b9800f1416089c29a858f09ae06a43f48ac50ffe242c64380e9033a2a1456186e30b4200241168ab505020c743b98d2c838f2b0c2fc827503f906a6564827b03aa25cc0d48a0b15921fa400780fb15822214785826d1216067407480e315860c8419c871283532b240e38ac50b920a2411d87e30fce2b1c712813f0a9a1bb40d48d930bea0e020e3cac71592071c29a80fb158107560ea80051415075656381d5138a17dc56241d584b6075429c8ac683ab2b2413581c7801e3c2a0d1c54b044e31d20cec4d7110a2b14505859b0aaa2b1c11387dd0ad22cd456288851cfd06461358221023f09d4713411b9a8e2fe40dd8cf881ef239404d4007800e03dc31540f9885a0cca070c2b90716373c07080f918ca046a070c2b90716373c0708b07080901ce08f807282cf22540b6883882cb163c29a86e0817f1314040836b072e0a8204fc59f04ea153c713400f801e074405f409386520122007c0050126027c05f81650d4a003c63f4165813e02fc2a2883f0125027e04f80bf8016024a04fc0bf013d002608b89db001103067bc8316817f096c1548092813f12c40b3809f04ea096c221409f8322024c63f803f0fe215142e5876f0f8e1954182829081271e9c04f8093017e092c13d848311f6111c40980c1116e0afc0d187a702bf0d7c1c840c191f6024c2898b1b0182068c2a280bf0496204c38681ef0f4d030638886590126143c28940bf818223ec2a08447017e1cec24140c1916e024c28982750b3a172c3d382271c4e027e2a688128127096445b825b09061e9c2e3822713fe204a041c5a50996277203bc5a10b8901b61be8842808f020c02340698a5a3bd201fc03f10ea01a403b403f807e01dc0368093013e3c141d9837280ef150c071822f053213bc07482d70396009a026c04d125e01dc56a84590b22001451a826d162a089c589852d054501de03b8067033901de0ce846b00ee15140028a3516162c5429a80c113c609d42ce81651625030658580c1162a14d40af82b3009a2e52060c077033a0304333419d962601dc1028b150a9a2ab458584c50d3a29ea086c537033901de58a8999000a28d403b86550bea23945e54077800a28d4110804d038e24ba026c0771616013400285e9029e04340768314821b2c540268b0300ee2c2c00285e9029e2ab41cf83d5162501de026810d001501360268077021b146c34f4077809a20bc4cc8077155a150428d856c80ef2c5429c8005146a01dc0e2826304d209cc08b8af3089a08544154077962a14e40028a3500ee03b40ea8ad50b2220aa03bcb1504e639dc1328af3021a01dc10ac59101da2b5203bc44d0a72001451a826b1032173437086890c7e37a40768e9315aa0a7475f404d96160134556853b00ee057e0e28b0b000a28d458a8b1311ca089c24c8b6a80ef2c2c0268aad04d2043408b8af301da090c56a83b9162a0db4589404d961614540268077045e001451a8b15044e098410a8de5046e0b0a026cb151616001451a882f0d52098c1328af3038a0b14089811104ee2b54225815f133203a40e4804c82bf14d4113858f04d6057a13bc82f084609da162c1cb00ed075622681d515e50a8e2e68659038d08a6296859d08e608a214ec33d1ce9090e16288c70629071e14b88be837b14b411441b3880210241e68e54812b118404a8ec2831b05ac22a8496820b14e440440c1800a17a2019c0330181013e2a086811c6a183a026c0870c1500ce082804d150229cc0198595037a3c2c0c6824311ee013c13986a90365013e0268a81048623dc2708471009e06ce530844b054500ce0e3804d150238943738595048623dc2e485cb04d6257407d8a73005a22040d98a55053a3b7c16287550be2367425984a306b600ca0d9c6e70d6606ca0e3c289009a2a0412188f714d617a45fd80fb148e29cc0e382a381da2952121c04d150200144fb826d054629ac22a82431e150a8e121804d150200144fb826d1e1611642278a5505662982121c105037b124c5394105809a03ec540404d820a23dc00289f7037a0134535410581da00144fb81bd14d6090c47b804d820a0134539858f0926085a121c1bd14d62954228800513ee0a8c1358242854706f45358881000a27dc0b98451020a0134539858f09261bca121c95d04b622040de8a6b01da295420989f702e604144dc82a90b3a298410fc4730cf506f606081bd04b626e20dec21f11ee09b42f1823b110205a41b88471108e087c47b826d020a22040b482930ca201345398a55037a14ec21980cd148d087e2f1804d14e6053c0268a73148e11a43f681d514aa29841dc82a314f9041612d89b904ea030600289f6809b096c08280c10b9e17041098f37137229e40d287590099041612d85110752096c28885c3137229e40d28f37009b) (q (ReplayFast.packedGroup 6 0x10ba000c001011e019402f8c4b1832001c5a0416780ca017c031876d0f362094410802f1b5214920b1c45508a61d320b0c06500be018c60e8ec70a49051e2ce802c81ab03541d78545028d041e3338ea70fd9009e4ed802682072c6408181068297096c006413f8b4e0be208dcb0f08ee046a09dc19508ee07ca083cb61020e317a08ac41d0742063207ec413117103de1e48d8c81eb021c533841314a102c61d080b081d70364341874a81cb00cc111876a81bb001428889ca81b709b437d829681a30f043b240c982ce21a2061c5a304b62e041e082df0a2d02f60cf86510ca61acc3188583194502de110805302e6070c2f98e2e815f163c37b40ad874214d47958f28814b115c1934043844e010a050c52d0345026e43f800510ca00cc2a682270a5a026c2b486d31b1e096c7cd88568137220c002886500660246113813e810f107420b800880e710a41e0834b08ca377c46984e30fd9015e2ce8190805f09ac017402b879600aa02ac41d0af9010e29b856e805f14e4749402d8a5a2442014c4170d6d00862888f7e803f053c37a80108037109c23f8b530685004600f8011136609d400d8a65004227346fa88f10e1e03b43558a4f17d621f2010c011006626cc113801b14ca0084478826d128e29c2010c47102aa0b2a00dc011005a29d44d982750066006c4788021149e127422c87ff0a56016407a4021802226cc13a80330f7611144568a6e803703b45278011005a29d42f189b30066006c4ab85f714e1006e4d982750b3a0a246ce82a914e2290452d8f9b063a1c2438e8693038a34f473a401184b60a240198a750b1a165400885b114ca17a400d86f10dd209e432c87ad00ea089c58b895710f223c457280b6803729943dd800f089211542298a5b11e2290408b83c308da2fec56580eb065209a476580e48023165400d87ad1c52004400fc00513e1006e01985950b621b946c7801f003609cc3db401f8b8e00cc2ca85b10dca363c37685f5090e1ed43dc88f108b629c42a683451d1a27fc2b3814b06ea07fc061401b8d52098c52d81c51bfe29c2008c26d11e20d942ca85b104e61eec354801104c6296c1468a4f1e760da446382b703320392008c2730bb216542d886ed0bea1b9c705801112ae2f2c019401184c60714132811102261aa452d84690f76072c0e48a711b4e29042a28081010e07940c7860b064a2382006c01f001a038c0748463102a010a006cf37001a008400880ef007a00e4014804f05c2006c052851d035900a600f83c9047e3e640218f37001a00a2010c01f185a00bc01086a7000a010c190825e805f007c616823f0086207c11f801f185a3cdc0068267049a00bc014cf7305c9007e021823f0b52007c28e802900ae3dcc26580fb001a001435380730dd6139c4698049190e20fc0d5819d055a082c1bc81c51b6e026c100809104e60a1420682ed03ca01540378549015a02744c4897d0142267a056c0fb144228ec50a80a18fa637042b4409d8bde09ac24d86508137093c07e8265034e0792048c201050a09840f28de50db22d640564073800a007c28e80fb00860abc105823f0b5200a402b800b16e6174c2e789a901d23dcc06e84cb1e6e003435383db03560674156807305da0fe402a82570a9212f470482611e4e06140b1803313f202844af407380e6093c1fe8265132a12e2039c5a90d4e095c03984f7012228c2039c68b046612e202bc4cb161a0abc0c34029803e14744a98042803f010c11f8f37001a1a9c0a181ab005203b400f40298086003479b8143047e093413182451392099417a81ab04a61a9c027802901d21f12014c995169a006c70280290235013e2a28c87037e07e2021c23f1e6e003428d829b028500be13f800d800a08c43538e33015608fc11580c9001a3c1c28e8263049a094413480991c3a07dc06d8561005e03b407781930a0e2a7a017c00501561a9c719823f0456026411880c90ac200340fb854504d2036c783851d04c6093c126825101a2085470e82e3161e00a400d80e9013a141c02b809b05f900a617180a502ed003611f800504621a9c0f581cb005e099406d800d0a3a2d9428d8283007a0e3402780f0801b001411881eb005e099406d80ab0d4e38cc11f822b013215840e580c901a208540e88e1d008601cc00682e3015e0124013832d003600a40528d5f1a9632dc6238bd11ace02f46ac40af8d4e001411881eb005e099406d8043015608fc10a8e33045603240e58073001a0b8c04c85611c3a00543bc86a9065e026c04e825506320aec08a409d961e1ca42d485068137005415a874300ad00360028231015608543538e33045603240f581cb01b6010c03980990ac2034470e80ed168609c45a6801b103e1c940c5804d11ca3b5c2f484f5001a0752039c6a700e611ac7a1816080e701cc00a860b0ef101ce57e8b708087104423e82d2805f001405586a71c6608fc1158099046215840e581eb01920344057821504a209341278261045e001411881d10156387464b80f7005e142c26886e304e20ba45b8801b065a02740528e671ab22d140e3402f8086387410e809b11ca1ca40d4805f005e08dc45e805317da2e7c09d8b6706ee081c0394237846e014c45789ff117508de0218bed173e04ec1bb839d09f103de07d8c5901ed08be353851d16ca138c01e84888457) (ReplayFast.packedGroup 6 0x194031807880bb01940318de900ba01a403cc5250f8101a600a80050f42201c410826d089e0594419405d9bd200342f18015000a150c02e87a1100e20cc136844f0baa0cfc23287db0fe6164451f405d801a01940318096807b008c000806500c61d4c01e86970d861d5c292875a807b00342f1801500021d4403080651cea1d3c013c465020d008e00a8001000a008c3a48751011e052c3a34023802a00140308065004609b43cb860d0d2e1b0c3d0800d000a01940318ee30a5201ec3cd402388aa0054002806100ca017c01187970c1a1a6c312812502d61caa011c015001a01840328e8102da186c3118de90cae183412d808d052500560e8800d00020054013803d004601743ab87db102e09b422d853708ba3b94257825b0b1e024c3c2405d80ca018c29685250a9a382c1ca404b80c2017c136845b024d008e0b1804b0a5a0584011874c80971d5c3ed8e811ce6182201ec027002a20cc01e87df001a012c000806500c61d6c40d826d08b6117432e8ea71049012e2f1881a807b00040b1803d0eb6008e032806304da3a0431086250d86008a01ec5310fbd009e00a80050f421e3c3d18005000200340b0801d0f310056006800500ca018c23085451dca00543cc87a10f4614b4292854d1c161b545ad878a802b0f2400684610a8a3b940328063007a009c00a85710aee166c2ce8123019e0174025881f001e1e145af878680bb00f401380150b3a166c09180cf0b2615dc2b8800d08c21514772805d00ca018c06380d5001e2d7c0414027801a001408c89a704b60d2200ac03d08e200342308dbf0a8a3b94002805d00ca018c034800f0096031c03c802704ce10ec130821b159634a406a80148097109402540698002031c032806300d21b1429240698eae205c136816d020100f6006846100021514772843f018e01fc034803d0eae205c136816d08aa0406740861b0c4a188c6c786af0cae176c2b2849480d3118400685451dca2ee421f8329018e017403185710aee164c2cd859d0246033c06a800f010615340344083801a00043ab88170f0a3a0404186250e2a208203fc461000200342a28ee5177210fc19480c700ba019403f85930b3616742eb8123019e035400787050eae205c0b68d271d01035603c8634819f0034000826d04b61d1a063c00d00020194031875b103620cc49a826d08aa188432e86c3104a025e294807a80ff118421f800d00021514772803d0eae205c74086250d5e1f0c08a873c807b0ca4230806500c614b4292871d0a9a382c13986d504ce003400085451dca01fc002805f012e00f41b74097872e055c19b856b051e307a03cc07f0a8a118416e807902a1024e1138d0a80030004006400384d6017c0318092800300140008002812714e424f408f84ea0184032860d1c421faa046c2750ef9000e001800a80fb14943d040238a4e15cc2e640158a9e048a001c07d00460054047808d0656000a046c06100be018c04b80a90222301443a856304c9000e011807d002a023c237843900c2017c0318003180a304443a81c9071e23fc60a806b011a0a1c2ec8c08811b341c7a788fc800700545fd8023023a0234001805f00c6024c13081f5186a1a1411a85c1182e2ff42458c32812712b4089802300fa005404985f1007a182a049c08f08de0d3c06a8c86811f10e4032805f00c63c3461788e3039209847048c4118a236d40494015811e0052049c5d91899005601188e300ca017c0318c2f022607240e5805d0092017c032805d002a04e417882bd0246080c62481af184d023e03e8771066101f6011805d022e238c030806300be30140e5809308c6045c16085a313b9008e0978023018e0204030806500c6023c3fd807d102d023e032808f0f9e155c3ed40c780c2019440d880b0c1a1a5c34c86c30e1e099413987c10bbe01ee1078122804704bc03d808108c6017401182c1004e0f3c68382a8811f0184032805f183a058433a8627100d01f629286cb0d3239d4003c0ed00110006030806500c6178c0008ae508f6023c0f6807d191e109c003407d8bc62b9423480c700fa20741a140c788f2031c0bc86da818f178c1a98f30811f178c57284691902031c4028b63174e023c5b18ba7160a178c02f806300fa35bc40e8c2b186212d417f84a10f55031e21380c711c6178c23480cf025612e2067c05f00ca031c23d8c2103d630ec2f188e302b2017c0328469036a309c0808219097e22740dd80cf1681040609588e2818f11a4063813702fe05e423481c902a61a841a140c78bc62b94234811700fa207414085bb0969023e21e843b106900060028000800f11a42f1812d0c2a08640a64001800203b423d85e3000e0b8c0a78166800f139c220400181da11ec2958f370002001c097808f020208c40634101820204cc029872b04421c8a099c06500be018c57d8b4116720e0c28683b08203019402f8063174e30bc5a082450372309a063c06500be30dc61d8b3b06062e9c61c408f80be018c3c587630f5e1eac13582210ffa0d72003c4691e6e018402f8063000e04dc6028b3302fe09140808c030372301a003c00108d203a42f18427000d000679b847b0bc6109c49c8469090e0474032805f018e023c09584bf06a2312c0008c43061e2d02063c46902660d1a047c06100be303c6058b33180e0c3c0724007818e))) (q (q (ReplayFast.packedGroup 6 0x2564249821711e60aa404d8a5d02e603d410f40518b1e14f44154035801a000c3df85a3006a17440398425078237e44c982d901d60142039c003136a00342f289f304ea00cc533859d003e003c528859115b6256409d822700e602c452185370e521772039c00d0bca00fc2df8f3700c500d6002800d0066000c4da859d14ce27cc13a8035140e02c40168a76806b000c4f980330136000c5288591001e26d413a800d0b461674533801f02e603d433d847108e629747ab809511e604345214003800a000c384814b00ee13cc01982030e52020c04280350111000e0a580730066020c0478003012626da047c4f30e52080c0a58077006b007c09d8b25006a2c9c0db8b1c810713cc39480330296020c2e4808f03b6009c11389a0811f23d413689f4810b052c4db85bd13e9020e0a5808f0066007c006808308de021439d80938cc627d2041c00d003e11ec04780330106198c002808d93ea27b44f78e8513d1020e1d78033003e00347ab85e5011a020c0498a691d062912046c00d003e3d5c279872904060232049c08f014200ca047c4f30e52080c019801f001a26dc04289ab08f626c41d78e85073e26bc7ab808d8b7e35f2044c52d00e6000c37087090e0502160198077007e02fc0084077806601dc042822504d60a2403984f304061ca41858231165d02160198077088a09d40a5893080ef001449f80330a9e052c4d081050dae1ad426489f480e701cc2e38033000a042413a802713e901ce223801f001a052c2ea85e30047003c0768700803f00cc00685cf00ee008c28b801f1b91008e0a58005001a168401180730b1213fc2e1815b080d01ce039800500ee27d40a589b704ea00342d0858b0022163c12086a70a560f045298a590792026c52f844b00ca20ac47a895b01d20aac09a4023801a16842e785c5003f1104212809b001e01dc0088073000a173c29589f514d2294c032802311ea007c522407780e600140a582410ba6173c0068ea713ea26dc4ad80570a921ccc3944073800a052c12085d30b9e14ac006854d00e6004475380e503b602142888076810b27cc4da85f712b101de2e780770b42132c0ec8f5280e715340a58005001a01cc36a86b31c16279442681c5063e016c134815d0132394c04240738a9a052c002852b001a3e541c889a1127e1674013854500fa27cc4f486ad0b42181c42489ef00e6028a041c9e9073e27ba03fc005029623a203ec6c70e162f6c5b540799f3615343e640258296002650989eb00fa283c03c8a1500fe283426180090bc6153c34e89fb08ce36fc18989428013002403f8025141901fe4d1807d141e167c4f58a1300fe27ec29b839d04fa0b9c36e84710d56020c00484731412055446e811510d1020e03e8a0f1346069403f89fb00fa283c4f58a1304fa1b5c35a86431346167c29b839d05ce11c42a78079142a13ec27e857f05de109c401824880ff150403c8a15134601f450789eb14260164508805f001101e62d6807880fb01e403e8a0d00fe0024012ca11134616744f58a13074213140c0854d07aa08a4012847102e2282418d814880ff178c03e8a0d1422284c4f584c50a9a1a744fd84671b7e057c4a1407d93d6284c03d80090742003c28889a30b3a284429681bd045211c450489c902aa08c41ab8089061901ee288844080f309ec50a40759576153455e40018002180a034c1970bde032a032c5350b1e089c06d40638136062419d8c9680c30b6c2148a3c80bf07f4413401391ce18640098f7e80bb01740b58169142d0176435816d113d012e1c28a1e808b088c1138944808708145db402f8a7205b4525802e808305cc004403d84622c8a017c65100e9009e1bf86bd0d82382c3868e7e80470b3c05c86d50085005602280410381000e29686768003000c002806500c61e8c00086370d7601f2000c0050006000400a875f04de017c03185390446078a001c003002a0004136806100be1c8c0b4814b0eba2594328861d0241000e000826d00c2017c03182210046000c0f185c7024a188c32b8e2e8047052c00081690e4e088402f80630e8209d429c809c800718f432a8e2e800300140008749002a1d1402f80630442052c3a382750006171c04e4003800200143a480150e8a008c3a7859100061d6a011c0010eb600040118753000a1d2400a8745044209ac02f8063005e18f432a8f770e41008e00280010e9200543a28221001a017c03185e308ca096c3a382750fea027200ac023002a0034002806100ca00f401387990ff6113c02e80090096187c30d86431bd210d421b84ab08e215e42c085a3084a052c202878301e6091a025c023004e005401e87fb089e00143cc826d00c2017c025812480bb1fec002879904da0184032805f07720a9c025c1690e69009e00685e3007a0054030806500c60174365869900f2012c034844f1cea009c136855f0cba14b44124027801a178c00280270f2501a600a800500ca018c3cb880104da1974223845b1b7e1f3a025c015007a00342f1805d0d9a189400280690f2e012c19f87ce80d3005401e800d0bc60174365869900f21aec002806100ca113c73a84370aea009c3c987f704da14b4370405d801a178c00a806100ca018c02e80790a4a14a4034812300ee202c2148e750fed01e60308065100e113c73a84350fe611c40a5884680d3) (ReplayFast.packedGroup 6 0x9d414986550bea0dc42388011000600cc20b80870046111c00e8343019a0e5c55e8d85032d00ce0018053000e09d414986530c26042a011c065157900460118009000a004401780030296007c1188f37006a0624019805d00a62db201ac4250186231a019c0050006002448b88cd11be245441d819f016d008e0088009000a052c0018231003e00bc0018053004500be022804a80473cdc5dd401f914221ac1aa885d1096229c2878275017a30f2008c0050296000c004800700222284435883b10ba163c13a88a70a6a089c10b82a5113e033444340119e6e004400486a7000a007c2208188803f052c00f84251b9217442db83c11bf2036406880ff01de18bc16a83bd09b9007e212810280231a9c00480110ba615143f6401181ce052c21285b90b7e0f0423a866701de0ef40d882bb1941002600885431e120024208842100ce052c07781d307c202ec11f85b91d95002603f800915f200140a580090022083c57889d7143e07bc57a40098022052c004820f047d0026003807f0022007c00480050296000c2a1800d00b2008c48c8adf00aa228a011c0110a86016401188df142e015443540238a9e166c0038227023e111442788d500aa2172004c0050296002200fc01100fe001c00e80030296001400f802300132afc4e18009041e089c04f8ab88047164400386770e120044011820f005e2a4c4de85bd13f900be2c8839d05920294792821d00de0b82011c07f000e247c54c8a21044e0a9200fc52d0a6e2a5200ec37b1506116c484401180fe001400e801103e2198400f843080230074002814b000601fc008802313123584510817b153100461188987152e24744eb8a1f070a00440388275005e20aa011c01d000a08c40018007008a007c4a2823911be27f4038839d054a0d8c1d38b1e803f0014022801d0462052c0018007003e008c13a88d5126e26f40b78071054a00be0458b1e8047387c22286550bea0f4c4e38a92803f000c288807b075e2a3c69f401d800a007400f80670195007e03f801d003e354c18880d6803f00740028023008a007a011c12900c2068200fc007003a15040a58213003e01843f781970bee027c577401f940e003a00ec005000601fc003801d128a287c51080450a72019c012859105d63bc450d83a100f6285a00ec14b003a08fc2a080050462007c011898712e2111416d81751305008e0118a071579008e1108adb088a2cb428885c30c0a2ae200fc14b140e2e9200ec541000a052c03f8591003a007c13a89d711aa24dc0178059139d007e2c8801f119a261c73d87fe803f164473d882a803b262457c8d6115b500461068986800f0044003801f04da001450c40118046007400f826d144209644ec859d0b922bdc4ef81c5032a2be42a68b6b0422004438d402384f6389400f826d04b2287c2ca80c51439007e00e891f04f6007c12c88de803f007448f891d0122246a00ec01d123a007400288df0b92096c46a8079123500760a58005000e09b450c85c90482269450e859d143e153403e86ad190a277c0e2871b109a00461398e0b04ca1b545a685691c0a384c42d4007800e03ec48d8af704da097450e400781f6001c008820f000a247c1368a20802303ec2e4801104da0074510804d04b2009c4ec401d84b6097450d80271349004607d85c91232247c12d802711a9001e003826f04da00144a24007919a09ac00288de800700442c4800d0006007c002814b0b46109c003801d0cf2178c2ea8059083e00e40c3815b02620d040fc810f08110046002814b001a168c00184270882162c0ad8405047a00ac62940078006007c23d800c8007052c0028007001a000c2d089ef0046236401a8011006e00cc29a803d0136056c2e1823d15da162c01283b701f900f601a8011000e27bc01188d908aa00dc01980af0e1226842ce809b03120cec120815b15fe09cc25240378066001c0018023091a27d412089ef006a00440068a59134216742d0801f0a9a1f1c38685db068a11c4239827313da099413383c901be00dc2c5840b09fe018a01ac01f001a084c0014023801a000c00f802304260042011c007006627d400582a9017e0232003c03d000e23bc13680230066089c4a38a68800f00cc0068003007a008c003803500a209d44158955041e004400f807314d10146076800e800f1644003403d804609d401a8003001a026c0b98051007a01dc076800f0de6083c24e4077807a008c04d817304ea000c02882930c9e363c32880331f36003447a8455015e083c008403d80460a2404d817304ea0144149864f1b1e00d40198f9b001606240198173051223d44ad84550a42089401e405185120144005848c80a3000c011826d003e0034107801100a223d4019807385163e6a028c00d0006083c0088023013605cc13a8289003e00cc11382950caa193c3e38d8f0fd60aa452f40238066000c4d8805100460a24006826d11a2083c1548011136e26bc74280bf1355008e4d8809b02e6008c019803500e626b42c886770ca233f2039c09b004601440198003001a03b4468820f00ca0042028c033126208944d8809b1dd619542fa88eb020900d629980030f62083c0064003806a00442498003136a299c01a8011000a27cc02882750b1e085c07688f280a3003c00189b5000a27cc13a80350022163c533859d00a2)) (q (ReplayFast.packedGroup 6 0x3c0ee8b81000606dc674801119c1000e00685a3001203b4000844103ba2e040058f37000e00145ee8bd100060d845f6400f801a0004220800b1e6e001c002814b04822e7c68a800f06c23472004c00d000e0004002814b04823cdc0a180130b46110402d8189192e002400a8f53015638ec0164009804a01040644007801a0004002814b04823cdc00985a30882002400b8019000e325c00a80410049001e006800707da07642d182bb0d4e00140a580490dc63b2c131814505f90066006800703b2168c15d800108823cdc002814b04821a9c2658299072600b200bc00d000e076400485a30576000422080131e6e00140a582410d4e050c64b805b033201240648015004202ac17e401597020f640118b4f17a1001e00680090b460aec000844100263cdc0a5800502b609043538dc90b9e002c1b0805b03d238cc0558231038a072c024834905fa27240708b8106ce040c0eb8029192e006454380068017000479b814b000a09040a14009801a0004220800502961b240958188800f007c0364001801a170c002814b02b60034002814b04821a9c79b85bf0b72004c015801d0a2e1a0c3ca8001009203a437a8eaf0182398c0e6800b046211a400d82fd09ee00d41aa8897002e00240038bb0800300043a58013000a052c5ce801500662c3405385fb039d007600685b90056004c2df8f37000a052c120823d0d7e009c000802f01e200e401980a9134e0074719804f0eee03e4491898f031200c40c481d71642225c5de8871063a103a00ec00d0b7200ac0a580050b7e08f40138241005e1afc0098b9d003a000201ac231006100ce07b8348803b00746a7402f801a1a9c024819b039a072c00584690036158427b83891715008600685a1099600842c583e1161900b60c48c97023608240234029911e222c433885900e62232013c00d0b72162a00fc871053e0f6200ec18312e9004e009800c802b2c044ba826880270074212814b0b4603441e080150562004c6d84015803a00546fc85d10a2e2ffa00ec4250296168c06883c1027e0bec00e8df90ba214045ff401d8b460f0407380ef05ed00562d1842502960f0407780e701a20bcc2c54013815218bc3ca400385fe000a008c3030005003e183800280130c2400140078602000a000c3c9000a00040038a1b001e285c50f814b134a000c02f8a1c800f003c00480070022150c0054011801a084c004400f801a109c0028001000e002400685e3143e000c0088469096a11c4007839d0dea27f2008c00d0bc6001c234800902960e5c0078471002212e406985a303661bd47554011884e0032007c00d001201ec0008005143600140008a1f029626942cf81bd143900260028001143e000c0028001143200340048007073a0e844fe8a170bc6053a004c0050002287c00280011432000c0148025059a0f5450e4001800e03b400080090296003c4c0822100060a240068ab704623cdc00f8053082e010a007c003000200245758001029600244e882750b3a0034003800f004e2a44574839d0059003e00080090296274413a859d15ba0e840168ae8801300240068007041e01ec07680110b3a09d4001800f130e25fc1d0802d1309003e003800d01da004413a82890296002403d800f041e00bc06e84cb0a22168413580570a1e1524328850b00262ca47b3401182960034004807b139e275c10789370a72270c0078591016a2172004c14b001a001c004801113ae1dfc4e9844504e6099407481130d02005449b803f0d3e131c2dc88d2802b052c00889d713a6153c113853903b62752008c2750012001c0088af1002a260c01f8a9300060e740a38aee802b0074008c275034a1114008898700ae155457a4011801a002445380070296150c34f813b0b86000c0768f3700a62af420b8b9a8013052c00089d100222b9a000c14b0012001c00089d50a5e275c2a680bf1f2a26f436a86b301da28e44e140098002052c4eb8001029624dc004827304c607140fd863b0d5a27944ea40098002052c49b82210a7a09ac0048928800300040198015130e01e44c24015800e03b402b850f00ea1944359817d000500060038001002a2a5c4068545010203a40718af503de2bc41de806b03ed009e2a2846f1dc90056000800d000e009c2348014804f14d40148003044e1f5c2a68abb015a2b8200ac5e31b7e14d403c8a948003001c19a853b0002115c00a80ed00ea1f5a00ac00701da0b42000c00701da14ec01387d700020b3c03a40018006089c29d82750b3a079c1ce89c703be15ec36a86d70dbe154c2a886b30cb618c432c82c7027a0d3400a829506460504059866f0001009e29d8335001a135c55e82cf15ea229c0138af10b4208b40018f37082e014c5e885c3179900ce29e8535130d00a6076800680470b34001401d95e217dc577401184ea111457540098a9a2752003c14b047e0044002814b00060024003891713a228644508ab702d2014c20b810b0d722592003c0110006001c00e803b1126137c452401d80220014001801d11be00940148a1c803b000c00880530296007446a87ef138605a416684170d1d00760088005000609d400e817302d2245448485e3059a105c011844706f636fc0cb8069044202f43364023800e078448e401d84ea000c008800705261944359801d1212184448d401d800e) (ReplayFast.packedGroup 0 0x6800901da001c00085a30882))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24985 : (runProg 6 (evenMask 217) (s24985,get4 s24985 0) p24985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 54] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h63 h64 h76 h82 h84 h90 h93 h94 h100 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1336 u82 82) u89 89) 90) u94 94) u122 122)
  have u74 := (R (R (R u90 (R (R Z1339 u82 82) u89 89) 90) u94 94) u122 122)
  have u10 := (R u74 Z440 74)
  have good : Claims4 f s24985 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4627,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1139 7),Z5602,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2236 107),(R Z6915 u52 52),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3382⟩,⟨⟨Z293,(R (R (R Z4846 u76 76) u100 100) u120 120),Z293,Z293⟩,⟨(R u93 Z1582 93),(R (R Z5705 u100 100) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u107 Z2434 107),Z7268,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3691⟩,⟨⟨Z551,Z5006,Z551,Z551⟩,⟨Z1820,(R Z5844 u120 120),Z1820,Z1820⟩,⟨Z2647,(R Z7586 u52 52),Z2647,Z2647⟩,Z3878⟩,⟨⟨Z800,Z5286,Z800,Z800⟩,⟨(R u7 Z1997 7),(R Z6795 u82 82),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2947 57),Z4342⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4679 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1193 20),Z5630,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2262,(R Z6953 u82 82),Z2262,Z2262⟩,Z3455⟩,⟨⟨(R u71 Z327 71),(R Z4877 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u92 Z1649 92),Z5736,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2487,Z7418,Z2487,Z2487⟩,Z3756⟩,⟨⟨(R Z673 u10 10),Z5036,(R Z673 u10 10),(R Z673 u10 10)⟩,⟨Z1894,Z6289,Z1894,Z1894⟩,⟨(R Z2740 u61 61),(R Z7628 u52 52),(R Z2740 u61 61),(R Z2740 u61 61)⟩,(R Z3975 u76 76)⟩,⟨⟨(R Z889 u26 26),(R Z5431 u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2047,Z6817,Z2047,Z2047⟩,(R u121 Z3046 121),(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4747 u76 76) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1361,(R Z5657 u100 100),Z1361,Z1361⟩,⟨(R Z2344 u125 125),Z7003,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3572⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1704 65),Z5768,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,(R Z7481 u52 52),Z2507,Z2507⟩,Z3789⟩,⟨⟨(R u7 Z714 7),Z5236,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1937,Z6725,Z1937,Z1937⟩,⟨(R u126 Z2815 126),Z7726,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4039 u76 76) u120 120)⟩,⟨⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z5461 u120 120),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6852,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u92 Z3116 92),(R (R Z4498 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4810 u76 76) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1487 93),(R (R Z5684 u100 100) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2382 126),(R Z7203 u82 82),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3637⟩,⟨⟨(R u65 Z431 65),Z4984,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1758,(R Z5819 u117 117),Z1758,Z1758⟩,⟨Z2587,(R (R Z7544 u52 52) u82 82),Z2587,Z2587⟩,Z3833⟩,⟨⟨Z754,Z5258,Z754,Z754⟩,⟨Z1968,(R Z6762 u52 52),Z1968,Z1968⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7812,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4206 u100 100)⟩,⟨⟨Z1098,Z5497,Z1098,Z1098⟩,⟨(R u74 Z2171 74),Z6869,(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4558⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4638 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1149 7),Z5609,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2240 107),Z6923,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3388⟩,⟨⟨Z297,(R Z4852 u76 76),Z297,Z297⟩,⟨Z1606,(R Z5713 u117 117),Z1606,Z1606⟩,⟨Z2458,(R Z7276 u52 52),Z2458,Z2458⟩,Z3710⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z5013,(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨Z1827,(R Z5850 u120 120),Z1827,Z1827⟩,⟨Z2660,Z7607,Z2660,Z2660⟩,Z3882⟩,⟨⟨(R Z807 u76 76),Z5290,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u71 Z2013 71),(R Z6802 u82 82),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2961 121),(R Z4422 u100 100)⟩⟩,⟨⟨⟨Z35,(R Z4699 u120 120),Z35,Z35⟩,⟨Z1202,(R Z5635 u120 120),Z1202,Z1202⟩,⟨Z2280,(R Z6969 u52 52),Z2280,Z2280⟩,Z3471⟩,⟨⟨(R u71 Z331 71),(R Z4881 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u1 Z1663 1),(R Z5743 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2491,Z7440,Z2491,Z2491⟩,Z3760⟩,⟨⟨(R Z678 u10 10),Z5040,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1902,Z6497,Z1902,Z1902⟩,⟨(R Z2745 u61 61),Z7677,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z3998 u76 76)⟩,⟨⟨Z956,Z5441,Z956,Z956⟩,⟨Z2054,Z6825,Z2054,Z2054⟩,(R u121 Z3059 121),(R Z4470 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4774 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1365 u28 28),(R Z5661 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2351 62),Z7016,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3610⟩,⟨⟨(R u71 Z363 71),Z4926,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1723,Z5772,Z1723,Z1723⟩,⟨(R u57 Z2518 57),(R Z7492 u82 82),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3806⟩,⟨⟨(R u7 Z723 7),(R Z5243 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1948,(R Z6729 u52 52),Z1948,Z1948⟩,⟨Z2825,Z7769,Z2825,Z2825⟩,Z4071⟩,⟨⟨(R u93 Z1051 93),(R Z5469 u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6857,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u62 Z3192 62),(R (R Z4504 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4828 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R Z5689 u100 100) u117 117),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 Z2390 126),(R Z7212 u82 82),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3651⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4988 u120 120),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R Z1762 u100 100),(R Z5824 u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2607 u122 122),(R (R Z7550 u52 52) u82 82),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3860⟩,⟨⟨Z770,Z5263,Z770,Z770⟩,⟨Z1973,(R Z6779 u82 82),Z1973,Z1973⟩,⟨(R (R Z2900 u52 52) u64 64),Z7823,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z4221⟩,⟨⟨Z1105,(R Z5587 u100 100),Z1105,Z1105⟩,⟨(R Z2183 u122 122),Z6874,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R (R Z3315 u120 120) u127 127),Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4650,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1165 71),(R Z5613 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2254,Z6929,Z2254,Z2254⟩,Z3430⟩,⟨⟨(R u7 Z317 7),(R Z4857 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5726,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2475 u64 64),Z7370,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3733⟩,⟨⟨(R u93 Z628 93),(R Z5018 u120 120),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1836,(R Z5860 u120 120),Z1836,Z1836⟩,⟨Z2694,Z7614,Z2694,Z2694⟩,Z3886⟩,⟨⟨Z811,Z5296,Z811,Z811⟩,⟨(R u71 Z2021 71),Z6807,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 (R u57 Z2971 57) 62),Z4429⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4710 u117 117) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5640 u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2316 u61 61),Z6977,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3510⟩,⟨⟨(R u7 Z335 7),(R (R Z4886 u76 76) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1689 65),(R Z5748 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2499,Z7461,Z2499,Z2499⟩,Z3775⟩,⟨⟨(R u74 Z685 74),(R Z5210 u100 100),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R Z1922 u117 117),Z6685,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2780 62),Z7708,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4018 u76 76)⟩,⟨⟨(R Z967 u84 84),(R Z5447 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6831,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4482 u100 100)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4780 u76 76) u117 117),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u92 Z1374 92),(R Z5667 u100 100),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R u62 Z2360 62),Z7026,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3615⟩,⟨⟨(R u71 Z368 71),(R Z4954 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1732,(R Z5779 u117 117),Z1732,Z1732⟩,⟨(R u121 Z2547 121),(R Z7508 u82 82),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3825⟩,⟨⟨(R u71 Z739 71),(R Z5248 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1953,Z6751,Z1953,Z1953⟩,⟨(R u63 Z2833 63),Z7799,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4091⟩,⟨⟨Z1076,Z5482,Z1076,Z1076⟩,⟨(R u121 Z2128 121),(R Z6861 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3202 126),Z4524⟩⟩,⟨⟨⟨Z267,(R (R Z4834 u76 76) u117 117),Z267,Z267⟩,⟨(R (R Z1521 u26 26) u29 29),(R (R Z5694 u100 100) u117 117),(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,⟨Z2401,Z7223,Z2401,Z2401⟩,Z3665⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4996 u100 100),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R Z1787 u43 43),(R Z5829 u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2612 u82 82) u122 122),(R Z7558 u82 82),(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,Z3864⟩,⟨⟨Z776,Z5269,Z776,Z776⟩,⟨(R u7 Z1981 7),Z6785,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2933 57),(R Z7828 u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4239 u117 117)⟩,⟨⟨(R (R Z1123 u82 82) u94 94),(R Z5592 u100 100),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u107 Z2220 107),Z6878,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3328,(R Z4573 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4662 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1172 71),Z5626,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2258,Z6940,Z2258,Z2258⟩,Z3445⟩,⟨⟨(R u71 Z321 71),(R (R Z4864 u76 76) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u92 Z1637 92),Z5730,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2481,(R Z7407 u82 82),Z2481,Z2481⟩,Z3739⟩,⟨⟨(R u93 Z644 93),Z5031,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1844 u52 52),Z5985,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7623,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3955⟩,⟨⟨(R u65 Z856 65),Z5305,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2035,Z6813,Z2035,Z2035⟩,(R u57 Z3022 57),Z4443⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4741 u76 76),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5648 u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2325,Z6985,Z2325,Z2325⟩,Z3528⟩,⟨⟨(R u7 Z339 7),(R Z4892 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1698 65),Z5763,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2503,Z7470,Z2503,Z2503⟩,Z3782⟩,⟨⟨Z705,Z5215,Z705,Z705⟩,⟨Z1928,Z6719,Z1928,Z1928⟩,⟨(R u62 Z2787 62),Z7715,(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R Z4030 u76 76)⟩,⟨⟨(R u20 Z976 20),(R (R Z5451 u100 100) u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u57 Z2089 57),Z6836,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u92 Z3106 92),(R Z4491 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4802 u76 76),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5680 u100 100),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u62 Z2367 62),Z7189,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3619⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4979 u100 100),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1746,(R Z5784 u117 117),Z1746,Z1746⟩,⟨(R Z2581 u52 52),(R (R Z7520 u52 52) u82 82),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3829⟩,⟨⟨(R u71 Z746 71),(R Z5253 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1960,Z6757,Z1960,Z1960⟩,⟨(R u63 Z2840 63),(R Z7806 u52 52),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4110 u120 120)⟩,⟨⟨Z1082,Z5486,Z1082,Z1082⟩,⟨(R Z2160 u10 10),Z6865,(R Z2160 u10 10),(R Z2160 u10 10)⟩,(R u63 Z3231 63),Z4535⟩⟩,⟨⟨⟨Z289,(R (R Z4839 u76 76) u100 100),Z289,Z289⟩,⟨(R u63 Z1572 63),(R (R Z5699 u100 100) u120 120),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u107 Z2428 107),Z7244,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3674⟩,⟨⟨(R Z519 u43 43),(R Z5000 u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u107 Z1805 107),(R Z5835 u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2634 u52 52),(R (R Z7566 u52 52) u82 82),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3874⟩,⟨⟨Z788,(R Z5273 u117 117),Z788,Z788⟩,⟨(R u7 Z1990 7),Z6790,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),Z7843,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4323 u100 100)⟩,⟨⟨(R (R Z1128 u82 82) u94 94),(R Z5596 u100 100),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u107 Z2225 107),(R Z6883 u52 52),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3341,Z4582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4630,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1141 7),(R Z5604 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2237 107),Z6919,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3384⟩,⟨⟨Z294,(R (R Z4847 u76 76) u100 100),Z294,Z294⟩,⟨(R u93 Z1590 93),Z5709,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u107 Z2438 107),(R Z7270 u52 52),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3696⟩,⟨⟨Z553,(R Z5008 u117 117),Z553,Z553⟩,⟨Z1822,Z5845,Z1822,Z1822⟩,⟨Z2649,Z7601,Z2649,Z2649⟩,Z3879⟩,⟨⟨Z804,Z5287,Z804,Z804⟩,⟨(R u71 Z2007 71),(R Z6798 u82 82),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R u57 Z2948 57) u61 61),Z4343⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4682 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1195 20),Z5632,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u107 Z2269 107),(R Z6955 u82 82),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3456⟩,⟨⟨(R u71 Z328 71),(R Z4878 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u92 Z1650 92),(R Z5739 u117 117),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2488,Z7419,Z2488,Z2488⟩,Z3757⟩,⟨⟨(R Z674 u10 10),Z5037,(R Z674 u10 10),(R Z674 u10 10)⟩,⟨Z1897,Z6305,Z1897,Z1897⟩,⟨(R Z2741 u61 61),(R Z7632 u52 52),(R Z2741 u61 61),(R Z2741 u61 61)⟩,(R Z3983 u76 76)⟩,⟨⟨Z917,Z5433,Z917,Z917⟩,⟨Z2048,Z6818,Z2048,Z2048⟩,(R u121 (R u107 Z3047 107) 121),(R Z4459 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4748 u76 76) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1362 u28 28),(R Z5658 u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2345 u125 125),Z7010,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3575⟩,⟨⟨(R u7 Z344 7),(R (R Z4899 u76 76) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1706,Z5769,Z1706,Z1706⟩,⟨(R u57 Z2509 57),Z7483,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3801⟩,⟨⟨(R u7 Z716 7),Z5237,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1945,Z6726,Z1945,Z1945⟩,⟨(R u126 Z2816 126),Z7727,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4042 u76 76)⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5465,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u121 Z2115 121),(R Z6854 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u92 Z3117 92),(R (R Z4499 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4811 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5685 u100 100),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 Z2384 126),(R Z7204 u82 82),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3644⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4985,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R Z1759 u100 100),(R Z5820 u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2589,(R Z7547 u82 82),Z2589,Z2589⟩,Z3854⟩,⟨⟨Z758,Z5260,Z758,Z758⟩,⟨Z1969,Z6764,Z1969,Z1969⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7813 u52 52),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4207 u100 100)⟩,⟨⟨Z1100,Z5501,Z1100,Z1100⟩,⟨(R u74 Z2175 74),Z6870,(R u74 Z2175 74),(R u74 Z2175 74)⟩,(R u126 Z3302 126),Z4561⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4639 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1158 71),Z5610,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2241 107),Z6924,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3390⟩,⟨⟨Z298,(R Z4853 u76 76),Z298,Z298⟩,⟨Z1608,(R Z5714 u120 120),Z1608,Z1608⟩,⟨Z2461,(R Z7285 u52 52),Z2461,Z2461⟩,Z3712⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z5014,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1829,Z5855,Z1829,Z1829⟩,⟨Z2661,Z7608,Z2661,Z2661⟩,Z3883⟩,⟨⟨Z808,Z5292,Z808,Z808⟩,⟨(R u71 Z2016 71),(R Z6803 u82 82),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z4423 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4702,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1210,Z5636,Z1210,Z1210⟩,⟨(R (R Z2294 u76 76) u100 100),Z6974,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3495⟩,⟨⟨(R u71 Z332 71),(R Z4883 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u1 Z1666 1),(R Z5744 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2493,(R Z7442 u52 52),Z2493,Z2493⟩,Z3762⟩,⟨⟨(R u74 Z679 74),Z5042,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1919,Z6513,Z1919,Z1919⟩,⟨Z2772,Z7705,Z2772,Z2772⟩,(R Z3999 u76 76)⟩,⟨⟨Z958,(R Z5443 u100 100),Z958,Z958⟩,⟨Z2058,Z6826,Z2058,Z2058⟩,(R u121 (R u107 Z3060 107) 121),(R Z4471 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4776 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1366 u28 28),(R Z5664 u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2354 62),Z7023,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3611⟩,⟨⟨(R u71 Z364 71),Z4927,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1724,(R Z5775 u117 117),Z1724,Z1724⟩,⟨(R u121 Z2535 121),(R Z7494 u82 82),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3808⟩,⟨⟨(R u7 Z725 7),(R Z5244 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1949,Z6748,Z1949,Z1949⟩,⟨Z2826,(R Z7774 u52 52),Z2826,Z2826⟩,(R Z4074 u100 100)⟩,⟨⟨(R u93 Z1054 93),(R Z5470 u120 120),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6858,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u62 Z3193 62),(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4830 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u62 Z1515 62),(R (R Z5690 u100 100) u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2391 126),Z7216,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3656⟩,⟨⟨(R u74 Z484 74),(R Z4991 u100 100),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1763,(R Z5825 u120 120),Z1763,Z1763⟩,⟨(R (R Z2608 u82 82) u122 122),(R Z7552 u82 82),(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,Z3861⟩,⟨⟨Z771,(R Z5264 u117 117),Z771,Z771⟩,⟨Z1974,Z6780,Z1974,Z1974⟩,⟨(R Z2902 u64 64),Z7824,(R Z2902 u64 64),(R Z2902 u64 64)⟩,Z4222⟩,⟨⟨Z1106,(R Z5588 u100 100),Z1106,Z1106⟩,⟨(R u107 Z2216 107),Z6875,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3321,Z4566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4654,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1167 71),(R Z5614 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2255,(R Z6930 u52 52),Z2255,Z2255⟩,Z3434⟩,⟨⟨(R u71 Z318 71),(R Z4860 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5727,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2477 u64 64),Z7387,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3735⟩,⟨⟨(R u93 Z631 93),Z5019,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1839 u52 52),(R Z5864 u117 117),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7615,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,(R Z3927 u100 100)⟩,⟨⟨(R u1 Z817 1),(R Z5299 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2022 71),Z6809,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3018,Z4431⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4711 u117 117) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5641,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2318 u61 61),Z6978,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3512⟩,⟨⟨(R u7 Z336 7),(R Z4887 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1692 65),(R Z5750 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2500,Z7463,Z2500,Z2500⟩,Z3776⟩,⟨⟨(R u74 Z689 74),Z5211,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R Z1923 u117 117),Z6715,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2781 62),(R Z7710 u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4022 u76 76)⟩,⟨⟨(R Z968 u84 84),(R Z5448 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6832,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R (R Z3094 u28 28) u64 64),(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4781 u76 76) u120 120),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u92 Z1375 92),(R (R Z5668 u100 100) u117 117),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u62 Z2362 62),Z7027,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3616⟩,⟨⟨(R u71 Z369 71),Z4956,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1734,(R Z5780 u120 120),Z1734,Z1734⟩,⟨(R u121 Z2548 121),(R Z7513 u82 82),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3826⟩,⟨⟨(R u71 Z740 71),(R Z5250 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1954,Z6753,Z1954,Z1954⟩,⟨(R u63 Z2834 63),Z7800,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z4095⟩,⟨⟨Z1077,Z5483,Z1077,Z1077⟩,⟨Z2136,Z6862,Z2136,Z2136⟩,(R u126 Z3207 126),Z4526⟩⟩,⟨⟨⟨Z268,(R (R Z4835 u76 76) u120 120),Z268,Z268⟩,⟨Z1553,(R (R Z5695 u100 100) u120 120),Z1553,Z1553⟩,⟨(R u63 Z2404 63),Z7224,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3666⟩,⟨⟨Z493,(R Z4997 u100 100),Z493,Z493⟩,⟨Z1788,Z5830,Z1788,Z1788⟩,⟨Z2613,(R (R Z7559 u52 52) u82 82),Z2613,Z2613⟩,Z3866⟩,⟨⟨Z777,Z5270,Z777,Z777⟩,⟨(R u7 Z1984 7),Z6786,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2935 57),(R Z7832 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4318⟩,⟨⟨(R (R Z1124 u82 82) u94 94),(R Z5593 u100 100),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u107 Z2221 107),(R Z6879 u52 52),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3333,(R Z4575 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4663 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1175 71),Z5627,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2259,Z6942,Z2259,Z2259⟩,Z3451⟩,⟨⟨(R u71 Z322 71),(R (R Z4865 u76 76) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u92 Z1638 92),Z5732,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2482,(R (R Z7409 u52 52) u82 82),Z2482,Z2482⟩,Z3741⟩,⟨⟨Z647,(R Z5032 u117 117),Z647,Z647⟩,⟨Z1871,Z6009,Z1871,Z1871⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7624,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,(R Z3959 u117 117)⟩,⟨⟨(R (R Z859 u82 82) u89 89),(R (R Z5307 u117 117) u120 120),(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,⟨Z2041,Z6814,Z2041,Z2041⟩,(R u63 (R u57 Z3029 57) 63),Z4447⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4743 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1341,(R Z5650 u120 120),Z1341,Z1341⟩,⟨Z2336,Z6986,Z2336,Z2336⟩,Z3530⟩,⟨⟨(R u7 Z340 7),(R (R Z4894 u76 76) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1700 65),(R Z5764 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2504,Z7471,Z2504,Z2504⟩,Z3784⟩,⟨⟨(R u7 Z707 7),(R Z5219 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1929,Z6720,Z1929,Z1929⟩,⟨(R u62 Z2789 62),Z7718,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4031 u76 76)⟩,⟨⟨(R u20 Z982 20),(R Z5452 u100 100),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u57 Z2091 57),(R Z6837 u52 52),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u92 Z3107 92),(R Z4492 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4803 u76 76),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z5681 u100 100),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u62 Z2368 62),Z7191,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3620⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4980,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1755,(R Z5786 u120 120),Z1755,Z1755⟩,⟨(R Z2582 u52 52),(R (R Z7537 u52 52) u82 82),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3830⟩,⟨⟨(R u71 Z748 71),(R (R Z5254 u100 100) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1961,Z6759,Z1961,Z1961⟩,⟨Z2848,Z7807,Z2848,Z2848⟩,(R Z4111 u120 120)⟩,⟨⟨Z1084,Z5488,Z1084,Z1084⟩,⟨(R Z2161 u10 10),Z6866,(R Z2161 u10 10),(R Z2161 u10 10)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4539 u117 117)⟩⟩,⟨⟨⟨Z290,(R (R Z4842 u76 76) u100 100),Z290,Z290⟩,⟨(R Z1574 u29 29),(R Z5700 u100 100),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2429,Z7261,Z2429,Z2429⟩,Z3675⟩,⟨⟨(R u107 Z535 107),Z5002,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u107 Z1808 107),(R Z5839 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2635 u52 52),Z7579,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3875⟩,⟨⟨Z794,(R Z5274 u120 120),Z794,Z794⟩,⟨(R u7 Z1992 7),(R Z6791 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),(R Z7844 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4324 u100 100)⟩,⟨⟨(R u7 Z1132 7),Z5598,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2226 107),(R Z6903 u82 82),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3353,Z4623⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4631,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1146 7),(R Z5605 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2238 107),Z6920,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3385⟩,⟨⟨Z295,(R Z4849 u76 76),Z295,Z295⟩,⟨(R u93 Z1591 93),Z5710,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2451 u127 127),Z7274,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3707⟩,⟨⟨Z555,(R Z5009 u120 120),Z555,Z555⟩,⟨Z1823,(R (R Z5847 u117 117) u120 120),Z1823,Z1823⟩,⟨Z2651,(R Z7603 u52 52),Z2651,Z2651⟩,Z3880⟩,⟨⟨(R Z805 u76 76),(R Z5288 u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u71 Z2010 71),(R Z6799 u82 82),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2955 121),(R Z4355 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4683 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1197,Z5633,Z1197,Z1197⟩,⟨(R u107 Z2271 107),(R (R Z6957 u52 52) u82 82),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3458⟩,⟨⟨(R u71 Z329 71),(R (R Z4879 u76 76) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u92 Z1651 92),(R Z5740 u120 120),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2489,(R Z7421 u52 52),Z2489,Z2489⟩,Z3758⟩,⟨⟨Z676,(R Z5038 u117 117),Z676,Z676⟩,⟨Z1898,(R Z6397 u82 82),Z1898,Z1898⟩,⟨(R Z2743 u61 61),Z7639,(R Z2743 u61 61),(R Z2743 u61 61)⟩,(R Z3990 u76 76)⟩,⟨⟨(R u20 Z926 20),Z5435,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2049,Z6821,Z2049,Z2049⟩,(R u121 Z3048 121),Z4462⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4771 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1363 u28 28),(R (R Z5659 u100 100) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2346 u125 125),Z7012,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3601⟩,⟨⟨(R u71 Z361 71),(R (R Z4901 u76 76) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1712,(R Z5770 u117 117),Z1712,Z1712⟩,⟨(R u57 Z2512 57),(R Z7484 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3803⟩,⟨⟨(R u7 Z719 7),Z5239,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1946,Z6727,Z1946,Z1946⟩,⟨(R u126 Z2818 126),(R Z7728 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4055⟩,⟨⟨Z1023,Z5466,Z1023,Z1023⟩,⟨(R u121 Z2117 121),Z6855,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3118 u122 122),(R (R Z4500 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4826 u76 76) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5687 u100 100),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 Z2386 126),(R Z7207 u82 82),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3645⟩,⟨⟨(R u74 Z473 74),Z4986,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R Z1760 u100 100),Z5821,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2592,(R Z7548 u82 82),Z2592,Z2592⟩,Z3858⟩,⟨⟨Z764,Z5261,Z764,Z764⟩,⟨Z1971,Z6772,Z1971,Z1971⟩,⟨Z2888,(R Z7815 u52 52),Z2888,Z2888⟩,(R Z4208 u100 100)⟩,⟨⟨Z1101,(R Z5504 u117 117),Z1101,Z1101⟩,⟨(R u74 Z2177 74),Z6871,(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u126 Z3303 126),Z4562⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4640 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1161 71),Z5611,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,Z6926,Z2242,Z2242⟩,Z3425⟩,⟨⟨(R u7 Z302 7),(R (R Z4855 u76 76) u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1609,Z5715,Z1609,Z1609⟩,⟨Z2463,(R Z7288 u52 52),Z2463,Z2463⟩,Z3713⟩,⟨⟨Z599,Z5015,Z599,Z599⟩,⟨Z1831,(R (R Z5857 u117 117) u120 120),Z1831,Z1831⟩,⟨Z2663,(R Z7610 u52 52),Z2663,Z2663⟩,Z3884⟩,⟨⟨(R Z809 u76 76),(R Z5294 u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u71 Z2018 71),(R (R Z6804 u52 52) u82 82),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 (R u57 Z2966 57) 62),Z4426⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4703,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1222,Z5638,Z1222,Z1222⟩,⟨Z2295,Z6975,Z2295,Z2295⟩,Z3501⟩,⟨⟨(R u71 Z333 71),(R Z4884 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u1 Z1674 1),Z5745,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2497,Z7457,Z2497,Z2497⟩,Z3763⟩,⟨⟨Z680,(R Z5043 u117 117),Z680,Z680⟩,⟨(R Z1920 u117 117),(R Z6525 u52 52),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2774 62),Z7706,(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R Z964 u84 84),(R Z5444 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2071,(R Z6827 u52 52),Z2071,Z2071⟩,Z3071,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4777 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u92 Z1372 92),(R Z5665 u100 100),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u62 Z2356 62),Z7024,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3613⟩,⟨⟨(R u71 Z366 71),Z4929,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1726,(R Z5776 u120 120),Z1726,Z1726⟩,⟨(R u121 Z2541 121),(R Z7497 u82 82),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3809⟩,⟨⟨(R u71 Z733 71),Z5245,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1950,Z6749,Z1950,Z1950⟩,⟨(R u63 Z2827 63),(R Z7792 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4079⟩,⟨⟨(R u93 Z1060 93),Z5471,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6859,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),Z4514⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4832 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u62 Z1516 62),(R Z5691 u100 100),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2393 126),Z7219,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3658⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z4992 u100 100),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R Z1764 u100 100),Z5826,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z7553 u82 82),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,Z3862⟩,⟨⟨Z774,(R Z5265 u120 120),Z774,Z774⟩,⟨Z1975,Z6782,Z1975,Z1975⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7825 u52 52),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,Z4231⟩,⟨⟨Z1112,(R Z5590 u100 100),Z1112,Z1112⟩,⟨(R u107 Z2217 107),(R Z6876 u52 52),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3322,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4655,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1169 71),Z5615,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2256,Z6931,Z2256,Z2256⟩,Z3437⟩,⟨⟨(R u71 Z319 71),(R Z4861 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5728 u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2478 u64 64),(R Z7398 u82 82),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3737⟩,⟨⟨Z632,Z5029,Z632,Z632⟩,⟨(R Z1842 u52 52),(R Z5866 u120 120),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7616 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3947⟩,⟨⟨(R u65 Z849 65),(R Z5300 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2023 71),Z6810,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u63 (R u57 Z3019 57) 63),Z4438⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4722 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1232 u120 120),Z5645,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2319 u61 61),Z6979,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3524⟩,⟨⟨(R u7 Z337 7),(R (R Z4890 u76 76) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1694 65),Z5761,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2501,Z7464,Z2501,Z2501⟩,Z3778⟩,⟨⟨(R u74 Z691 74),Z5212,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1924,Z6716,Z1924,Z1924⟩,⟨(R u62 Z2783 62),Z7713,(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R Z4023 u76 76)⟩,⟨⟨(R u20 Z971 20),(R Z5449 u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6834,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z4489 u100 100)⟩⟩,⟨⟨⟨Z163,(R Z4782 u76 76),Z163,Z163⟩,⟨(R u92 Z1376 92),(R (R Z5669 u100 100) u120 120),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u62 Z2364 62),(R Z7029 u52 52),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3617⟩,⟨⟨(R u71 Z370 71),Z4958,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1743,Z5781,Z1743,Z1743⟩,⟨(R Z2556 u117 117),(R Z7515 u82 82),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3827⟩,⟨⟨(R u71 Z742 71),(R Z5251 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1955,Z6755,Z1955,Z1955⟩,⟨(R u63 Z2836 63),(R Z7801 u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4103⟩,⟨⟨Z1078,(R Z5484 u117 117),Z1078,Z1078⟩,⟨Z2157,Z6863,Z2157,Z2157⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z4528⟩⟩,⟨⟨⟨Z270,(R Z4836 u76 76),Z270,Z270⟩,⟨(R u63 Z1560 63),(R Z5696 u100 100),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u63 Z2415 63),(R Z7225 u52 52),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3671⟩,⟨⟨Z496,(R (R Z4998 u100 100) u117 117),Z496,Z496⟩,⟨(R Z1790 u43 43),(R (R Z5832 u117 117) u120 120),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2632,(R (R Z7562 u52 52) u82 82),Z2632,Z2632⟩,Z3868⟩,⟨⟨Z780,Z5271,Z780,Z780⟩,⟨(R u7 Z1986 7),Z6788,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2936 57),Z7834,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4321 u100 100)⟩,⟨⟨(R Z1126 u94 94),(R (R Z5594 u100 100) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u107 Z2223 107),Z6880,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3335,(R Z4578 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4666,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1182,(R Z5628 u117 117),Z1182,Z1182⟩,⟨Z2260,(R Z6944 u52 52),Z2260,Z2260⟩,Z3452⟩,⟨⟨(R u71 Z324 71),(R Z4866 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u92 Z1639 92),(R Z5734 u117 117),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨Z2485,Z7412,Z2485,Z2485⟩,Z3750⟩,⟨⟨Z652,(R Z5033 u120 120),Z652,Z652⟩,⟨Z1879,Z6025,Z1879,Z1879⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z7625 u52 52),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,(R Z3963 u120 120)⟩,⟨⟨(R u20 Z868 20),(R Z5308 u117 117),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z2042,Z6815,Z2042,Z2042⟩,(R u63 (R u57 Z3031 57) 63),Z4448⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4745 u76 76),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1355,(R Z5653 u100 100),Z1355,Z1355⟩,⟨Z2339,Z6988,Z2339,Z2339⟩,Z3531⟩,⟨⟨(R u7 Z341 7),(R (R Z4895 u76 76) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1701 65),(R Z5765 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2505,(R Z7472 u52 52),Z2505,Z2505⟩,Z3786⟩,⟨⟨(R u7 Z710 7),Z5220,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1931,Z6723,Z1931,Z1931⟩,⟨(R u62 Z2790 62),Z7723,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4035 u76 76) u117 117)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5456,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u57 Z2093 57),Z6838,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3114,(R Z4495 u100 100)⟩⟩,⟨⟨⟨Z194,(R Z4805 u76 76),Z194,Z194⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z5682 u100 100),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u126 Z2377 126),Z7193,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3633⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4981,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1756,Z5817,Z1756,Z1756⟩,⟨Z2585,(R Z7539 u82 82),Z2585,Z2585⟩,Z3831⟩,⟨⟨(R u71 Z749 71),(R (R Z5255 u100 100) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1962,Z6760,Z1962,Z1962⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7808,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4195⟩,⟨⟨Z1087,(R Z5490 u117 117),Z1087,Z1087⟩,⟨(R Z2162 u10 10),(R Z6867 u52 52),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4542 u120 120)⟩⟩,⟨⟨⟨Z291,(R (R Z4843 u76 76) u100 100),Z291,Z291⟩,⟨(R u93 Z1580 93),(R (R (R Z5702 u100 100) u117 117) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2431,(R Z7263 u52 52),Z2431,Z2431⟩,Z3677⟩,⟨⟨(R u107 Z538 107),Z5004,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1814 u100 100),(R Z5840 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2638 u52 52),Z7581,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3876⟩,⟨⟨Z798,Z5275,Z798,Z798⟩,⟨(R u7 Z1993 7),Z6792,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),(R Z7848 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4339⟩,⟨⟨(R u7 Z1135 7),Z5600,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2228 107),Z6905,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3372,Z4624⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4635 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1148 7),Z5606,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2239 107),Z6921,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3386⟩,⟨⟨Z296,(R Z4851 u76 76),Z296,Z296⟩,⟨(R Z1604 u127 127),Z5711,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2454,Z7275,Z2454,Z2454⟩,Z3708⟩,⟨⟨Z564,Z5010,Z564,Z564⟩,⟨Z1825,(R Z5848 u117 117),Z1825,Z1825⟩,⟨Z2656,Z7605,Z2656,Z2656⟩,Z3881⟩,⟨⟨(R Z806 u76 76),(R Z5289 u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u71 Z2012 71),(R Z6801 u82 82),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2956 121),(R Z4359 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4695 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1200 20),(R Z5634 u117 117),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u107 Z2274 107),Z6965,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3469⟩,⟨⟨(R u71 Z330 71),(R (R Z4880 u76 76) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1656 u94 94),Z5741,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2490,Z7439,Z2490,Z2490⟩,Z3759⟩,⟨⟨(R Z677 u10 10),(R Z5039 u120 120),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1899,Z6445,Z1899,Z1899⟩,⟨(R Z2744 u61 61),Z7663,(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R Z3991 u76 76)⟩,⟨⟨Z943,Z5436,Z943,Z943⟩,⟨Z2052,Z6822,Z2052,Z2052⟩,(R u121 (R u107 Z3058 107) 121),(R Z4469 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4772 u76 76) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1364 u28 28),(R (R Z5660 u100 100) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2348,(R Z7014 u52 52),Z2348,Z2348⟩,Z3602⟩,⟨⟨(R u71 Z362 71),(R Z4925 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1715,(R Z5771 u120 120),Z1715,Z1715⟩,⟨(R u57 Z2515 57),(R Z7488 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3805⟩,⟨⟨(R u7 Z722 7),Z5240,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1947,Z6728,Z1947,Z1947⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7732 u52 52),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4063⟩,⟨⟨(R Z1044 u29 29),Z5467,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 Z2119 121),Z6856,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 Z3191 62),(R (R Z4502 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4827 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5688 u100 100),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u126 Z2388 126),(R Z7211 u82 82),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3647⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4987 u117 117),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R Z1761 u100 100),Z5823,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2598,(R Z7549 u82 82),Z2598,Z2598⟩,Z3859⟩,⟨⟨Z765,Z5262,Z765,Z765⟩,⟨Z1972,(R Z6777 u52 52),Z1972,Z1972⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7817 u52 52),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z4210⟩,⟨⟨Z1102,(R Z5506 u120 120),Z1102,Z1102⟩,⟨(R u74 Z2180 74),(R Z6872 u52 52),(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u126 Z3306 126),Z4563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1163 71),Z5612,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2253,Z6928,Z2253,Z2253⟩,Z3427⟩,⟨⟨(R u7 Z308 7),(R (R Z4856 u76 76) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1614,Z5725,Z1614,Z1614⟩,⟨Z2472,Z7337,Z2472,Z2472⟩,Z3715⟩,⟨⟨(R Z620 u29 29),(R Z5017 u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1833,(R Z5858 u117 117),Z1833,Z1833⟩,⟨Z2665,Z7613,Z2665,Z2665⟩,Z3885⟩,⟨⟨(R Z810 u76 76),(R Z5295 u120 120),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u71 Z2019 71),Z6806,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 (R u57 Z2970 57) 62),Z4427⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4704,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1229 u84 84),(R Z5639 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2297,Z6976,Z2297,Z2297⟩,Z3503⟩,⟨⟨Z334,(R (R Z4885 u76 76) u117 117),Z334,Z334⟩,⟨(R u1 Z1675 1),(R (R Z5747 u117 117) u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2498,(R Z7459 u52 52),Z2498,Z2498⟩,Z3764⟩,⟨⟨(R u74 Z683 74),Z5049,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1921 u117 117),Z6529,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2777 62),Z7707,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4010 u76 76)⟩,⟨⟨(R Z966 u84 84),(R Z5446 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6830,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,(R (R Z3092 u52 52) u64 64),(R Z4475 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4778 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u92 Z1373 92),(R Z5666 u100 100),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u62 Z2358 62),(R Z7025 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3614⟩,⟨⟨(R u71 Z367 71),Z4930,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1729,Z5777,Z1729,Z1729⟩,⟨(R u121 Z2542 121),(R (R Z7499 u52 52) u82 82),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3823⟩,⟨⟨(R u71 Z736 71),(R Z5247 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1951,(R Z6750 u82 82),Z1951,Z1951⟩,⟨(R u63 Z2830 63),Z7798,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4083⟩,⟨⟨(R Z1072 u117 117),Z5481,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2126 121),Z6860,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3201 126),Z4523⟩⟩,⟨⟨⟨Z247,(R Z4833 u76 76),Z247,Z247⟩,⟨(R u62 Z1520 62),(R Z5693 u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2394 126),Z7222,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3663⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z4995 u100 100),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1765,(R Z5828 u117 117),Z1765,Z1765⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z7557 u82 82),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z3863⟩,⟨⟨Z775,Z5266,Z775,Z775⟩,⟨Z1976,Z6784,Z1976,Z1976⟩,⟨(R (R Z2904 u52 52) u64 64),Z7827,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z4235⟩,⟨⟨Z1118,(R Z5591 u100 100),Z1118,Z1118⟩,⟨(R u107 Z2219 107),Z6877,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3325,Z4571⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4659 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1171 71),Z5625,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2257,Z6934,Z2257,Z2257⟩,Z3439⟩,⟨⟨(R u71 Z320 71),(R Z4862 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5729 u120 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2480 u64 64),(R Z7400 u82 82),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3738⟩,⟨⟨(R u93 Z635 93),Z5030,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1843 u52 52),(R (R Z5869 u117 117) u120 120),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7618,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3951⟩,⟨⟨(R u65 Z853 65),Z5301,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2030,Z6811,Z2030,Z2030⟩,(R u57 Z3020 57),Z4439⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4739 u76 76) u100 100),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5647 u117 117) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2320 u61 61),Z6984,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3527⟩,⟨⟨(R u7 Z338 7),(R (R Z4891 u76 76) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1695 65),Z5762,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2502,(R Z7466 u52 52),Z2502,Z2502⟩,Z3780⟩,⟨⟨(R Z702 u94 94),Z5214,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1925,(R Z6717 u82 82),Z1925,Z1925⟩,⟨(R u62 Z2786 62),Z7714,(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R Z4026 u76 76)⟩,⟨⟨(R u20 Z973 20),(R (R Z5450 u100 100) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2083,Z6835,Z2083,Z2083⟩,(R u92 Z3104 92),(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4801 u76 76) u100 100),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1393 u89 89),(R Z5670 u100 100),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u62 Z2365 62),(R Z7032 u52 52),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3618⟩,⟨⟨(R u1 Z398 1),Z4959,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1744,(R (R Z5783 u117 117) u120 120),Z1744,Z1744⟩,⟨Z2560,(R Z7518 u82 82),Z2560,Z2560⟩,Z3828⟩,⟨⟨(R u71 Z745 71),(R Z5252 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1956,Z6756,Z1956,Z1956⟩,⟨(R u63 Z2839 63),Z7804,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4107 u117 117)⟩,⟨⟨Z1079,(R Z5485 u120 120),Z1079,Z1079⟩,⟨(R Z2159 u10 10),Z6864,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u63 Z3230 63),Z4530⟩⟩,⟨⟨⟨Z288,(R (R Z4838 u76 76) u100 100),Z288,Z288⟩,⟨(R u63 Z1571 63),(R (R Z5698 u100 100) u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2423 u43 43),Z7227,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3672⟩,⟨⟨(R Z515 u43 43),(R (R Z4999 u100 100) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1791 u43 43),(R Z5833 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2633,(R Z7563 u82 82),Z2633,Z2633⟩,Z3873⟩,⟨⟨Z783,Z5272,Z783,Z783⟩,⟨(R u7 Z1987 7),Z6789,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),(R Z7838 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4322 u100 100)⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R (R Z5595 u100 100) u120 120),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u107 Z2224 107),(R Z6881 u52 52),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3337,(R Z4579 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4675,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1191,(R Z5629 u120 120),Z1191,Z1191⟩,⟨Z2261,Z6945,Z2261,Z2261⟩,Z3454⟩,⟨⟨(R u71 Z326 71),(R Z4876 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1642,(R Z5735 u120 120),Z1642,Z1642⟩,⟨Z2486,Z7416,Z2486,Z2486⟩,Z3754⟩,⟨⟨Z654,Z5034,Z654,Z654⟩,⟨Z1893,Z6057,Z1893,Z1893⟩,⟨Z2735,Z7627,Z2735,Z2735⟩,Z3967⟩,⟨⟨(R u20 Z877 20),(R Z5310 u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2044,(R Z6816 u52 52),Z2044,Z2044⟩,(R u57 Z3033 57),Z4451⟩⟩,⟨⟨⟨Z88,(R Z4746 u76 76),Z88,Z88⟩,⟨Z1358,(R Z5656 u100 100),Z1358,Z1358⟩,⟨(R Z2342 u125 125),Z6991,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3534⟩,⟨⟨(R u7 Z342 7),(R Z4896 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1703 65),Z5766,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2506,(R Z7477 u52 52),Z2506,Z2506⟩,Z3787⟩,⟨⟨(R u7 Z713 7),(R Z5235 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1936,Z6724,Z1936,Z1936⟩,⟨(R u62 Z2792 62),(R Z7725 u52 52),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4038 u76 76) u120 120)⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z5460 u117 117),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u57 Z2100 57),Z6849,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u92 Z3115 92),(R Z4496 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4809 u76 76) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 (R (R Z1445 u76 76) u84 84) 92),(R (R Z5683 u100 100) u117 117),(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u92 (R (R Z1445 u76 76) u84 84) 92)⟩,⟨(R u126 Z2380 126),(R Z7200 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3635⟩,⟨⟨(R u65 Z424 65),Z4983,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1757,Z5818,Z1757,Z1757⟩,⟨(R Z2586 u52 52),(R Z7541 u82 82),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3832⟩,⟨⟨(R u71 Z751 71),(R Z5256 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1966,Z6761,Z1966,Z1966⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7810 u52 52),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z4203⟩,⟨⟨Z1088,Z5492,Z1088,Z1088⟩,⟨(R u74 Z2166 74),Z6868,(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4543 u120 120)⟩⟩,⟨⟨⟨Z292,(R (R (R Z4845 u76 76) u100 100) u117 117),Z292,Z292⟩,⟨(R u93 Z1581 93),(R (R Z5703 u100 100) u117 117),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u107 Z2432 107),Z7265,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3689⟩,⟨⟨(R Z540 u76 76),Z5005,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1819,Z5841,Z1819,Z1819⟩,⟨Z2642,Z7584,Z2642,Z2642⟩,Z3877⟩,⟨⟨Z799,Z5285,Z799,Z799⟩,⟨(R u7 Z1995 7),(R Z6794 u82 82),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),(R Z7851 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4340⟩,⟨⟨(R u7 Z1137 7),Z5601,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2232 107),Z6906,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3376,Z4626⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24985 ok24985)
