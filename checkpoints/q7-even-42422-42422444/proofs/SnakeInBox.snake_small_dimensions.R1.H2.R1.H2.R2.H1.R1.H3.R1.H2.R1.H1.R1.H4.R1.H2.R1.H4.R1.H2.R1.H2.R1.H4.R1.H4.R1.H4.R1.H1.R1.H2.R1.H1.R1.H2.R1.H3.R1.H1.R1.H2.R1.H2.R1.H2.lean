import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s26990 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7527082315773431414812) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 8855473082258443518004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713566560397) (lf 1130534358286712852) (lf 112713566560397) (lf 112713566560397)) (lf 132507124760752)) (node (node (lf 81000834017446539126980612) (lf 6862963506918730334248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 1008911876761583680) (lf 97318390292621) (lf 97318390292621)) (node (lf 9002984002601856041108) (lf 1130525565012131902) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227913)) (node (node (lf 14295408787) (lf 8486511172588747358248) (lf 14295408787) (lf 14295408787)) (node (lf 134152566751380) (lf 8486511196778003169364) (lf 134152566751380) (lf 134152566751380)) (node (lf 69825498701911) (lf 8191327223218675843084) (lf 69825498701911) (lf 69825498701911)) (lf 3457381)) (node (node (lf 1302683) (lf 1035922480751755308) (lf 1302683) (lf 1302683)) (node (lf 1026937276964839618) (lf 1035951066711900256) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1071983720075411622) (lf 972874283515314224) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 963869285364187188))) (node (node (node (lf 1335443) (lf 8265006121918684200988) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 102261695660090) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731143) (lf 1130507970409906202) (lf 7449731143) (lf 7449731143)) (lf 2056403)) (node (node (lf 253963) (lf 810740297943646248) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 1080969472141819968) (lf 4228243499) (lf 4228243499)) (node (lf 119311441649815) (lf 1130525565817438282) (lf 119311441649815) (lf 119311441649815)) (lf 3162395)) (node (node (lf 1237139) (lf 1080956278002286632) (lf 1237139) (lf 1237139)) (node (lf 171528109326376) (lf 1080980467258097748) (lf 171528109326376) (lf 171528109326376)) (node (lf 122609909481630) (lf 693636812966674454) (lf 122609909481630) (lf 122609909481630)) (lf 3457393)) (node (node (lf 12953297041) (lf 8412580087702768582708) (lf 12953297041) (lf 12953297041)) (node (lf 5436399685) (lf 1080990361923174502) (lf 5436399685) (lf 5436399685)) (node (lf 7047258153) (lf 972886378143219782) (lf 7047258153) (lf 7047258153)) (lf 1008911876090232843))) (node (node (node (lf 13221568645) (lf 954848888949997596) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128457) (lf 918839883140268096) (lf 57727649128457) (lf 57727649128457)) (node (lf 7584096337) (lf 137999715991588) (lf 7584096337) (lf 7584096337)) (lf 7986798679)) (node (node (lf 5435957261) (lf 864783493472190504) (lf 5435957261) (lf 5435957261)) (node (lf 91882494649641645491159056) (lf 1026932871938129996) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8120901719) (lf 8191029983444245594120) (lf 8120901719) (lf 8120901719)) (lf 3178801)) (node (node (lf 118757323341960) (lf 7896071249239915102252) (lf 118757323341960) (lf 118757323341960)) (node (lf 12953575611) (lf 9150621006130030886998) (lf 12953575611) (lf 12953575611)) (node (lf 15504007363) (lf 8191264180520473935898) (lf 15504007363) (lf 15504007363)) (lf 3383707)) (node (node (lf 11476983971) (lf 8412670159695316156468) (lf 11476983971) (lf 11476983971)) (node (lf 7047159889) (lf 1130496974085505032) (lf 7047159889) (lf 7047159889)) (lf 1957999) (lf 126452897726554))) (node (node (node (lf 1630343) (lf 1080949679992815644) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 8265105220901695832128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 1130517867088445482) (lf 6107619411) (lf 6107619411)) (lf 16779215084)) (node (node (lf 1812127763) (lf 8412670153098246389800) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 1035940072937799756) (lf 3959857203) (lf 3959857203)) (node (lf 6376087579) (lf 936823496263729160) (lf 6376087579) (lf 6376087579)) (lf 3195211)) (node (node (lf 1286173) (lf 1026915279752085548) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 125352782102618) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 8781623046772594769956) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1116978478555529244)) (node (node (lf 99517413499043) (lf 98963160776756) (lf 99517413499043) (lf 99517413499043)) (node (lf 99740291233317385788735498) (lf 1130496974353940492) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16108085454) (lf 7527028272577902870556)))) (node (node (node (node (lf 548871) (lf 8412526031313100505116) (lf 548871) (lf 548871)) (node (lf 88859811084653856798556166) (lf 9150666023434607001652) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062963875027697804) (lf 1130496975025029142) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 811059)) (node (node (lf 112710479093893) (lf 8264916056523206393896) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577765) (lf 8486529200181396406336) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232775721043) (lf 1130517868833275972) (lf 52232775721043) (lf 52232775721043)) (lf 3244301)) (node (node (lf 14295474325) (lf 1008898683964227624) (lf 14295474325) (lf 14295474325)) (node (lf 12013854871) (lf 1008922873220038740) (lf 12013854871) (lf 12013854871)) (node (lf 69825364451359) (lf 7969732111551181389844) (lf 69825364451359) (lf 69825364451359)) (lf 3457383)) (node (node (lf 10671579287) (lf 1080958477025542188) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276964839556) (lf 1080987063388291168) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129454243941) (lf 7969885260326791331908) (lf 62129454243941) (lf 62129454243941)) (lf 1116991672695062580))) (node (node (node (lf 1089541) (lf 9150449837458353291292) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 8855446063959214129210) (lf 57727649128487) (lf 57727649128487)) (node (lf 14966989007) (lf 1130517866014703642) (lf 14966989007) (lf 14966989007)) (lf 1728691)) (node (node (lf 647215) (lf 810740299017388072) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 8412670172889455689804) (lf 7449600047) (lf 7449600047)) (node (lf 9076798002144061571270) (lf 1130525566220091472) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293467)) (node (node (lf 14429642899) (lf 7822230229749414133804) (lf 14429642899) (lf 14429642899)) (node (lf 1414164371814629418) (lf 1035945568885227606) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025179345) (lf 792716004769005590) (lf 123710025179345) (lf 123710025179345)) (lf 3506547)) (node (node (lf 1843345) (lf 9150449850652492824628) (lf 1843345) (lf 1843345)) (node (lf 5973352519) (lf 1080990362862747750) (lf 5973352519) (lf 5973352519)) (node (lf 61030076604459) (lf 999910174930747466) (lf 61030076604459) (lf 61030076604459)) (lf 105562176995392))) (node (node (node (lf 11074183301) (lf 954848890023739420) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824393) (lf 9150503900445091135552) (lf 97318121824393) (lf 97318121824393)) (node (lf 132506252353743) (lf 1130507971215212582) (lf 132506252353743) (lf 132506252353743)) (lf 16577781975)) (node (node (lf 9731940489) (lf 864783494545932328) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 1117004865827717196) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120967257) (lf 6494001586253917896712) (lf 8120967257) (lf 8120967257)) (lf 3424565)) (node (node (lf 50031738740763) (lf 8486367059599694495788) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581121) (lf 1080981566769725526) (lf 1581121) (lf 1581121)) (node (lf 57731139018789) (lf 6494001601647080685604) (lf 57731139018789) (lf 57731139018789)) (lf 3506559)) (node (node (lf 8338730055520019054755) (lf 9150539922645040398388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101532535098593296452) (lf 1130512367248523272) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 69826572574799) (lf 1026943869403299936))) (node (node (node (lf 11342520453) (lf 8486511165991677591580) (lf 11342520453) (lf 11342520453)) (node (lf 102266125508770) (lf 8855401031261475225664) (lf 102266125508770) (lf 102266125508770)) (node (lf 14430134467) (lf 1130534359763107882) (lf 14430134467) (lf 14430134467)) (lf 1720444884563509310)) (node (node (lf 14161191059) (lf 963862685274521640) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 963886875604074580) (lf 12148170899) (lf 12148170899)) (node (lf 745557) (lf 8781650052977196253192) (lf 745557) (lf 745557)) (lf 3391829)) (node (node (lf 10537361557) (lf 94566456442924) (lf 10537361557) (lf 10537361557)) (node (lf 1613893) (lf 126452293746778) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 891803992664358950) (lf 61029942616103) (lf 61029942616103)) (lf 954855489039663144)) (node (node (lf 95119098552453) (lf 8412724202890844700724) (lf 95119098552453) (lf 95119098552453)) (node (lf 13826097355) (lf 1130514566540247052) (lf 13826097355) (lf 13826097355)) (lf 62129856913489) (lf 8412471988117571960860)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150395794262824747036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766243) (lf 864793389076840506) (lf 11342766243) (lf 11342766243)) (node (lf 5436465227) (lf 1130514567211335702) (lf 5436465227) (lf 5436465227)) (lf 2056437)) (node (node (lf 918820095555379332) (lf 8855211866882985787432) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1062946280693907596) (lf 1026926276613275712) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232641470535) (lf 1130514570432561222) (lf 52232641470535) (lf 52232641470535)) (lf 3260687)) (node (node (lf 117108525670533) (lf 1026913082473742376) (lf 117108525670533) (lf 117108525670533)) (node (lf 135252682358934) (lf 1035944469642133588) (lf 135252682358934) (lf 135252682358934)) (node (lf 105785658223678075989245982) (lf 8191264177221939052564) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3457387)) (node (node (lf 14966841503) (lf 8264979113515059462196) (lf 14966841503) (lf 14966841503)) (node (lf 118211393151171) (lf 1080987064327864416) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584161895) (lf 8191327254005001420868) (lf 7584161895) (lf 7584161895)) (lf 102261695397895))) (node (node (node (lf 4630585349) (lf 8265060165114212745244) (lf 4630585349) (lf 4630585349)) (node (lf 3288670245) (lf 9150620990736868098106) (lf 3288670245) (lf 3288670245)) (node (lf 16040714443) (lf 1130534358689366042) (lf 16040714443) (lf 16040714443)) (lf 2007253)) (node (node (lf 1695889) (lf 837761895707918376) (lf 1695889) (lf 1695889)) (node (lf 62125695672361) (lf 9150539935839179931724) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061472918) (lf 134704670769240) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211559)) (node (node (lf 14563860629) (lf 8486313016404165951532) (lf 14563860629) (lf 14563860629)) (node (lf 1126004372998078618) (lf 8412724221582542372950) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1859683) (lf 909809595080851478) (lf 1859683) (lf 1859683)) (lf 3424633)) (node (node (lf 1335331) (lf 8265060178308352278580) (lf 1335331) (lf 1335331)) (node (lf 5973270537) (lf 136347898544234) (lf 5973270537) (lf 5973270537)) (node (lf 1630361895557480490) (lf 999913473465630800) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1035944471588290644))) (node (node (node (lf 1105927) (lf 963856088204754972) (lf 1105927) (lf 1105927)) (node (lf 92919873962120) (lf 8265096213702441074752) (lf 92919873962120) (lf 92919873962120)) (node (lf 132506252353681) (lf 1130522264866586662) (lf 132506252353681) (lf 132506252353681)) (lf 8121147481)) (node (node (lf 1187977) (lf 7822338313941447966760) (lf 1187977) (lf 1187977)) (node (lf 132503030800529) (lf 1008918473831350348) (lf 132503030800529) (lf 132503030800529)) (node (lf 136904298930391) (lf 7305793433487435923464) (lf 136904298930391) (lf 136904298930391)) (lf 3473723)) (node (node (lf 85232590957988797898440714) (lf 8412670155297269645356) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1597507) (lf 123152416637018) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 792723701350400036) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 810733703893778460)) (node (node (lf 55528357437477) (lf 8412679166894570913844) (lf 55528357437477) (lf 55528357437477)) (node (lf 50033081294923) (lf 1130525561388253192) (lf 50033081294923) (lf 50033081294923)) (lf 110620845065368920025317422) (lf 123154363039840))) (node (node (node (lf 221195) (lf 1008892086894460956) (lf 221195) (lf 221195)) (node (lf 12483649698) (lf 1026926274868363328) (lf 12483649698) (lf 12483649698)) (node (lf 5973385237) (lf 1130517867491098672) (lf 5973385237) (lf 5973385237)) (lf 3219847)) (node (node (lf 14161240211) (lf 963862687690440744) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 1008922871206723668) (lf 12550824099) (lf 12550824099)) (node (lf 794701) (lf 8191120057635816423436) (lf 794701) (lf 794701)) (lf 3490135)) (node (node (lf 86321998758028) (lf 8486529189186280128556) (lf 86321998758028) (lf 86321998758028)) (node (lf 55531042086981) (lf 1117024657037197402) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 882798992432857130) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 92368037298216)) (node (node (lf 125905424130181) (lf 9150593965840568942644) (lf 125905424130181) (lf 125905424130181)) (node (lf 44535388921925) (lf 137998105378828) (lf 44535388921925) (lf 44535388921925)) (lf 1657386792662138960) (lf 6641602571436743295004)))) (node (node (node (node (lf 1597573) (lf 7527136358968959959068) (lf 1597573) (lf 1597573)) (node (lf 1035920284480454790) (lf 954865381624414266) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302214727) (lf 1130493676758532122) (lf 5302214727) (lf 5302214727)) (lf 2023651)) (node (node (lf 139275) (lf 7084360464600666636328) (lf 139275) (lf 139275)) (node (lf 3288719399) (lf 1080969471202246720) (lf 3288719399) (lf 3288719399)) (node (lf 103367511405016791359471638) (lf 138001997692998) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211543)) (node (node (lf 1252017190627065862) (lf 1080956277062713384) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 4362510377) (lf 1080980466318524500) (lf 4362510377) (lf 4362510377)) (node (lf 1008928926440472734) (lf 972858890352525332) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3309935)) (node (node (lf 1843359) (lf 7822284277342989189172) (lf 1843359) (lf 1843359)) (node (lf 963883583311200390) (lf 125352782151780) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584161893) (lf 1071964470836527172) (lf 7584161893) (lf 7584161893)) (lf 102263642112058))) (node (node (node (lf 4630814725) (lf 8855355975473992138780) (lf 4630814725) (lf 4630814725)) (node (lf 7046766629) (lf 102263037968442) (lf 7046766629) (lf 7046766629)) (node (lf 1712209) (lf 1130512369127571492) (lf 1712209) (lf 1712209)) (lf 8121147495)) (node (node (lf 113260302041222) (lf 837761898123837480) (lf 113260302041222) (lf 113260302041222)) (node (lf 91880723694654925561987088) (lf 8486466156383682871372) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5973401685) (lf 1130534363252768862) (lf 5973401685) (lf 5973401685)) (lf 3162411)) (node (node (lf 1220745) (lf 837764094731173932) (lf 1220745) (lf 1220745)) (node (lf 69823216705583) (lf 9150593984532266614870) (lf 69823216705583) (lf 69823216705583)) (node (lf 6913024035) (lf 1071939182069088278) (lf 6913024035) (lf 6913024035)) (lf 3187075)) (node (node (lf 11208532131) (lf 9150503893848021368884) (lf 11208532131) (lf 11208532131)) (node (lf 5436383241) (lf 1130485978969063432) (lf 5436383241) (lf 5436383241)) (node (lf 15906676941) (lf 1071975465952804952) (lf 15906676941) (lf 15906676941)) (lf 1008923973335646294))) (node (node (node (lf 581639) (lf 1008892084881145884) (lf 581639) (lf 581639)) (node (lf 32438747504683) (lf 8855392024062220468288) (lf 32438747504683) (lf 32438747504683)) (node (lf 1080987069898653840) (lf 1130500274902138922) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 136905708437720)) (node (node (lf 1712273) (lf 8486421100596199784488) (lf 1712273) (lf 1712273)) (node (lf 1080961228892078224) (lf 8855464088253328293964) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15101272277) (lf 7969885227341442498568) (lf 15101272277) (lf 15101272277)) (lf 3260743)) (node (node (lf 86871888846994) (lf 963864885371519020) (lf 86871888846994) (lf 86871888846994)) (node (lf 13624713411) (lf 1035953265466703962) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 7969903257133114802212) (lf 130307497435301) (lf 130307497435301)) (lf 1008892087498440732)) (node (node (lf 88253503491431971867082756) (lf 963869284760207412) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 58829979607107) (lf 1130485979237498892) (lf 58829979607107) (lf 58829979607107)) (lf 132507192058063) (lf 136348502573176))) (node (node (node (lf 24740957888517) (lf 1035913683316555804) (lf 24740957888517) (lf 24740957888517)) (node (lf 24741897609229) (lf 1116998268757950528) (lf 24741897609229) (lf 24741897609229)) (node (lf 117112149942421) (lf 1130534360165761072) (lf 117112149942421) (lf 117112149942421)) (lf 3482023)) (node (node (lf 10182836931262867980292) (lf 1080956277062582312) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557072917) (lf 1080980466318393428) (lf 3557072917) (lf 3557072917)) (node (lf 630813) (lf 7969885229540465754124) (lf 630813) (lf 630813)) (lf 3514795)) (node (node (lf 6375596059) (lf 1026915281496997932) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 1026943867457142880) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143297191) (lf 999892582744703018) (lf 131407143297191) (lf 131407143297191)) (lf 94566456066055)) (node (node (lf 6641602578041397330052) (lf 8855464075059188760628) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5167996941) (lf 1130500273425743892) (lf 5167996941) (lf 5167996941)) (lf 132507057660081) (lf 8264916049926136627228))))) (node (node (node (node (node (lf 286725) (lf 7822230220953321111580) (lf 286725) (lf 286725)) (node (lf 8412526040113757855876) (lf 9150620987438333214772) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 114912724033677) (lf 1130488178931875862) (lf 114912724033677) (lf 114912724033677)) (lf 132506990543024)) (node (node (lf 95118293082253) (lf 7084324435803647606824) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577771) (lf 8855446067257749012544) (lf 130304007577771) (lf 130304007577771)) (node (lf 1098995421161226388) (lf 138001460822078) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293449)) (node (node (lf 99516339626131) (lf 1008898682622050344) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098977826827436180) (lf 1008922871877861460) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825498701855) (lf 972854492306014220) (lf 69825498701855) (lf 69825498701855)) (lf 3359079)) (node (node (lf 1302679) (lf 1080958476085968940) (lf 1302679) (lf 1302679)) (node (lf 954875284410613892) (lf 8855473106447699329120) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1108012517094375590) (lf 999895881279586352) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 98965106933812))) (node (node (node (lf 1597587) (lf 8412580074508629049372) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 1080966172667232314) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449862223) (lf 1130511268944838682) (lf 7449862223) (lf 7449862223)) (lf 2056371)) (node (node (lf 385035) (lf 8264952085320225423400) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 1116998269160849472) (lf 7449468971) (lf 7449468971)) (node (lf 122609976631495) (lf 138002266128458) (lf 122609976631495) (lf 122609976631495)) (lf 3195163)) (node (node (lf 14429642899) (lf 1116985075021316136) (lf 14429642899) (lf 14429642899)) (node (lf 171531867521064) (lf 1117009264277127252) (lf 171531867521064) (lf 171531867521064)) (node (lf 1843297) (lf 7305658333195195957270) (lf 1843297) (lf 1843297)) (lf 3482023)) (node (node (lf 15100780689) (lf 8486367063997741006900) (lf 15100780689) (lf 15100780689)) (node (lf 5973270597) (lf 1117019159479009382) (lf 5973270597) (lf 5973270597)) (node (lf 8121098345) (lf 8781650087062056714310) (lf 8121098345) (lf 8121098345)) (lf 1035933476472012864))) (node (node (node (lf 10000375941) (lf 8265096193911231774748) (lf 10000375941) (lf 10000375941)) (node (lf 7046766601) (lf 8265060184905422045248) (lf 7046766601) (lf 7046766601)) (node (lf 7583965201) (lf 1130534359360454692) (lf 7583965201) (lf 7583965201)) (lf 16712130791)) (node (node (lf 3288473609) (lf 8265006128515753967656) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766697) (lf 1035940071327088716) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510288981) (lf 6125057697579801018376) (lf 6510288981) (lf 6510288981)) (lf 3211569)) (node (node (lf 1269787) (lf 864785692495446060) (lf 1269787) (lf 1269787)) (node (lf 12953575583) (lf 1035945570495938646) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 8191291202118238208026) (lf 15504007331) (lf 15504007331)) (lf 3408255)) (node (node (lf 12013854883) (lf 8486457135990288580660) (lf 12013854883) (lf 12013854883)) (node (lf 5973352457) (lf 1130500272620437512) (lf 5973352457) (lf 5973352457)) (lf 62129856929895) (lf 7114276871))) (node (node (node (lf 1122313) (lf 1116978477548650524) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 8412679173491640680512) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430150867) (lf 1130522265135022122) (lf 14430150867) (lf 14430150867)) (lf 69826438225983)) (node (node (lf 10134659219) (lf 954855487093506088) (lf 10134659219) (lf 10134659219)) (node (lf 1482931) (lf 1080976069211586636) (lf 1482931) (lf 1482931)) (node (lf 6107521051) (lf 8191327221019652587528) (lf 6107521051) (lf 6107521051)) (lf 3260747)) (node (node (lf 15944730714125) (lf 1035922479141044268) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 126450951569498) (lf 15235342531) (lf 15235342531)) (node (lf 1099008066820014244) (lf 1071946878650482724) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 85770967695388)) (node (node (lf 125905692565667) (lf 1080962874132348980) (lf 125905692565667) (lf 125905692565667)) (node (lf 113813212455107) (lf 1130500272888872972) (lf 113813212455107) (lf 113813212455107)) (lf 131957436235982) (lf 7822176177757792567324)))) (node (node (node (node (lf 286739) (lf 8486313007608072929308) (lf 286739) (lf 286739)) (node (lf 10847144904496058220550) (lf 1080962875072053300) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1062962225558880396) (lf 1130500273559961622) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 679987)) (node (node (lf 112711552835717) (lf 8412490009113151242280) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 1026926275271098432) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775721031) (lf 1130522266879852612) (lf 52232775721031) (lf 52232775721031)) (lf 3162383)) (node (node (lf 12147925125) (lf 8486529186987256873000) (lf 12147925125) (lf 12147925125)) (node (lf 12819161239) (lf 8486529211176512684116) (lf 12819161239) (lf 12819161239)) (node (lf 69825364418639) (lf 8191120062033862934548) (lf 69825364418639) (lf 69825364418639)) (lf 3506535)) (node (node (lf 12819095707) (lf 1116987274044571692) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 1117015860944126048) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 891820485338775620) (lf 66527500755045) (lf 66527500755045)) (lf 98965107228724))) (node (node (node (lf 872488965) (lf 7822338307344378200092) (lf 872488965) (lf 872488965)) (node (lf 2751782921) (lf 1026922976736215098) (lf 2751782921) (lf 2751782921)) (node (lf 16040730831) (lf 1130522264061280282) (lf 16040730831) (lf 16040730831)) (lf 9224480056518695862450)) (node (node (lf 81605370723245044590002182) (lf 8855247895680004816936) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 8486457149184428113996) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 138002668781648) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178789)) (node (node (lf 14429708439) (lf 7896017206044386557996) (lf 14429708439) (lf 14429708439)) (node (lf 1414164371814629402) (lf 1080981565830021206) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321433) (lf 8191210135125922136086) (lf 15101321433) (lf 15101321433)) (lf 3252619)) (node (node (lf 1843393) (lf 864790092957876276) (lf 1843393) (lf 1843393)) (node (lf 7047094343) (lf 1117019159881777254) (lf 7047094343) (lf 7047094343)) (node (lf 1630363545429098570) (lf 1071967769371410506) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 963886877550231636))) (node (node (node (lf 13221666949) (lf 8855392004271011168284) (lf 13221666949) (lf 13221666949)) (node (lf 97318121808009) (lf 918839885556187200) (lf 97318121808009) (lf 97318121808009)) (node (lf 132506252353741) (lf 1130512369261789222) (lf 132506252353741) (lf 132506252353741)) (lf 2023655)) (node (node (lf 1187981) (lf 8855301938875533361192) (lf 1187981) (lf 1187981)) (node (lf 132504104607917) (lf 112158642487372) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709622509781) (lf 747672311913824264) (lf 123709622509781) (lf 123709622509781)) (lf 3178809)) (node (node (lf 85231410240267290920763402) (lf 864785693569187884) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592305) (lf 1117010363788755030) (lf 4362592305) (lf 4362592305)) (node (lf 1603338648727339076) (lf 747687705076613156) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 116557292929035)) (node (node (lf 1351717) (lf 954862085505450036) (lf 1351717) (lf 1351717)) (node (lf 12101532535097922191368) (lf 1130514566271811592) (lf 12101532535097922191368) (lf 12101532535097922191368)) (lf 69826438324327) (lf 1035951068658057312))) (node (node (node (lf 11342585993) (lf 1008892085552283676) (lf 11342585993) (lf 11342585993)) (node (lf 11544125602) (lf 9150548936441364922432) (lf 11544125602) (lf 11544125602)) (node (lf 14430134419) (lf 1130507971886301232) (lf 14430134419) (lf 14430134419)) (lf 1720444884026638398)) (node (node (lf 10403111059) (lf 8265105207707556298792) (lf 10403111059) (lf 10403111059)) (node (lf 1532083) (lf 8855401042256591503444) (lf 1532083) (lf 1532083)) (node (lf 745549) (lf 675616916899020812) (lf 745549) (lf 745549)) (lf 3359063)) (node (node (lf 10537361549) (lf 8412724198492798189612) (lf 10537361549) (lf 10537361549)) (node (lf 5704884293) (lf 131948912394330) (lf 5704884293) (lf 5704884293)) (node (lf 57731273252903) (lf 8191327237512327004198) (lf 57731273252903) (lf 57731273252903)) (lf 963862688294420520)) (node (node (lf 125905692598437) (lf 8486511179185817124916) (lf 125905692598437) (lf 125905692598437)) (node (lf 13691871426) (lf 1130517865075179532) (lf 13691871426) (lf 13691871426)) (lf 62129856913457) (lf 8486258964412544385052)))) (node (node (node (node (lf 1106053) (lf 7822257242551085383708) (lf 1106053) (lf 1106053)) (node (lf 127004935774371) (lf 8265006138411358617658) (lf 127004935774371) (lf 127004935774371)) (node (lf 5436465223) (lf 1130517865746268182) (lf 5436465223) (lf 5436465223)) (lf 2007267)) (node (node (lf 918828891648401540) (lf 9150359772062875484200) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1062944631225090188) (lf 1035933474525855808) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232641372183) (lf 1130517868967493702) (lf 52232641372183) (lf 52232641372183)) (lf 3293455)) (node (node (lf 117110136348821) (lf 1035920280386322472) (lf 117110136348821) (lf 117110136348821)) (node (lf 135251876954262) (lf 8855473099850629562452) (lf 135251876954262) (lf 135251876954262)) (node (lf 123710025162959) (lf 7969930269934786052116) (lf 123710025162959) (lf 123710025162959)) (lf 3162479)) (node (node (lf 1302685) (lf 837768493851426868) (lf 1302685) (lf 1302685)) (node (lf 127007486173379) (lf 1117015861346893920) (lf 127007486173379) (lf 127007486173379)) (node (lf 8121032807) (lf 972885278631592004) (lf 8121032807) (lf 8121032807)) (lf 102263641948218))) (node (node (node (lf 1409392645) (lf 8412634117704157593628) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 1035930177333149754) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 1130494776941264932) (lf 14966972615) (lf 14966972615)) (lf 2007221)) (node (node (lf 1302663) (lf 8486340035802906968104) (lf 1302663) (lf 1302663)) (node (lf 62126769446957) (lf 954875279644983372) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798001593970114710) (lf 138003205652568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227943)) (node (node (lf 1237129) (lf 810742498040643628) (lf 1237129) (lf 1237129)) (node (lf 1126002723126591642) (lf 8486511197877514797142) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6913040483) (lf 936831192845123606) (lf 6913040483) (lf 6913040483)) (lf 3449251)) (node (node (lf 2617548835) (lf 8412634130898297126964) (lf 2617548835) (lf 2617548835)) (node (lf 7047012361) (lf 1117024657439916144) (lf 7047012361) (lf 7047012361)) (node (lf 16175177957) (lf 8781650092559614853200) (lf 16175177957) (lf 16175177957)) (lf 1117009264881107028))) (node (node (node (lf 73735) (lf 8265105201110486532124) (lf 73735) (lf 73735)) (node (lf 96768366002312) (lf 8412670166292385923136) (lf 96768366002312) (lf 96768366002312)) (node (lf 1080987069898670284) (lf 1130525563401519142) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 8121032793)) (node (node (lf 11879456905) (lf 918826689000734760) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607889) (lf 8855446073854818779212) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101272279) (lf 7969876220142187741192) (lf 15101272279) (lf 15101272279)) (lf 3277119)) (node (node (lf 85232590957989897410068490) (lf 963864884297777196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 1080987063388209242) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727093284) (lf 7969849213937586257956) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 954848891969896476)) (node (node (lf 55528894308389) (lf 8486466143189543338036) (lf 55528894308389) (lf 55528894308389)) (node (lf 50032947060803) (lf 134699302060040) (lf 50032947060803) (lf 50032947060803)) (lf 110621361578709332567638062) (lf 1117019160485757030))) (node (node (node (lf 352267) (lf 8486529180390187106332) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 1035933474257322048) (lf 1417261) (lf 1417261)) (node (lf 5704818709) (lf 1130522265537675312) (lf 5704818709) (lf 5704818709)) (lf 3252619)) (node (node (lf 7748434236364146507923) (lf 1008898681950912552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 1026937269984641108) (lf 12550824083) (lf 12550824083)) (node (lf 794653) (lf 765688909446594572) (lf 794653) (lf 794653)) (lf 3277151)) (node (node (lf 1302559) (lf 1026915280154820652) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 131949851967578) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214755541699262988326) (lf 891806191687614506) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 954857688062918700)) (node (node (lf 125906229502117) (lf 1008905281033994292) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436448843) (lf 1130534357749841932) (lf 5436448843) (lf 5436448843)) (lf 1657386792662138928) (lf 7527046286976412385308)))) (node (node (node (node (lf 1204359) (lf 7822284264148849655836) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 1008908577555562554) (lf 1384489) (lf 1384489)) (node (lf 6375989323) (lf 1130494776270176282) (lf 6375989323) (lf 6375989323)) (lf 2023635)) (node (node (lf 139271) (lf 7527082322370501181480) (lf 139271) (lf 139271)) (node (lf 4228259887) (lf 1116998268758081600) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215052822) (lf 1130534361642156102) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3227927)) (node (node (lf 10256777031044682629126) (lf 1116985074618548264) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8120705077) (lf 1117009263874359380) (lf 8120705077) (lf 8120705077)) (node (lf 123160269340830) (lf 1071938082557460500) (lf 123160269340830) (lf 123160269340830)) (lf 3375473)) (node (node (lf 1286289) (lf 7896071253637961613364) (lf 1286289) (lf 1286289)) (node (lf 1035941177349128326) (lf 9150666049822886068324) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454227497) (lf 7969930297422576746566) (lf 62129454227497) (lf 62129454227497)) (lf 963875882433953856))) (node (node (node (lf 9463472261) (lf 9150503880653881835548) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 9150666026733141884986) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965263) (lf 1130514568150859812) (lf 7583965263) (lf 7583965263)) (lf 8121147479)) (node (node (lf 1187857) (lf 7527136365566029725736) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491191848) (lf 8855401037858544992332) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 66526426882133) (lf 138004682096744) (lf 66526426882133) (lf 66526426882133)) (lf 3195179)) (node (node (lf 1777813) (lf 837764095804915756) (lf 1777813) (lf 1777813)) (node (lf 69823216705567) (lf 1008923972731666518) (lf 69823216705567) (lf 69823216705567)) (node (lf 15504023779) (lf 7969732114849716273178) (lf 15504023779) (lf 15504023779)) (lf 3219847)) (node (node (lf 11476967587) (lf 7896161325630509187124) (lf 11476967587) (lf 11476967587)) (node (lf 7047159877) (lf 1130488177992351752) (lf 7047159877) (lf 7047159877)) (node (lf 15906676909) (lf 1071978764487688286) (lf 15906676909) (lf 15906676909)) (lf 1117010364392734806))) (node (node (node (lf 1122439) (lf 1026906483659063324) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 9150539929242110165056) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 1130507971483648042) (lf 1728595) (lf 1728595)) (lf 16712106200)) (node (node (lf 14027202705) (lf 9150503887250951602216) (lf 14027202705) (lf 14027202705)) (node (lf 1080969475564863632) (lf 9150611993433217990732) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16711885013) (lf 8191246156226359771144) (lf 16711885013) (lf 16711885013)) (lf 3293511)) (node (node (lf 102265185861787) (lf 9150548925446248644652) (lf 102265185861787) (lf 102265185861787)) (node (lf 14161584323) (lf 125351439925338) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260036) (lf 7969930278730879074340) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1008892084880637963)) (node (node (lf 95119098552483) (lf 1008905279020679220) (lf 95119098552483) (lf 95119098552483)) (node (lf 99739700883462732043010058) (lf 1130488178260787212) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131957436235982) (lf 6346436651858344083484))) (node (node (node (lf 42334217805837) (lf 1080949679992946716) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 105561572720704) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 1130512370872401982) (lf 119311307415701) (lf 119311307415701)) (lf 3383707)) (node (node (lf 10182981046450943836164) (lf 1116985074618417192) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387137825643986964) (lf 1117009263874228308) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1826911) (lf 891789699013197836) (lf 1826911) (lf 1826911)) (lf 3375461)) (node (node (lf 4228112407) (lf 1035922479409578028) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 8855464099248444571744) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805189808295) (lf 891809490222497840) (lf 135805189808295) (lf 135805189808295)) (lf 94567060717612)) (node (node (lf 8412526040113757855906) (lf 9150611980239078457396) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535388872717) (lf 1130507970007253012) (lf 44535388872717) (lf 44535388872717)) (lf 132507124990160) (lf 8412490002516081475612))))) (node (node (node (node (node (lf 548869) (lf 810733700873879580) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 1116991671688314932) (lf 1368103) (lf 1368103)) (node (lf 1062963875027697860) (lf 1130493676490096662) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 974899)) (node (node (lf 112710479126669) (lf 7895981175048344272936) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119232770189) (lf 9150593972437638709312) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098997070629994644) (lf 1130534361105285182) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3178765)) (node (node (lf 117108525670547) (lf 8855446054063609479208) (lf 117108525670547) (lf 117108525670547)) (node (lf 134152566636692) (lf 8855446078252865290324) (lf 134152566636692) (lf 134152566636692)) (node (lf 69825364451415) (lf 7305586274501646270484) (lf 69825364451415) (lf 69825364451415)) (lf 3408231)) (node (node (lf 1564831) (lf 94566456573996) (lf 1564831) (lf 1564831)) (node (lf 1026932878448541828) (lf 9150621011627589025888) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1108016365720617126) (lf 7969876249829001691198) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1008905281637974068))) (node (node (node (lf 1597603) (lf 8486367050803601473564) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 1116994970223067194) (lf 3288670247) (lf 3288670247)) (node (lf 14027448523) (lf 1130512368456482842) (lf 14027448523) (lf 14027448523)) (lf 1859795)) (node (node (lf 253959) (lf 8412526037910170271784) (lf 253959) (lf 253959)) (node (lf 4228243495) (lf 954875277229064268) (lf 4228243495) (lf 4228243495)) (node (lf 118211661586583) (lf 1130534361910591562) (lf 118211661586583) (lf 118211661586583)) (lf 3244315)) (node (node (lf 1302679) (lf 6862999537914772619308) (lf 1302679) (lf 1302679)) (node (lf 1531963) (lf 1008923970718351446) (lf 1531963) (lf 1531963)) (node (lf 53332690018385) (lf 747680008495218710) (lf 53332690018385) (lf 53332690018385)) (lf 3359091)) (node (node (lf 15101075613) (lf 864790091615698996) (lf 15101075613) (lf 15101075613)) (node (lf 7047012421) (lf 126452293779558) (lf 7047012421) (lf 7047012421)) (node (lf 7584161833) (lf 1071965570348154950) (lf 7584161833) (lf 7584161833)) (lf 105562176831552))) (node (node (node (lf 11074117765) (lf 8412670146501176623132) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824421) (lf 8412634137495366893632) (lf 97318121824421) (lf 97318121824421)) (node (lf 101553901350691461298487312) (lf 1130496976098770982) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16712130775)) (node (node (lf 5435957257) (lf 8412580081105698816040) (lf 5435957257) (lf 5435957257)) (node (lf 97318390276241) (lf 112157300310092) (lf 97318390276241) (lf 97318390276241)) (node (lf 66526963769429) (lf 6493992579054663139336) (lf 66526963769429) (lf 66526963769429)) (lf 3309873)) (node (node (lf 50029725442067) (lf 8265006130714777223212) (lf 50029725442067) (lf 50029725442067)) (node (lf 12819325087) (lf 1117010363385987158) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 8191327230915257237530) (lf 1876069) (lf 1876069)) (lf 3441023)) (node (node (lf 12013887651) (lf 954862084163272756) (lf 12013887651) (lf 12013887651)) (node (lf 7047094281) (lf 1130507969201946632) (lf 7047094281) (lf 7047094281)) (lf 69826572574827) (lf 136348502523994))) (node (node (node (lf 2751602697) (lf 85770363420700) (lf 2751602697) (lf 2751602697)) (node (lf 102815948431523) (lf 8486466149786613104704) (lf 102815948431523) (lf 102815948431523)) (node (lf 14295916739) (lf 1130525563669954602) (lf 14295916739) (lf 14295916739)) (lf 1720444884563640414)) (node (node (lf 10403094675) (lf 8855392010868080934952) (lf 10403094675) (lf 10403094675)) (node (lf 12550840499) (lf 963886874530332756) (lf 12550840499) (lf 12550840499)) (node (lf 52232909840411) (lf 972852293282758664) (lf 52232909840411) (lf 52232909840411)) (lf 3293515)) (node (node (lf 1946378261) (lf 94565114265644) (lf 1946378261) (lf 1946378261)) (node (lf 15235375299) (lf 1080990361923141722) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 792724800862027814) (lf 1892455) (lf 1892455)) (lf 774711497837576199)) (node (node (lf 125906229436579) (lf 1116991671688183860) (lf 125906229436579) (lf 125906229436579)) (node (lf 113263389532354) (lf 1130507969470382092) (lf 113263389532354) (lf 113263389532354)) (lf 16040902862) (lf 756690505345335324)))) (node (node (node (node (lf 548883) (lf 810733701947621404) (lf 548883) (lf 548883)) (node (lf 10847144907794660253702) (lf 1116991672091082804) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1062963875027648652) (lf 1130507970141470742) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1666396739890462770)) (node (node (lf 112711552966797) (lf 8486276985408123666472) (lf 112711552966797) (lf 112711552966797)) (node (lf 792728653582860428) (lf 8855464081656258527296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775720983) (lf 1130525565414785092) (lf 52232775720983) (lf 52232775720983)) (lf 3211535)) (node (node (lf 14295408773) (lf 8855464068462118993960) (lf 14295408773) (lf 14295408773)) (node (lf 104465551376534) (lf 9150611997831264501844) (lf 104465551376534) (lf 104465551376534)) (node (lf 69825364418591) (lf 792714905257377812) (lf 69825364418591) (lf 69825364418591)) (lf 3391851)) (node (node (lf 12819095703) (lf 7822257255745224917044) (lf 12819095703) (lf 12819095703)) (node (lf 6912925767) (lf 123153758896224) (lf 6912925767) (lf 6912925767)) (node (lf 7047274597) (lf 909834883848290372) (lf 7047274597) (lf 7047274597)) (lf 102263641817146))) (node (node (node (lf 1409359877) (lf 7896125283639350624284) (lf 1409359877) (lf 1409359877)) (node (lf 7046766631) (lf 1035930175990972474) (lf 7046766631) (lf 7046766631)) (node (lf 13893198023) (lf 1130525562596212762) (lf 13893198023) (lf 13893198023)) (lf 2040053)) (node (node (lf 1187975) (lf 9150395800859894513704) (lf 1187975) (lf 1187975)) (node (lf 62125695688749) (lf 954875278302806092) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571222) (lf 1130534362313244752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195173)) (node (node (lf 1237141) (lf 810742496966901804) (lf 1237141) (lf 1237141)) (node (lf 1414162721943142426) (lf 1117010363385856086) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321425) (lf 882787997316579350) (lf 15101321425) (lf 15101321425)) (lf 3375481)) (node (node (lf 15101075601) (lf 7822338320538517733428) (lf 15101075601) (lf 15101075601)) (node (lf 5436399625) (lf 1117024657037197418) (lf 5436399625) (lf 5436399625)) (node (lf 1630363545429098538) (lf 8191327260602071187536) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1008922873824018516))) (node (node (node (lf 13221798021) (lf 9150539909450900865052) (lf 13221798021) (lf 13221798021)) (node (lf 792726454291169416) (lf 7896161332227578953792) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 123709085556881) (lf 1130514568285077542) (lf 123709085556881) (lf 123709085556881)) (lf 2023639)) (node (node (lf 11879456909) (lf 9150449844055423057960) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 8412724216084984234060) (lf 132503030833297) (lf 132503030833297)) (node (lf 136903762043093) (lf 792708308187611144) (lf 136903762043093) (lf 136903762043093)) (lf 3359035)) (node (node (lf 85232590831888008332066826) (lf 9150449846254446313516) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575601) (lf 1026943867054456922) (lf 12953575601) (lf 12953575601)) (node (lf 1603338648727339044) (lf 7969759141945038684196) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 123154362793995)) (node (node (lf 55528894275619) (lf 963869282344288308) (lf 55528894275619) (lf 55528894275619)) (node (lf 12101532535098593296392) (lf 1130517864806744072) (lf 12101532535098593296392) (lf 12101532535098593296392)) (lf 69826438324303) (lf 1080987064931844192))) (node (node (node (lf 756683911430455428) (lf 8855446047466539712540) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12483657899) (lf 963875881829974080) (lf 12483657899) (lf 12483657899)) (node (lf 963886882651390098) (lf 1130512369932877872) (lf 963886882651390098) (lf 963886882651390098)) (lf 3187075)) (node (node (lf 14161207443) (lf 963862686348263464) (lf 14161207443) (lf 14161207443)) (node (lf 1466531) (lf 9150548947436481200212) (lf 1466531) (lf 1466531)) (node (lf 745501) (lf 7969732107153134878732) (lf 745501) (lf 745501)) (lf 3408215)) (node (node (lf 86322065875085) (lf 8855446056262632734764) (lf 86322065875085) (lf 86322065875085)) (node (lf 6778626117) (lf 136347495776346) (lf 6778626117) (lf 6778626117)) (node (lf 61029808136231) (lf 972868785957175334) (lf 61029808136231) (lf 61029808136231)) (lf 1008898684568207400)) (node (node (lf 99517145063557) (lf 1008905279691817012) (lf 99517145063557) (lf 99517145063557)) (node (lf 13826089154) (lf 1130525561656688652) (lf 13826089154) (lf 13826089154)) (lf 62129856716849) (lf 8855193845887406506012)))) (node (node (node (node (lf 1204357) (lf 837755298638151708) (lf 1204357) (lf 1204357)) (node (lf 15503532199) (lf 864793390150582330) (lf 15503532199) (lf 15503532199)) (node (lf 6376005711) (lf 1130525562327777302) (lf 6376005711) (lf 6376005711)) (lf 2007219)) (node (node (lf 918828892453732493) (lf 774711503340535848) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1062946280693858444) (lf 8855473088855513284672) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038939215151174) (lf 1130522267014070342) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227925)) (node (node (lf 7822230220957683957892) (lf 8855473075661373751336) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135252682260630) (lf 9150621005030519259220) (lf 135252682260630) (lf 135252682260630)) (node (lf 123710025162911) (lf 8191291198819703324692) (lf 123710025162911) (lf 123710025162911)) (lf 3244399)) (node (node (lf 15100797085) (lf 9150422829054728552500) (lf 15100797085) (lf 15100797085)) (node (lf 127008023044291) (lf 8855473108646722584676) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500754985) (lf 8781623064364780814404) (lf 66527500754985) (lf 66527500754985)) (lf 102261695397899))) (node (node (node (lf 2483200005) (lf 8486421093999130017820) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128485) (lf 1080966172667363386) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040714439) (lf 1130496975964553252) (lf 16040714439) (lf 16040714439)) (lf 2023543)) (node (node (lf 1695879) (lf 837761896781660200) (lf 1695879) (lf 1695879)) (node (lf 62125695672337) (lf 963882476483821644) (lf 62125695672337) (lf 62125695672337)) (node (lf 1777753) (lf 1130534362850115672) (lf 1777753) (lf 1777753)) (lf 3260711)) (node (node (lf 1777815) (lf 9150395803058917769260) (lf 1777815) (lf 1777815)) (node (lf 1564735) (lf 1008923971389489238) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 8191327228716233981974) (lf 7181475939) (lf 7181475939)) (lf 3473785)) (node (node (lf 2885984291) (lf 8486421107193269551156) (lf 2885984291) (lf 2885984291)) (node (lf 5973352517) (lf 1130480481410842632) (lf 5973352517) (lf 5973352517)) (node (lf 16175177933) (lf 1071971067906293840) (lf 16175177933) (lf 16175177933)) (lf 116557293273172))) (node (node (node (lf 188423) (lf 963856089278496796) (lf 188423) (lf 188423)) (node (lf 96768365985928) (lf 8486457142587358347328) (lf 96768365985928) (lf 96768365985928)) (node (lf 1008921229322190992) (lf 137999850209318) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1693419988264484952)) (node (node (lf 14026940553) (lf 8265060171711282511912) (lf 14026940553) (lf 14026940553)) (node (lf 864788446778294416) (lf 9150593979034708475980) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16711885015) (lf 882780300735184904) (lf 16711885015) (lf 16711885015)) (lf 3309887)) (node (node (lf 102814874558611) (lf 8265105209906579554348) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033746499) (lf 1117015860944044122) (lf 5033746499) (lf 5033746499)) (node (lf 130307497681061) (lf 7969876235535350530084) (lf 130307497681061) (lf 130307497681061)) (lf 963856091224653852)) (node (node (lf 55528894341157) (lf 963869283418030132) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 137997836943368) (lf 58829979623499) (lf 58829979623499)) (lf 110621361578709332299202606) (lf 126452897923174))) (node (node (node (lf 614411) (lf 8855464061865049227292) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 105560230543424) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544182333624451366932) (lf 1130525564072607792) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3285391)) (node (node (lf 1220629) (lf 1035920280117788712) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 1035944469373599828) (lf 1482805) (lf 1482805)) (node (lf 696397) (lf 792710507210866700) (lf 696397) (lf 696397)) (lf 3318163)) (node (node (lf 2080595991) (lf 8855464070661142249516) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 136347898544218) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118569510) (lf 8191327239711350259754) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 94564040146951)) (node (node (lf 125905692565637) (lf 8486529193584326639668) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 1130485979774369812) (lf 44535388921869) (lf 44535388921869)) (lf 1657386792259289136) (lf 7822194192156302082076)))) (node (node (node (node (lf 1335431) (lf 7896071240443822080028) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 1026922976333479994) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 1130496975293464602) (lf 7449731147) (lf 7449731147)) (lf 2023603)) (node (node (lf 253969) (lf 7822230227550390878248) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 105561572851776) (lf 7449485359) (lf 7449485359)) (node (lf 122610110881991) (lf 1130517869235929162) (lf 122610110881991) (lf 122610110881991)) (lf 3277079)) (node (node (lf 1252047977422446598) (lf 92367433318440) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 8120606761) (lf 116556689129556) (lf 8120606761) (lf 8120606761)) (node (lf 123160269275294) (lf 7010456384819777716246) (lf 123160269275294) (lf 123160269275294)) (lf 3408241)) (node (node (lf 1581213) (lf 864790090541957172) (lf 1581213) (lf 1581213)) (node (lf 1035945575395639430) (lf 1080989263351119972) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121032805) (lf 936857581124190278) (lf 8121032805) (lf 8121032805)) (lf 1008911876090232839))) (node (node (node (lf 10000343173) (lf 918820094346887196) (lf 10000343173) (lf 10000343173)) (node (lf 3288670217) (lf 1080966173606936634) (lf 3288670217) (lf 3288670217)) (node (lf 6510223437) (lf 1130517866685792292) (lf 6510223437) (lf 6510223437)) (lf 8523800679)) (node (node (lf 1140957193) (lf 7822284270745919422504) (lf 1140957193) (lf 1140957193)) (node (lf 91882494582086001678942224) (lf 9150548943038434689100) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6510288983) (lf 6124994647185017716744) (lf 6510288983) (lf 6510288983)) (lf 3244331)) (node (node (lf 14563844233) (lf 837764097147093036) (lf 14563844233) (lf 14563844233)) (node (lf 11732417495893935505438) (lf 8855464093750886432854) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15369789635) (lf 8191120065332397817882) (lf 15369789635) (lf 15369789635)) (lf 3416479)) (node (node (lf 12013838499) (lf 954862083089530932) (lf 12013838499) (lf 12013838499)) (node (lf 5973254153) (lf 1130493675550572552) (lf 5973254153) (lf 5973254153)) (lf 15906480301) (lf 117656804900950))) (node (node (node (lf 1237127) (lf 1035913683048022044) (lf 1237127) (lf 1237127)) (node (lf 58827831894059) (lf 954868682575216704) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839167571) (lf 1130512369530224682) (lf 5839167571) (lf 5839167571)) (lf 2056379)) (node (node (lf 1204243) (lf 954855486019764264) (lf 1204243) (lf 1204243)) (node (lf 1080969475564830864) (lf 1026932873683042380) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 16711950553) (lf 891787499989942280) (lf 16711950553) (lf 16711950553)) (lf 3375433)) (node (node (lf 102265051635858) (lf 963864886713696300) (lf 102265051635858) (lf 102265051635858)) (node (lf 15235326147) (lf 1080989262411497562) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820260004) (lf 8191327236412815376420) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1026906486007955484)) (node (node (lf 99517145063587) (lf 1026919677798596660) (lf 99517145063587) (lf 99517145063587)) (node (lf 99740291179273090748661770) (lf 1130493675819008012) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16108085478) (lf 6641584557038233780252))) (node (node (node (lf 80999653353768227677749252) (lf 1116978477548781596) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510458404) (lf 8412724209487914467392) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1098997070630109380) (lf 1130514569895690302) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3178761)) (node (node (lf 10537312403) (lf 92367433187368) (lf 10537312403) (lf 10537312403)) (node (lf 99517816152213) (lf 116556688998484) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690034775) (lf 8191264172823892541452) (lf 53332690034775) (lf 53332690034775)) (lf 3391845)) (node (node (lf 6375596055) (lf 8855473077860397006892) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 9150612004428334268512) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846534) (lf 936845486496284720) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 837768495797583924)) (node (node (lf 8412490009117514285188) (lf 1026919679543509044) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912724082885) (lf 1130514567077117972) (lf 114912724082885) (lf 114912724082885)) (lf 132507124990128) (lf 774704904928591900))))) (node (node (node (node (node (lf 286727) (lf 8264952078723155656732) (lf 286727) (lf 286727)) (node (lf 10846892702916925472774) (lf 98964503085108) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 936861435992506508) (lf 1130494776001740822) (lf 936861435992506508) (lf 936861435992506508)) (lf 811091)) (node (node (lf 95118293049477) (lf 774711500924616744) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 1008911878103760960) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 1130512371275055172) (lf 1761367) (lf 1761367)) (lf 3195149)) (node (node (lf 12147990677) (lf 9150593959243499175976) (lf 12147990677) (lf 12147990677)) (node (lf 12819259559) (lf 9150593983432754987092) (lf 12819259559) (lf 12819259559)) (node (lf 69825364451407) (lf 675621314945531924) (lf 69825364451407) (lf 69825364451407)) (lf 3424615)) (node (node (lf 1826975) (lf 9150666019036560490540) (lf 1826975) (lf 1826975)) (node (lf 1026937276495052932) (lf 1035951068054077536) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870067985174806694) (lf 972881980096708670) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1035926879402246196))) (node (node (node (lf 873787397950718084) (lf 8855301932278463594524) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663433) (lf 102263037837370) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448519) (lf 1130514567479771162) (lf 14027448519) (lf 14027448519)) (lf 1859763)) (node (node (lf 385055) (lf 8486313014205142695976) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 8265096220299510841420) (lf 7449468967) (lf 7449468967)) (node (lf 122609976533143) (lf 1130522267685158992) (lf 122609976533143) (lf 122609976533143)) (lf 3277083)) (node (node (lf 1761431) (lf 7084360466799689891884) (lf 1761431) (lf 1761431)) (node (lf 34638576050203) (lf 1026938369496268886) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457315920) (lf 7305703369191469744150) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391859)) (node (node (lf 1581201) (lf 8855301945472603127860) (lf 1581201) (lf 1581201)) (node (lf 4765294601) (lf 9150666050922397696102) (lf 4765294601) (lf 4765294601)) (node (lf 8121032745) (lf 972888577166475338) (lf 8121032745) (lf 8121032745)) (lf 1116998269764829248))) (node (node (node (lf 13221601413) (lf 8486457122796149047324) (lf 13221601413) (lf 13221601413)) (node (lf 92919941079177) (lf 8486421113790339317824) (lf 92919941079177) (lf 92919941079177)) (node (lf 132505178595533) (lf 1130500274633703462) (lf 132505178595533) (lf 132505178595533)) (lf 2040055)) (node (node (lf 5436219409) (lf 8486367057400671240232) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833321) (lf 1080976068271882316) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120901717) (lf 738665112659066888) (lf 8120901717) (lf 8120901717)) (lf 3391797)) (node (node (lf 50031738724379) (lf 8412580083304722071596) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935583390) (lf 117656200757334) (lf 105565935583390) (lf 105565935583390)) (node (lf 55531981545509) (lf 1071941381092343834) (lf 55531981545509) (lf 55531981545509)) (lf 3473791)) (node (node (lf 15235113123) (lf 8855392017465150701620) (lf 15235113123) (lf 15235113123)) (node (lf 7047159817) (lf 1130511267736879112) (lf 7047159817) (lf 7047159817)) (lf 69826572574823) (lf 9060728922))) (node (node (node (lf 9740061023700435124228) (lf 8412724189696705167388) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102266125508770) (lf 963875880487796800) (lf 102266125508770) (lf 102266125508770)) (node (lf 14295916691) (lf 138000118644778) (lf 14295916691) (lf 14295916691)) (lf 1720444884563640382)) (node (node (lf 12013707411) (lf 9150539916047970631720) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 8265105231896812109908) (lf 12148170915) (lf 12148170915)) (node (lf 794715) (lf 8781623031379431981064) (lf 794715) (lf 794715)) (lf 3178833)) (node (node (lf 1946378253) (lf 1116987273641672748) (lf 1946378253) (lf 1946378253)) (node (lf 8338874188302428700867) (lf 1117019159478976602) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616135) (lf 8191246172719034187814) (lf 61029942616135) (lf 61029942616135)) (lf 774711497837576203)) (node (node (lf 99517413531813) (lf 98964502954036) (lf 99517413531813) (lf 99517413531813)) (node (lf 113263389532354) (lf 1130512367516958732) (lf 113263389532354) (lf 113263389532354)) (lf 1974385) (lf 8264898035527627112476)))) (node (node (node (node (lf 548899) (lf 8855247889082935050268) (lf 548899) (lf 548899)) (node (lf 10847144907794593103878) (lf 7822284280641524072506) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 1130512368188047382) (lf 1695823) (lf 1695823)) (lf 2023669)) (node (node (lf 774704907479523460) (lf 774711501998358568) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1062946280693907620) (lf 9150611986836148224064) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48934106488855) (lf 1130534361507938372) (lf 48934106488855) (lf 48934106488855)) (lf 3244303)) (node (node (lf 14295670933) (lf 9150611973642008690728) (lf 14295670933) (lf 14295670933)) (node (lf 135252682358950) (lf 1026937271729553492) (lf 135252682358950) (lf 135252682358950)) (node (lf 105785658228184424664121374) (lf 7969876226739257507860) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3441003)) (node (node (lf 14966579351) (lf 837768492777685044) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 9150666047623862812768) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642343) (lf 7969930296323065118788) (lf 66528037642343) (lf 66528037642343)) (lf 1008908580172857402))) (node (node (node (lf 2483101701) (lf 918820091930968092) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 8855473085556978401338) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 137999044902938) (lf 14966972619) (lf 14966972619)) (lf 2007269)) (node (node (lf 1302673) (lf 810740300359565352) (lf 1302673) (lf 1302673)) (node (lf 35737416605737) (lf 8855392030659290234956) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076770979996205891734) (lf 1130525566756962392) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162407)) (node (node (lf 10134659209) (lf 8412526040109193527340) (lf 10134659209) (lf 10134659209)) (node (lf 1126004372998078634) (lf 117656200626262) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709958062288) (lf 8191246163922941165590) (lf 123709958062288) (lf 123709958062288)) (lf 3408249)) (node (node (lf 1008911880251736208) (lf 918833286070501428) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 7047159879) (lf 131949851967594) (lf 7047159879) (lf 7047159879)) (node (lf 1630363545428901930) (lf 972891875701358672) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1026937272333533268))) (node (node (node (lf 7231862348606289805445) (lf 954848891365916700) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96768366002340) (lf 954868680159297600) (lf 96768366002340) (lf 96768366002340)) (node (lf 132505178579089) (lf 1130517866820010022) (lf 132505178579089) (lf 132505178579089)) (lf 2039929)) (node (node (lf 14026940557) (lf 864783495888109608) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607913) (lf 8486511192379956658252) (lf 132504104607913) (lf 132504104607913)) (node (lf 14564384981) (lf 7969849198544423469064) (lf 14564384981) (lf 14564384981)) (lf 3391803)) (node (node (lf 85232590957989897477251082) (lf 864785694911365164) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953567408) (lf 1035951066443415642) (lf 12953567408) (lf 12953567408)) (node (lf 13134550210374361710628) (lf 765702103586127908) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 756690508365234204)) (node (node (lf 29140078370853) (lf 8265105214304626065460) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 1130522262853320712) (lf 1663051) (lf 1663051)) (lf 69826438291503) (lf 1117015861950873696))) (node (node (node (lf 106507) (lf 9150593952646429409308) (lf 106507) (lf 106507)) (node (lf 102266125508770) (lf 1008911876090445888) (lf 102266125508770) (lf 102266125508770)) (node (lf 1744981) (lf 1130514568956166192) (lf 1744981) (lf 1744981)) (lf 3195139)) (node (node (lf 12013756563) (lf 8855401018067335692328) (lf 12013756563) (lf 12013756563)) (node (lf 1466515) (lf 963886876946251860) (lf 1466515) (lf 1466515)) (node (lf 794709) (lf 738667311682322444) (lf 794709) (lf 794709)) (lf 3424599)) (node (node (lf 10537312397) (lf 9150593961442522431532) (lf 10537312397) (lf 10537312397)) (node (lf 6778691653) (lf 8456585306) (lf 6778691653) (lf 6778691653)) (node (lf 108203214782563847118798918) (lf 792726999885283370) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 1035920280117379083)) (node (node (lf 125906229469349) (lf 8855446060660679245876) (lf 125906229469349) (lf 125906229469349)) (node (lf 1679437) (lf 134699570495500) (lf 1679437) (lf 1679437)) (lf 62129454063665) (lf 9150341751067296202780)))) (node (node (node (node (lf 1335429) (lf 8264979100320919928860) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 918836585679126586) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 1130534358420930582) (lf 7449747535) (lf 7449747535)) (lf 2056439)) (node (node (lf 918828892453707908) (lf 6862999535715749363752) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288719403) (lf 9150620994035402981440) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151126) (lf 1130525565549002822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162391)) (node (node (lf 1237015) (lf 1035920281728499752) (lf 1237015) (lf 1237015)) (node (lf 1107989973884518550) (lf 1035944470984310868) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123160269340878) (lf 8191327227616722354196) (lf 123160269340878) (lf 123160269340878)) (lf 3285391)) (node (node (lf 1581215) (lf 7527136372163099492404) (lf 1581215) (lf 1581215)) (node (lf 127008023109831) (lf 9150621013826612281444) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 8781650085962545086532) (lf 66528037642341) (lf 66528037642341)) (lf 1116994971229945914))) (node (node (node (lf 4630683653) (lf 918820093004709916) (lf 4630683653) (lf 4630683653)) (node (lf 2751766537) (lf 1116994970223198266) (lf 2751766537) (lf 2751766537)) (node (lf 16040845519) (lf 1130500274499485732) (lf 16040845519) (lf 16040845519)) (lf 8523817079)) (node (node (lf 1695903) (lf 8855274917277769089064) (lf 1695903) (lf 1695903)) (node (lf 62126769446953) (lf 8265105227498765598796) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332287348821) (lf 138003608305758) (lf 53332287348821) (lf 53332287348821)) (lf 3309863)) (node (node (lf 14563860617) (lf 810742499382820908) (lf 14563860617) (lf 14563860617)) (node (lf 69823350956091) (lf 8855446079352376918102) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181492323) (lf 999881587628425238) (lf 7181492323) (lf 7181492323)) (lf 3506553)) (node (node (lf 2886000675) (lf 8855355988668131672116) (lf 2886000675) (lf 2886000675)) (node (lf 7047094341) (lf 1130484879457419272) (lf 7047094341) (lf 7047094341)) (node (lf 16175177901) (lf 999917871512141912) (lf 16175177901) (lf 16175177901)) (lf 117656804606038))) (node (node (node (lf 319495) (lf 9150548916650155622428) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 954868681233039424) (lf 1400875) (lf 1400875)) (node (lf 1080987069898670224) (lf 1130534359494672422) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16712122612)) (node (node (lf 1450129) (lf 8412634124301227360296) (lf 1450129) (lf 1450129)) (node (lf 1080969475564863656) (lf 1008918475173527628) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 136904298930389) (lf 7674737322161552801800) (lf 136904298930389) (lf 136904298930389)) (lf 3227975)) (node (node (lf 837756402579759250) (lf 8486466138791496826924) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 13356277955) (lf 123153758814298) (lf 13356277955) (lf 13356277955)) (node (lf 125909316706469) (lf 8781541981979301953572) (lf 125909316706469) (lf 125909316706469)) (lf 1008892084880637959)) (node (node (lf 55528894275589) (lf 8855401024664405458996) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829979639883) (lf 1130534357481406472) (lf 58829979639883) (lf 58829979639883)) (lf 110621361574202983892762670) (lf 131948912394247))) (node (node (node (lf 24740957921293) (lf 9150611967044938924060) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055131661) (lf 1080969471202115648) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530437) (lf 138000521297968) (lf 119311307530437) (lf 119311307530437)) (lf 3318163)) (node (node (lf 46732801187861) (lf 92366091010088) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187621) (lf 116555346821204) (lf 3557187621) (lf 3557187621)) (node (lf 696349) (lf 8781532961585907662860) (lf 696349) (lf 696349)) (lf 3490145)) (node (node (lf 4228112411) (lf 9150611975841031946284) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 8486529217773582450784) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563297027211302) (lf 972870984980430890) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 94567060422700)) (node (node (lf 125906229436549) (lf 1026919678201331764) (lf 125906229436549) (lf 125906229436549)) (node (lf 5167996997) (lf 1130488178797658132) (lf 5167996997) (lf 5167996997)) (lf 132507191877809) (lf 774704903854850076)))) (node (node (node (node (lf 1597575) (lf 864776896402423836) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 1035930175722438714) (lf 2751782949) (lf 2751782949)) (node (lf 6375989319) (lf 1130500273828397082) (lf 6375989319) (lf 6375989319)) (lf 2056419)) (node (node (lf 385041) (lf 7896017203845363302440) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 9150666030031676768320) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881943) (lf 1130522267282505802) (lf 122610110881943) (lf 122610110881943)) (lf 3293463)) (node (node (lf 10256777031044682629126) (lf 9150666016837537234984) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8120705065) (lf 9150666041026793046100) (lf 8120705065) (lf 8120705065)) (node (lf 1008928926440472734) (lf 8191048005539336503318) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3441009)) (node (node (lf 1843357) (lf 8265006135112823734324) (lf 1843357) (lf 1843357)) (node (lf 1035945575865442438) (lf 1117018060370149476) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66527500738601) (lf 8191327255104513048646) (lf 66527500738601) (lf 66527500738601)) (lf 1008911878707740736))) (node (node (node (lf 11074084997) (lf 7896161312436369653788) (lf 11074084997) (lf 11074084997)) (node (lf 7046832169) (lf 7822338327135587500096) (lf 7046832169) (lf 7046832169)) (node (lf 7583965261) (lf 1130525563267301412) (lf 7583965261) (lf 7583965261)) (lf 8523800663)) (node (node (lf 3288473613) (lf 7896071247040891846696) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491191824) (lf 1008918473160212556) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526963769431) (lf 7305586267904576503816) (lf 66526963769431) (lf 66526963769431)) (lf 3391789)) (node (node (lf 1777801) (lf 7822284272944942678060) (lf 1777801) (lf 1777801)) (node (lf 11732696719070832476190) (lf 9150611998930776129622) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15369789603) (lf 8191210137324945391642) (lf 15369789603) (lf 15369789603)) (lf 3359103)) (node (node (lf 15235063971) (lf 8265096207105371308084) (lf 15235063971) (lf 15235063971)) (node (lf 7046995977) (lf 1130494775062216712) (lf 7046995977) (lf 7046995977)) (lf 1080994217999302828) (lf 123154362794074))) (node (node (node (lf 1368199) (lf 85769021243420) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 963875879414054976) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 1130514568553513002) (lf 6107603027) (lf 6107603027)) (lf 2056429)) (node (node (lf 1812111379) (lf 8265096200508301541416) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 8855473095452583051340) (lf 1466419) (lf 1466419)) (node (lf 1117015867454570708) (lf 7969930263337716285448) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3490121)) (node (node (lf 102265185853586) (lf 1008900880974168108) (lf 102265185853586) (lf 102265185853586)) (node (lf 13624729795) (lf 1117018059967332442) (lf 13624729795) (lf 13624729795)) (node (lf 1099004218327990436) (lf 972867686445547556) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1035913685262712860)) (node (node (lf 125905424130211) (lf 1035926877187555380) (lf 125905424130211) (lf 125905424130211)) (node (lf 99740291233317385855918090) (lf 1130494775330652172) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 131957436235982) (lf 7084306414808068325404))) (node (node (node (lf 81000833945388945089052676) (lf 6641602578033813061672) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 8486511185782886891584) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098997070630109332) (lf 1130517868430622782) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3211529)) (node (node (lf 12147925139) (lf 8412724196293774934056) (lf 12147925139) (lf 12147925139)) (node (lf 134152566751396) (lf 8412724220483030745172) (lf 134152566751396) (lf 134152566751396)) (node (lf 69825498701915) (lf 8191291194421656813580) (lf 69825498701915) (lf 69825498701915)) (lf 3424613)) (node (node (lf 6375858207) (lf 9150620983040286703660) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 1026943868799320160) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846502) (lf 8191327243009885143088) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 954862086109429812)) (node (node (lf 8412526037914533249156) (lf 1035926877456089140) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912724082829) (lf 1130517865612050452) (lf 114912724082829) (lf 114912724082829)) (lf 1085498367919390896) (lf 7084360458003596869660))))))
set_option maxRecDepth 524288 in
private def p26990 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x184417f8301009207f40dc8c57062608ac0978bd6806b19740c28347006a24943fe8c68806b305c1a4892518d2197401a893912ca09743bb8775014201cc3108617069a31e47168cad1ba6036465c80b9084e326c259849312a500d63bc892518d200d43bd8e3e927b1d04392477b8c42185c0c8818d031632e460b8c3109ca32946fb896b19351de64928c69006a0d340c28349124a31a432e893d130a09743bc8073014231e47168cad0ef6188430b8dd301b232e405c8e2b084e38d464d86ab182e25ae259849312b900d613480350ffb0d241858c5700ae06dc14f82070d5e19b4360834d18f20ae4355cc79018604cc5eb459587fe0fa2134c1851c7d00d60c2865d006a0d1a0e6c0dd01c225aa07ccdd3195900d61a480351972305c0c280f9014217bc2ca865d0c46185c189805f042209a463486ab186203840eb81cd06a21ff46f38ca4839b1a64338866f0d2e19b434280e100e601540e68029002206d46218049008a091c6008bf317ae02f40b1807c83af015408c41cd8692015434b86990cda19c4365866f1c3a080419081d7188607340084e1d86920bd419041d784020c840eb8c428ffb30c432e83d906aa24ec64d8147086638743fe46ab80aa1974311861102be005406e80e518020c04100811918861a5c17c866d0d960c8201acc1700aa061405085ef0cba188c30885051c861394618815f124a005401080dd01ca31a4600811f06021a5c100866d18861aac0da82f9006a0762722c6770d6d390e27f850509f6061432e86210c2e32946fb84b312aa1384618815b0ecf06941a340f98c42185c44a88870ece03e40c8818b197230c428284e5110a32946fb84b281f3197407c83468e1b1d0c33dc73d0e1903e633d888f0cba22044928c6904ba03e233dc65d1102221c3ed815b0cf51d9e0c68e390ece30c2720c6b7015619dc3494e3f8cba0d1a71cc65d1c711d9e0c689250ece31a2492c65d04d91d9e443865d1102051c3ed888f04ba03e41a34203833e147207cc7650ece221c44a80a106920d340d28c79111238b427f8cad014b374c65c40a18cba029405380a1186205d460b80f91c821b04185866d18ae1abc1038e3f0362099c63440f9814230c40ba8c170bde1654096821b0c46184407c830103f707ec00b820281f31974311861118860c0c0e9892d02922492050c173014202742f785950cba056c0af816902c205ac00a802101ba30045f9803300fa1a1c34486710ce61b0c34a8e41043607f462181d301f139060b980a7013a19741a38349069a0ae463c4e3f814e029471ec1b7040d38ee32e817d02f2305c6188e3981d6057a71bc19d011d38d615c8e33815638c63608e2f8e721a2a716c0c705721b04336868b015610442098e288087010c0474e2b883e106c714cc9b1bee32922f7c5ef0c2e184432b472180be06e410c46798cf21c826ebc6370cce371e6e386548bdf197c30f86110aba156c2f78cbb0cbe164c2d185a71bae17ec4be8e291121375e026865f1bae2f5c6ea8ddb1c5217f44be4dd7809a32ec311861f0c2e18441d98c9b00c2375c1ab857f1c5206e40fc802701fe0c022f7c61f0c22197c2ae855b009a32ec2f78e2b112637541218bd69c5738a471545ef9976197c65685fb078a261c5eb85ef1bb631e2715c97f1976197c2c889870bf617f46eb824b19360ecc5eb4e298c3e185c10a857e9c4f00644bcc02503f125d60208dd492e30cd4333496b92a230c24b0c1ef19bd254632e815e928f10cc290467b828e30c22cac33512f2251c4bb86370cce1cfc33d872d0b2a32d43298cba9117188c30b83128b2b25e431b861f0c2e12d432a85950afe08542d3888a928f25ac4b0894709ae25424a3c6170c221962497c65d0bca02dc1a3459592f20cd44b8863d12e6172c333873f0cf61cb44b086230c2219542ca858f111625d47128947063624bc180810f12a313a44a84e258cbe0b3c711c5fd0c06388621585e49c3f136c7034e1d834202e270dc1270625386631c85930ca9385e31b86688d8f1cf43634e15820e38463198e109c2719041c684949c230b8c1804e0f83220d1a6f5cdeb004d3836322862d09aa1962705c63108c6133c084847e9c1318c4172810f060125ae4b584e712c1381e31686589c0b18b432186569c07035c16a46eb8e821baa364c7330d91380616980b89bff16e41bc840488b319942f8873f0e821c6a229c453016211626fec01500460e0a6fdc3331bf306ec1354df7885a0d7c1f64cdf8c660bfa66bccd719be0eac66c4cd7878233841d78cd69beb0af46f9c6af0e721b02199c65d06651466219818f094e14621e0c3c10752337236cc6d91be31c5c34e4def85ca0bfa6f6c0b5004d37ae0de81bf0c5537a6030842d0731379e21783ec9bcb03a42364de38c32189425642fd80460d6c1ae811505fa18aa6f0cdd31bb1377e05680b3035d196e316865a9bbb197451c4ddb80b6034c125806c8963035c16d44ab8962186c2554dd9979613945e843e586b20f926ebc4270a3701841ab839a8a2f146c05b85169bab016c06a806c9ba7061c29684290a390f961fe842507c9374621383989b9f07dc0f280269b9b1cbc37ec73d0df9372e2de86609b9318a430d82150625371e3968dc58e821cfa6e1c46508ce009a6e0c2b30be936fe26084c914c136f653584bd1509) (q (ReplayFast.packedGroup 6 0xd1c18581d71816015415180731ba631c406084171cc2307c72a80e11541075e60582a300e631d421181d7183e39860ce87fc83af05f402a80e103ae1a6c730867302c61a3c5fc80ab017a04e45e141d782fa075a730c6990d3619c433986a30d1e053405584e5017603046378c71084a02e2014c18500512a866f880aa95332a8454c85cb1529397e34d8e5b8e561a3a6f8c6911bcf37c408c4933847a08fc5ea4029819600a40dc80450d56017c004865d068e02e41a4830b168e24cc1398bbd1bce086c10c8e5b1cbe086c63b824300da2f0a72fc21b081e017c30f86170afa109c0368e5900aa08f4362c29d176e2f3433bc0ab0bda0afe34982bf0cee1b1272ec21b183e08f40368bba9cb7086c72a806d1cb205d411e8bba9cb308f45dc4de7881e197c32e8de7013a029c7298e5505721b0433687131ca2374c219842f0bfe39640ba8c13182217b42d48a3502922daa72ccc29184e30942f685a90ba2159c6174e519ca230b40be8c029ca305d40bc8c149bcf197c6f38c1f18b239446fb8427086631bc2ff8c7118ea16a42728b6b0bd231da728cc6d1ca2091c5e18e57876631da728c1b900be187c30b8e509bcf2ef420781b900be187c30b8007018e030c6f38bc118c2091c2138e518afa08626f3c0c71bce37dc2138433193a2edc6148ca90b52091c27288f69bcf030c32f8de7048e08545dd8bc9176e17f45ea84251bc217ac2b38b649bcf030c02f806d17762edc2128de1179616a447b4007853a0ae471a86c1000e015402c866d1812303c35c8df704c216a46084bbd80e201cc60e4bb7818e030c5e649338372011432f86230c42187c30880931c9a0c0407982011bda0dd42ad40298d56017c004865f0cba188c308828f1bce06141a3834906160bfc06580b9168e38ec7268029177a24cc17c86230c4203cc5fc8bf517ee0a740ba8bb6926721fc49b8933042a172c4984bb780e2103c02a80e11c6a031c06185ef0c42187c5db8bff0076109421380931bda100c1b34bbd983239445de40298052394472982751cab307c0ba8c0a9ca730740ba8c089ca330140ba8c188053197c1478e4d0692393c0148c19177b01c45de4e4f983e30dc6058bf901c217ba726c16f008517be02a82f90642046472186ca805309d460e8c0900aa03840ce808f005200ec2f78bc0977b103c32f828f0c46188461b8c05183230d402a80e1177a024c04783ef02de03cc6f6835107c6046461d86990b5219c4725c6e107b92ef602a8029007617bc5de4e438e721a5a71dce43007638ea724c231183d391e0338e2f815638bc33e4e438cbe1aac147865d068e38de0658e369c7738ec61b823d177938ee11882371785379e00b865f0d560a3c32e80cb011e379c05b8e2d833a0d1a6f3c05f1173061405c48b38cba096c45c85cb116524e644788950b962232355c65d1271002632f865d00121aac0a88855051e24e60e0827082a31aac6218c57043e1aac6218c570366015c00482730cba054404e80a702e6215463c8347039b0d243b3415182a2215463c41518d56310c62b81b30012197c32e82ab05320a3c13880210eee30c403881510eea030c5eb81850399054632e8271003a05442078e2b0172064465c47758532015c055868f0ce61acc10346ab830a1aaa050c0a10d5d073602b8133182e07340ba87748d571aac004828718f224e45eb823d0d562d1c618893917ae014c004828718f20a1463482971bce19b434b86af1c7a315c1858c17039a38760ba81189bcf1aac004828718f224e45eb80c3050a31a414b82730cba1b0415c8349068d2d1e0b587fc92d700b403349399272188c30b8133062524e6355804500b60544123806c8ecf0ae46f982068dc71ce435746ab80121a9e42a809a8ceb1cec351409b8cbe197404d41518012197c32e80af068e0b24065809b85220a5401ac1bb04e100264928c69006a215463c827717e6032c4928c6910aa31e401a827717e609d46218045011e05ac6188161006a2494634885518f209dc5f9827518860114047816f1802024c14b807301be026c0048c1700aa05d408c869b0ce61a3c05581511c56329428cccb90407104407c4009813600d44928c6910aa31e413b8bf304ea310c022808f012606140048151194a139465c8dd3195a080c24f8cb50752129c64d4203830a19743b3851682a337dc20083ff1936323c1d08cac801331e413b8bf302de300406f829700e600246528df707fe326c65680590826054465c8179029a02ac351873b0d1905462178202801331e413b8bf302de300406f83ef052e01cc32f86ab195a17fc20880091c7632e428c86e30cea1a9c0a8825b16d606741598a748a3301cc1ed83551936067c28c4009829a1a8c35386710cea1a3437180ab00120f6a355c3ef1ba6100c65c8c8f1c5605e449c409b90aa31e40638cad1ba632e404d86ab182d21560c2865d069a0d1a04dc4fb013a026c0c28035124a31a403986210c2e045c0e681190d3219c4351814b029a096c2728ca51bee326c259849310aa2d1c0cf84ff166924e61a9814d07b61a9c38b86e28ffb19740ad477b8c46185c3bcc05d00be0c4a3bbc18b12a11dd608c82070d3b1a7438b86b48bdf030c12ec11900ce08e634b80a18e7219f201ac035043617bc05081fb188608e465d40a1806a086c2f786230c2e) (ReplayFast.packedGroup 6 0x309c0678427011e25640b08ca102f2052c06f8e4d17f902fe0c68e39001200a4003865f0c3e185c2c38e75017e17ac1ee85fd0bdd0f7613a827300e61ae414e821b0bda39b415a825b174a2d8c4ab85c9019e16541ee80ab029214246e98c2c87bb01cc35c868d0d1e19c433986e10d6602646258c4d18660d541ee80451bcd255e03986b9189e324c6148099084239a435945ef8cba37545d045eb817e39d403980070d72185c30f8587031a38e40048029053a086c32f85eb183606dc04c86af0d6219b433886c10d7609842d48c270b2a17fc61480c70bda25f22f5c65f1cea01cc00386b90c2e187c2c380090052086c2f585ff0bde0a7432e8ba116ca28bc5d481330b9a2edc35a45eb9cea02fc00386b90c2e187c2c3800900520a7410d859512ae17ac09985e88bd717ac65149578b52138c5b145e9989a2f2c04c80c31be902fe0148009017e17a420b84230842324c6e98c96817f030c05f89808bd3026c73a80070c2e187c2c380290436002432f89570bfe17a413b8be717d60eb44c0c133176917a64bd89810b8a17a24abc6b9031a38e414e86210c2e18446e98e6704ee258c4c081350cb212a44bf89570a0a13046574e6780e62f7c5ed8bed1cce026273ac0070266393c62e8bc1076204d46314e738d161ce43424e71819e100c737c0470125393e32e826d1c9e026a736c65d146617145164595884a1652735c41d08423242734c67302923992733c6b302f219cc732c68f0155393e32e826d050a093235ac18d1c7219741a3834905821b04336868b0d5e02ac10686b492fb19745d08a2f04b60af235cc05700b2312a35ac149183505ce0d88270813306dc1044029800e002401481730d6a04cc623818d1c9e31640db8e39183e02ec04c82a704362f0c0628c711ba6093463a80450d7219c4358897c8d73224435d86e10d72165463785a909ca09841ef82731bcf0fbc04946b5800e311c0048029030a393c62c81b7181605cc04e82a700ae086c5a38207183e1ad40708de69bab096c517498986aa124c1c74173801222440038c47054e015c10d8dd502e6062c60f8071131137560038c47001200a47278c59036e375444882a700ae086c32e86230c3e185c3bd80cb0626081c05c8e390d66307c339868f015605e463a8433085e161c6368c6f0ada16a4516814916c5393e32e86230c2e09b41428313026609326eac65d00e201cc60f8c5912a22f660108270931302ac34786730d6625f602b865d040e38f40d8827118b1256625385208d8715a463b46778c3e185c2bf4029800e00240c2802918e2311c04d892518b206dc153821b00ae081c35986730d1e188c30b86770d860c4a448c41d0842223e6378df718d91b0e5f1806f1ba631d421180ab017a04cc5e146b9884610942138c6f18da16a41aa84e507c119de4458e39183e05e46e98c748053311c04d892518b206dc153821b00ae081c35986730d1e2f8c03780c1082e02ac0b9888b1c72307c0bc8c7500ae01bc20b82a70d6619cc34780c1015605cc35886710dc200a4217843318de31b42d483f5036b0d541ee40298a3a148429584a718e60ea4636400780121974014809b03ae223c0038173068e0c2c10a81b51cc239520dac34902e6027415180730436017c0da827705721b04361866d0ce21ae434386771ba6036472880b90ffa05a4212816100fa000c01982610b522ff233bc65f0bfe17a42f7c5ed0bd632aa2f4c97d1312260a0dac17311222f62003c009111e0a8c03981d7043600a404d892500be19740c2834706920c2c10a81b5000e2f642f4827517ba091c5da8e63082e108c5f58dd317d917a65ec8055054601cc31086170cee2fac6e980d917da02e4212842717d22f9c25985a909262562003c349000e103c20b8423017203640d6851d195106d615180730436197c5f18c0b00aa17bc6e985ff18e2030420b80ab1c9e1a345e18671048e1aec61b8c7704f206d42f4826112fa26262e589888bdf302c1518073043631d42118e4f1786091c6ea8c3712a21ff40b480dd0bde2fe2727c055005602f47234dd58436091c09c8e4e800f01cc13b80bf000d22de6fb8c96911f075c014809b124a002462c8be1111e02fc037829d043619740c288b7068e0d241858c09000e398c13d8bc1048e30d2447c0290136249432e8173068e0c2c73241d78052026c49280090cba075c62c8be1053a01bc05f8185068e0c2c604888f116e3754732ce611ca5375602a8aa0916f105c2118c611ba63192447c0dd01c21ddc60e46c5984a37dc61341d783ae002415180730052026c02f865f0cba06141a3830b0d8a2f64447827517ba37542ff8beb0bda39245da823d1232096c45b4e4981a239226eacdd317da108c0be8e63176a00fc6ea4e6380aa030c11e80ab0d161a3c33686730cfa1a6c000c06700020462447c05506920a8c03988910cee2fac06c8e63111e02e42d4842517d1398e11f8bf08cef031c20b8676857f0afc055489182ea39845ed46c58cbe09dc36288911cbb017c72c823101a23014724c03f00d91b1613b834900e6017c02a8e4902ea398c11e8e5d01b2034436284171799397605f82a300e602e4070817500aa103c5504e4980be3984731823d1c922eec60c80d1007e3972731c65f1123223c44a85c50bfa22420ebc0090052017c32e8be3030a))) (q (q (ReplayFast.packedGroup 6 0xc6c51b4bfd97fa24e46fa4a2b83aa28aa6fac1b517fa19746108c1f069e0d2c50a4bfd84e624943b28c1d183e09d413b8c1917b6011401486230c2e197471b834717fa256e0c68312836b188c30b865d12b606d4442818b06260d1c10a88551be906d6139895b124a30740da82750dcb215460f42598c7e140433441b584e6256c4928c1d04b2197460c8e25031a0d1c1858c1b00ae38f435b86f50dca0d341398925177a30743bd8029183e09dc5ed80450196024c05c83ef081e10c421a8c27036a3092712c6230c2e19740c28347062608541228df59c4a1774014495b92b624e46104dd98c46185c18b495d98fa1074642495b92b60cd4499888512b937560d8826e986b0c040c080e502bd2576139865d04da30724adc33512b6257419b89f70c46185c61a8c99848a0c3a61ac6110c46185c1a7830f042a2a4c32b8c2f0b262a6a4ffc58b153527de30886230c3e185c32f8c1904f22f6c17f830f042a195c617855d186a27dc4ff858b140930d613982f90a122fda4aec95d066a188c30b830f048a307c1a7834b1539257630886230c3e197c60c8cdf140e07542ae8b9892b722144aac335126524e644289338c46185c1884895910a0c42444c12f062522160c48e3882db1974015802d17ca2fec072816d02b922060c283468ecb19740c58e2d02b51cfe2e380088d6b062c71c86230c2e19741558029068e37541894509819639320d6c7410e7e385a03dc2ab1bce01ec0048007035a24e215fcc1d0b52309a0d6c2ab00f6001c6f3877b044a08c411e8c331c922efa03dc6230c2e0afc18981ad044a08f403d45079bb22eea0d6c925030a185c311865d057e0c4c71c8bbd1c660d1c1a48de70ef6225444088870eca14242f285e1017215942f380bb034206b435a87db0a3a141c0a38c2c8a13103c218842b086e142471a80c7195232742728c288a1305242848c2c857f19740c283471bce1dec49283350c2e188418588890bba179410c85e7081e10d42158437004206e42598777177a394415f8895110e22144468505071a325a15fc65d06160aac1a383491cba38ec02a8231186a2f7461e829701820afa444c2ab0c2e18842bc8e750966222472e8df512662574249823f193124ce1558e751bea24cc31086170966184432b85c11cee10ac4aa89670a0a256a4aacdf5047e32646558dd7092612d4292852f12a939de06880b89ceb197c6e984371cd3180c2f04889910e197444088950c2e188425988850a0a22247308c2c9113051c3ed81a509ce22226fac23f196d379e6f386230c2e37d41894e678266094a72dc61f0c2e393e2c185e49c9710ac05c4e33852e0a646224df582660aac1294de7855600a45fe8dd5842a38942ee4bfd842a24ba4abc0e50eed0f764ab83dd17c12ede62f8df718b91dd632e827103621dd25d0c1b70ada083a54cc0571c7a08342b68c5c8a07140c71e49818e561aca4bec119181124e630f86170afe24e24abc27b04ee30d2340c72b0d0124f602b822712d51f5e20e8421189a37dc62547c380aa047e0558e5f023d1b363a086cc8e2b0d6420643ff9bee0fa45f383ff192515a65498a990b8e2a721eec27517b900a60148007111500a600383dd005102fe626856d192100a605f8007005215a438a8c4c857b38cc15e4715800e00246fb8c4b0ace31522b4c009017e00a42b487151bee328a38ac0090ada15a464c46b99836309c2b68df7184900a60c68e39017e001c0048029183615a4617407b82662efa014c009005216a405f84e30cbe01ea339cdc50df519c664985c919510d4e306893d0df501ee5b785c70bfa2daa014c18d1c722ef405f800900520a7410d8007188a307402b856d18ba37dc2e486b918be319420e817909ca02ac346868f0ce219cc35186e10d660d4c10382730ada31746fb8c5f083a197c005800f036605341f083db186a05842e185cb00f62dcc5f085ff019e19b6022808e86a7015c20e829d01561a3433886e10d1619b43608775057a003c2e183e0817f063471c800900520a7410d8007017e37dc2e4835307ba31146328c1d18be108c2f7c18d0b9231940bc807500ae17bc05586b9818604cc5e045ef80ae174634786730d6608321eec1331c9d0d4e0c680bf0b9238e40048029053a086c003835307ba16a42f58c1b0ba2314a2f5c07300ae06dc04c82610baf1ac439d86ba8ba30024003821b005202fc1ee85a90c3e185c272857f16c50f76039818d0b9237dc71c8c27189a32840bc81b708461dd4061813317950d4e03985c91bee38e414e821b04e609d413b83dd0bce17b415982b506a6309c6268ca102f2015c04c84231c81140e72d86b286a7086c20e85a906a6140c02b85eb0f85140e10d841d0b520d4c0398e670a0619cc3598099189e306c61980cf084e139402284570ba229d2281c68f0e2a02ac2eb81790a06142460c8c2916a229d402280cf0ba30694047435380e62fb461f8c531952011402b80cf012602641f784030d62323433883531c950f762e48e39053a086c1ee841d0b52174438a86730d6617bc6298057013117be10d865f0bfa1f5c5b580990bd7139460d43dd84ee09d413980730b9237dc71c829d17d2309c6268c3b1942015c04c8045084605e435886b30ce219cc351868f0e2a02ac2e880c704b60f7464e45c9886625621eecdf71c72) (ReplayFast.packedGroup 6 0xd1c13982a7036206ec1a48c3f0442081c35787390d820ae442a8c74828b28f403e83d3002305140084e2d84ee38b451e4e9b86b23a46066840c9d17109406d8e8b07d932160048c8495331acc153822b153128f601580809473030c7484a338d261bd438c8ca50546108c1938663084e32446528a330bce17542b38ca29467197451c861f0c2e28f42e1857d14653a6621883ed003e3a1e74385e09d2f13842718ca09be7089c1608df31c793a561178ba497c7030c05e8be29d27089c5d24e9190aa31ba747c9330856036405c805f00c2396a742c65d04e200747424e879d0e0fa2742c65f0cba09b413880b903763a12746c01d04e13a2e00f80b89d130a5c7314e87889e02e2742c0cf05293a0e06580b89d030eb464e4e4f8856187c30b86ab1c9d39fe243811a9cfb17844c98c6d0bee324a499c185126539ee65c8493182d39e63108617071612cc62d8c0918ca31a42498663165d39de0628e6b876632aa72ecc0d1822098c1f04e4d9c9a0a841518c7b13263212726c6ab18b631744c9825c9c932edc20e8c689c83097462d82a3190938ee249811a9267060c4994e39875a318271bc13b194d38c61f683a706b2308a716c3ef07d138ae07b82bf18612fa65f48bf309ca0f862d483e084bb0a8412e4e25874e308a6fac4871bcf038408d4ddd87660eb465543d98b52138c510426385420c9c006800f02a60f641314cb7876632da64ccc83076631ea369c0ab0d221c5c369833c986f198c07084e5029a13cc2874c359bee3282615c4930f8530167358c9b083232925fec9d50536316a5fbcbf701551b165de8c1d036e2e9220fc41b083e1b125fbce3105812fd65fa82a7055231225facc57054a321245bc8b719412ebe2d48a20974b39041044b9984560822393c73d0e4e1832545c6230c2e0cd418b4a358186000250ac1b7064e09cc12f4a0780a60884017806693ff15942f249f798d209fc62149d585420a5c63549938af21792341c5a9194109761548c688003014c00086f50d6e081c005800304b9000602986830d3e0002211c4231c55261613f8c6693071c5c369497b8cba30dc01a8c588dab1b54618427f837609fa36ac32718d10a0632e828104d91aa636a86f50d5125ce73980aa92ab31641938c6a8eef033416a427f8cba09fc1374689809206e40fc46818c3e185c39f41b5815e0b520c0c6810d1103de07b81b5110a188c30b8181168e1a9c18842378bb2187c30b865f12a906d63bb823701ee22140da86230c2e0c4442a823d186d1dde07b81b504361844311865d12e61ddc61a81f88eef22143118617004206e43bb831692e7197400a89578302057a4aac57d084e17ea11bc2370369252e32f865d127709c414946cf8e7a1b3a32cc18b068d03de07b8c1f036a08fc61740f781ee2fdc0da821b0cb2016c01e80d300d919665dd8659185d21f6066828705a9196612181b481ef06d449d8319063a196407b466d819a0a1c33646598c46185c09f813517760c4411e86e481ef03d430886170c4211fc32c8b1b153603dc0ce887c927703d431186110602188449d8a05129611fc61584c71389252e0da893b140a281c31b89e10c46185c25a894b185a14ac28b812706220cd42d38dc71c2d252e27f850513da134c4ea493b93c2281c30886170cb2135426e89d50a2e141461649038c22188c18044a98c2e18842598135095122d661483ad18491e462fb85e08ee3061442a86110c46255c3bb8b470602008400a809b03f1075e27389ec836b1e4408b86230c2e0c4432e81b50302075c1a341b5836a247432e88b503ae232419b88811841075e49d894b184206d442a86170c461e4408b831303ae061447b891d0ee206ac0d38903017213fc21b8c2c929706d447b865d0302056c0d284e7120524ee3c8811712a91cc639987308f2306d430886230c2e1e444548301127604b4188493b836a1e4445486230c220c0407a812d0e9123b6610888518191e4617a865d036a22d448e8791180606045a3815f02b6008400a80e517ea0be460281f9033a232419b86a718191e4644281b50c22185c3108135025a1964615847f1236238c25d812711d91d26601895717e91ba637886f90e911af639e86e886570b8419541b58d7a24e40da45698bda28d20dac6bd0ad206d449d8791183524ee610865d0d5608544b9893b130a0cdc1a7894a92e7307c61086110c2e197c14781eb069e195c617834b151627fc5494791840a1af43b2c6230c2e0c3a35ec5690eca379c60f4569836a215435e86110c46187c30b865f127230843c882c70ad20cdc5d7830f048a0854617855d174a16245cc456992721e4416182c70c46185c2b48795842a0c3a2b4c5dd0ad230c23c8c93918421af430886230c3e185c32f8985066e252c1678983061e091410a8c2f0aba25ec2c489728d7b197449d82c70586285435e8df48e7f15fc2c184350bc11af632e8a351bba0d1c05b818d0bc2002444585c7042a28b20dac6230c2e19740da8ddd17fa27dc35e888503160d1c18982cf042a28d451685dd0e7d1af6139892517fa19740da87950f2230744c98c1b053e06dc13186bd14571cac3598e3c93271844311861f0cbe19741228c1905fe1574515899293ef2ff449c82730cba09b460e86230c2e32644fb4df58c22188c30b865d061e091417f86571326)) (q (ReplayFast.packedGroup 6 0x138449989130a42188c30b8e1a9cd313840088c890293052427089331226147429080111cd23a4464284171d72001c635829d1ced3ae642a80111226138449985210a3a05247348e91190a105c7268e769d23185c310899318f60c2c740c4d3095d39a60a484e1126600447348c85082e3a0442a80291232172444549198872197c2ff861f0c2e312c6368587044e17b448c4e8197ea39de0a484e11266244c2908487002201c40298e6d98f6172460680e102ea047a734c4e11226329421c8df58cbe39a2652c9331867396c0308144829313840088c33075a052465280071911329673a84e082930eb46198913002213840388053194a3214210891700621b5c395868f015605246e986170716187c2c3865f189e17fc2b683d0994b0e2c4898e5a9913374c63f4c33802213841d686719ba619c248bc9330a3a245c1a8835507da327a517c77b0171245e21089330a42121c28e8053071e0ec42b68c3292270044270861f0c2e197c2148433086e32144898c7b023a245c63685ff000e00a42f68c4b0b0e089c48cc9151232172c490491780221384219891310aa31ea489c01109c210dc64284330852187c30b865f075a31fc5178c710bfe001c0148c4f0b0e15b41138913122a171448b4a2f8022138421483ad0ce3215463f43d18cba39b45174031853a0a9c623401189c224cc00880bb018a00c408e8c8b1ba60cd427d86230c2e19c418b411d885210cc649403189c2004405e80c51912030c5458a17064e02ec499811d0a3a322c01883e908020f42645c05f017132266e98bea80630e2c72d8dd3193a32b42d480309517374c6384a179ba61e4e5f5828118c10f4e634828117e5047600884e1085239da018c38b0c3e185c32e83d3189d00462708933023a0f3c6fb842f002200c41eb8ebb089b197c21c84171cd238a2018c01109c224cc08e842f0cbe1084209803107ae3a6473440f987620e9c645403181f21382008c4e112660474217851d07da0d641f483ef1bee0044150817700e2014c055868b0e721a141e88c8700620f5c63683b907fe09dc04043d787da0d6400f83e90cbe3a2c74880b887a30eb41d883a7191614a4644411d89c224cc08e840f1d020f4464885c91516264c65284171be90f462708011023a3a04499840f0a3a0c9c32e841d08220f441eb8a170f263afc75c8cad089a02e275cce7d05563ae275fc3351266188c30b8ebd9d76172418b4ebb9ba6324a75cc65f0bc23ade22586029d030e2c20c8413180a3a3c64e411d80220a840bb84e100e224cc02980ab0d1e1cac34d8e8109c632442e48433023a3042758c9331d5e148424380531bce3ac275ac67118253ace0298565174a089c1178c769d63326c2e48c16987f05dc0388c3e9d2b014c2f085e50bee159474a8caa9d5f10cc21b8c9a9d03138449984e31d02147464fc3b1075a327c2948c9c9d03138c27084291d013a861d88cb49d2724cc02982030a421474243838f076215942f28cad0a5232d2101c429086e32b2008c4e10406004271cc18101011f0e49983cf176e10842098c691d323182101c42f07da009432e8271085e0f3c3e18bb6802313841018011082e10746facdd31939004610182a902ee1384038893300a602ac347872b0d360044355807d18ba1724219811d181101f6355807d0f8724cc28e83b1075a3a8203ec6ab085238e2008c203055201c40bb84e112663ab4008807d09c632442e484330f86304261dc93300a6312c2e48433180e04766fa8520817f014c08e8c0a80fb0aa4038817700a602ac347872b0d661a2c39c867d071601f462680bf18de089c104800300cd01f60388053015601f43378c46986731442948c4e8cdf1a2c39c867d00a6197413881bb186600bc119806680fb0d5402980ab0d1e1cac36b89330cba15b41d6838f090e1484214827118e206c4749401180e2014c05584e11266197413f828104da09c4139801d036200440a2807d192105162198c8c80fb1a3439d866f0d161ce4342807100a630e45f3802f02890046038805301561a3439d866f0d161ce4342807d005e2f746268bdf06aa00425eec0530ada08845d2407d8d1a1cec337868b0e721a14038805318762f741aa802b0023004403e4ead855201c40bb805301561a3c39586d71266317c6228ead18ba172421987c318113ab6499805306aa15b41c783ad090e31842148520840713844ff8ca5040631a4355833517ea05dc03889331d5a326c2e48433182e1f0e29080e1090e1f0a756c93307620eb465a8cad1d5310a4294851c93ef1a2c39c867d18d21aac62b8a0713ed27fe21b89ff0d563a764c98c5d0766319a4ffc933086e05dc74e8e9f13fe3aa42e48ea5188a31646048eab844e0002754cea7192231742088e4f19253a9e1c584190826317c7278c9c9d3f0a6c1528c4693ff24cc74e843702ee01c402980ab0d1e1cac36b86b31d3e3a9c4ff8ea29d4f10dc290848702ee01c42e48ea5187e3022752c65f0bc23a143014ea380a619746258c5d18da09c411381b104113a7e49984370a42121c0298e9f06aa27fc1c74ea198c214a46314e9f8716317c7278e809d3b10dc30f86170bca160c74bc061191b035c05c4c3f81c21f0a270c4e11d2e28b66fb8c97074e0eb464683e519510f4e2c3856d14590ae649980530cba1aac4928c5304e2) (ReplayFast.packedGroup 6 0x2ac346873b0dc20f9450acc5b18fe32147458c3318f90f96038805301561a3439d86e10d461444008865d13ee0c9c51383a702a6053c3318c8f001a32b41f28a15146527de34887170de61a3439d86e10a220014355801100e224cc4fb8c610cc63a2c2878c5f06aa13c41ed4b9980e210c42158c9d18fe31841aa82a1064e02ac346873b0d461b845cc4c378d56017c00889330cba2ebc2908eb107ae2f7c1938a210b5205146484bdf890e014c62e84a71bce30225d7c65d192e319465c8df7064e2ebc6504a2d802201c465c8c65145a30cc6504511800a2f7c02f851097bf21545ef4c3386aa0f825efc3ad17be05dc2e8843318f52f7e1d680050d5630cc720801100e2014c055868d0e761b8461b8c5b18f632146fb8bdf18f930de00286ab18663904038805301561a4438b86f30d1a1cec35183ad0872004432f865d18720d4461b83271442289c2e285fb144530de632843318b90d4635580710cba198c513850f064e14945db8c3706a2318a61ac6ab00fa3192619c0050d5600440388053086e10c421a85d1075a31ec62e8c91064e0a84055868d0e761a8c35d86e117d917460bb817919010d4609a8c08800b215400242b9857231920b9c5d10155059e14f8e3c800b00140b38c7f01b6004449981730f220d4463d852980c202e21a8cc851892187c30b838b0ada161c3e080b882e700140b38c7f084e32620b3c005002224cc311861702ce103c0b98c331d7a24cc1c58421180a3a2c6564173881e05cc2118cb90842107461a898482e7103c72d85e11bee17dc654841b1939059e0b3800502e605dc0388053126630cc5fa80ab0d1e1cac36b869b06a2245c290848709f630fc6e98eb486a324cc28e8cad1d6214a475041738022187c30b865d085210cc21b842f040604746278c9d0b0e15b45b18a1f16d216a419b85c51d5a29cc5b282cb04d9059e0bb8005002201c4499817306a2059c6298c4f18ae198c06d87c70171059e0bb807100a600140b9835117ea02ac5f88166989b32a4620c0db01712fc60308511926632320b3cbf5002224cc30f86170cba161c4c281670ada1f045b18a1f16d20c9c33185c518ca0b345b241678d1a1cec35d86a302ee004403889f7064e06dc0a7815304be037c1398c0102ce14245f943519266396c2f080610bee0b346278c61054a06dc74a417382ee0014008807100a619741a88bf501561a2c39c867d02e62f9c2138ca9189e32b43318a27064e318413f8a07187905ce0bb807100a602ac34887170de6004430f86170716161c0b98c5318ae198c288838d16d105ce0bb807100a602ac347872b0d66004432e8bf10ada287c5b483270cc631940b9820e97e305dc038805301561a3439d86e10d761a8c0088cb9195a27dc2128a33064e2fb61318b99829e285627c83da86a305dc002807100a610c42158435193a32a46278c93054a02ac347872b0dae05244c48c13076204d465341498ad632aa002c149000a103c2098417082232947144005800a0524038893300a60d442908ca5090e2fd41d68e6c86a310cc049c3ad18f500160a48933000a103c2098417082230cc7144005829224cc0028c3317ea3a5c4998521090e0eb461f8c0f093e0f0c64a4005829210cc21b8bf5000a0eb4625400580e205dc02980ab0d1a1cec37086bb0d161ce4342842f0866004432e83ad1d5e324404983df07b616a40028a1482930eb41a88149078a320a1a8c415082222da0a4c149075a004449983511d2e261630f86170cba325c64d85870cc62da45138b6f0f8e170c1938b73059a31721a8ce5b0bca01846fb856506a226140bb801100e224cc02982a501561a3439d86e1078a328c1ed83f517e2033405c435186a226161e28c54859b197413682cd01710d46007817700e2014c15280ab174a1a3411782210e76328c62086a30d76098c4c24149875a00440388053081e05246408c7b02f237dc21a8c7d17ea3214055868b0d1a1ce439d86850dc20d440028b9918b62f7e2d483f307bd2e6632e828104da2f9413983f501010d461f083db18b60fd41408be48293103c1d6801100e2014c32e817717be2fd4055868d0d221cec38b86e10de62f9c6fb8c3902920d4419383e1144e198c65043518872197c1a886630a1e10f41ed8acb176e0a042044351994231941ed828107ea2fb20a4c3ad00a600445ef840f00e205dc5fa80ab18722f9c346873b0d461a4438b86f31bee05241e1868f0e561acc05a8351001e3134243839d0aca2e62626c177081e30fc2888c15026a32ba61cc68d0e761aec351817700e238a44fb8263187105260bb840f00e2314c6268c570cc6143c2928c37029130e6346873b0dc21a8c0bb840f016200440388e2913ee0f6c19383ef07e20fd40a78c8f17e60584603c04701211446331851097cf004430f86170cba325c6258c9b0b0e198c5138b6f16d20c9c2e18c5d16e609fc13682c71872088447e4bdf82ee103c038865d086210d46488c4b054a02ac345868d0e721cec34286a30d761b8404983db000a098c50acc5d050209b45f382730101024e15280b100e20fbc1f883f5190e2f9c140804718ba28540494913988a0a045ef44e197ca0a0462d4149980e04d4628401189c200440a480c3018a322442a8a8a8293138448981491cd239d400341498292138400886709227)))) (q (q (ReplayFast.packedGroup 6 0x2640028011126631c403e80bf18f2001c0148c4702a231b444784271d0a31642d4822b11ed05460038c47005231e430f86170cbe19741c5856d0b0e2d8c50f88f5044225ec12b85a904b631bc4b18595052102fe04c800518e201c44998053085631dc74285e518b2159472b8e7d188e374c117829f18ea05e40b9407d81320014638807100a631ac0bb807d18f20aa4055868f0e561a6c0a88c6d084e31ac0bb8011126602fc63a867104c73a1462c4151800a31ac0bb807100a601f463c82a901561a3c39586d70d1a1cec370809918e2004449981510d56316433883b1145a3aa4639415198f231c464a8429122d01f6002809918e210ac03e8e571cf901f604c800518e210ac6358177002201c449980531d3e02ac346873b0d461aec370807d111e3a9462c895517d901f60028c6b02ee0264638801100e20e2c727895502a60ec406f80e100f9026600284390132103c2098417082237d4714409988720014008865f013217fc131800702a200a447c83ad000a0264131800702a200a448c80310872197c2ff8071028624cc0298c4706a202ac0bc8e550b9231d21a8c0530cba1a34347873b0e561b84359835118b209c44bd81b10442081a1a8cdf718de004403885a907be10fc5b542638872001432f80990bfe0eb400880711266014c32e850306a20f6c3558e410bb605dc055868f0e561a6c13185ed0baa288c5d7832717be1482131c09907b61aac720807100a600441d68439000a197c2ff85030bb605dc055868d0e761b8435d86a30286197413143db86a2140c21c80050cbe02642ff83ad002224cc28783db02ee05d44ac85d087b702645fa85030872001432f85ff075a004403880530cba0f6c6428c490bb617b45fc82270aca0af45d282731ba90f6e04c8bf500e2014c055868f0e561a6c34587390d82140c21c80050cbe17fc1d680110cba0f6c2f685d516e6288c19b82c1044e30ec62943db81322fd400883ad0872001432f85ff0a06143c030835107860ee465a8c8f06ae0e6424384a1187e305a1a8c5030872001432f80990bfe0eb400883db0d5639042ed817706a1176e6428c7b18b617b46fb8c4086a301c402980ab0d221c5c379868d0e761b8435d86a30d5610e4002865f013217fc1d68011028619742ed8433175e0d4413145db8cba326c62e85ed064e288a1edc5030872001432f80990bfe0eb4008850f0866174400883ad013210e4002865f0bfe140c2878df717ea01c4029865d07b632146248c7d0bda089c5b582bd0b5209cc1368c5a87b700441d680990872001432f85ff0a1e10cc32e83db04e206c42ed8c570baa314a2edc07100a602ac347872b0d66089c10343db80e2014c055868d0e761b8435d86a30872001432f80990bfe0eb400881430cba2ebc2ea82639c5231a436a8263144610fc1ed45d58bda198c5b9450f8c3e185c64d858717f1140e21c80050cbe02642ff83ad002201c40298c6b18da31e461b8177055202ac347872b0d36176c05f8c750cc6140c28740bf926614842538487017d143e0bb807100a60aa405586930dea1c6434887170de60044331850f088217522edc0050d56311c12b82a902ee004403880530cba10cc138897b18ea06c41108663174a140e5b785c316e502661d68439000a01c40a180990bb6140c3558df5061610dc21a8e51181e3a2462e4503800a176c6fa807100a610dc21a8c4b192e089c14c81790eea02ac2818c5c8bb731b421a8df481330eb421c8005002201c402985db01321aac6fa8bfd086e10c421a85d1192231ec62e80ab0d1a1cec35186bb0dc2098c1f983da92b3256460640998872001432f860301311c162b787270e0902661d684390bb61784002807100a6197421b84350ba2312c63d82a5044e02ac347872b0d6602642b285dd0bce0af4139826d1c7a317204ccc4b00a6026475145db800a01c4499865f18d631b40bb84351d4a264c62c8c471d3e06dc75986030bb52fe62f68bf8992b0e2c30b861f0b0e31ac6238c7918ea198c2b68b68988331f42d48b6a986f19744aa8c791442289c61ac5c514452fe65b98b6b0b962d9247cc5ed047a23e2338cc6b173231e2018cbf500620542288c65d04e209b40d882730ecd01f66058c7302622fe2002c9330556001402f86ab00fa103c28886711cfa30d4642841d18820f5a61ac423002224cc5d781451d7519c6288840f071610641eb8e8b0f2230121ebc3d7193914462078413082e1044714899307ae324203ec51100fa05dc42a86710ba101f642a807d0a220014355805f05560044038893300a6047473e8e4d01561a3c395869b190e30dc61a8c50990f310463f4c358cba30d2628cc4118c1047608e83e513ee285461c8b99175d30e663f842718f52e6632e83270cc6289a50ac3e5195a109c64d49f798c2109c62e43e5885610d4649407d90aa144400286ab002201c4499805307ca2e6472080ab0d1a1a3c39d872b0dc21b5c50a89f7145a14741eb807d193e0d546198e9293ef01c402980050d5614441f28b991c8202ac02f8011126619744fb8c35864e289c33180b901b632b25ccc7911cd50f9628880050d5601c402983e514663904055868d0e761b842888a33000a1aac0088071186a28b4214842f040630cc64e4a33886e10ac65443e58a220014355801100e224cc0298b991c82) (q (ReplayFast.packedGroup 6 0x396a03ec005126602f40628beb168e30a2008c005086e002c21a840f00220a8403980651266014c32e80ab0d1e1cac34d80a9075a30a4519888502be01f460940a9800a24cc029865d184a22140af8c0f01ba046203ec0dd1c750046032893300221aac630807d014b035c645407d886a0eb4018406588561e42006c00512661974610800d18b5004649980111cb6178403082cd18c20f14633401180fa00142188437086a0044018800f00160a94032407d817a03143c9406580ea103c002805301561a3c39586d7075a30a45198149110a26246094031800a24cc32e8c25001a3172008c0051266197460d800d1889003e00289330cba309c62f800d97b2057a005c17b02fe30544428c2c800b24cc00880050176030c062800b001a2f8c63885951472003c004802902a231b42138e8518b216a403288f6801f10ac517400d90aa002e00280c501860044006803100162a2c3388c74801700c44998011000a030c05e80c5001a003c30f86170eca017c745800b190a321c63e8427187216a4641857d0ace2d8a005c9330022001406180bd018a003400787651d1600c405d865d064e2884645842900162e64341400b9266004400280c3017a0314006800f01761d9432e8c8b084e184430f86170cbe002c45882450aba32ec2be8657143a287c2c58a248063004400280c3018a00340188a8b18d631e462c8c750d56198c623807d0d862da203ec005018600c40068c590d5619da018c9330022001406180bd018a003400783d3142e1384018805f0d5631946288663084e047473c8c65095204d4597848b18c500c600280bd1226031450b800d07a624cc00880bb006201f4294898480fb187c30b838b0ada161c3e08b690cc63132018c9330022001406180bd018a0034007861f0c2e109c2c38be70ada2da43318cb6801f19746388c7f195a1e4c1938b99144232a42d48c9d085e0f5a006c933001e10ac3c88005018a030c0068c6b064e197400880bb0f1a02e2007c005018a02f406180110c22188c30b865d18e231fc3c983270eca002c4588245187a0bfc32b8cab131e289417c86531c6e2ffa005c065000b004449980050016103c054800f02a600240038029006201f421087d71d0a392411381428133014c6f9400f8016004432e800f02a6108c03e8099064e288451385cd014902660058153084602644ae8c85190237dc2108eba82a73a3c002800b081e37d2007c00b001e108c03e80a5084210746e988b680fb002c2118099195a32a4210841d1d7637dc64e4031912231e2007c00b000a24cc0078c5b00622edc1e7841b13fe3192018c7c31d4d003e2078ea4801b098c638400b800a004403e800b001e002400380290062003411e814380a6018c30f86170cba22c447e88f70b96096c2d485c511ea17a46fb8586801b0014005800f000e00c4014800900fa02640088071028624cc029861f0c2e00340a98e85188a089c47e88f70b9623d42c3838b176e17bc729817282a7026403e800b001a001400780070062002403880530852054c05581790571054e499800b0cba0d1c1a4809900fa00342138005001e001c01880090d1e1cac0a9866f04bf014c113851082a72a64622400f801601f404c80051266003c14b815304be10ac15e805f07b50af60058005013224cc32e807d001e0a5c0a9825f085617842f38347069201c40298dd318aa314c120817917ed097e0388c4f061637d460983e5146603840ba8c2a82a701f400782971266002c32e8347069202640388053044e38f435b86af0dea1ce434986c101560b040bc85e714661782007c933001601f404c8005001a10ac7428c67001e264c1d98c5c801f01f449980050132002c006842b1d0a319c12085e50aca3a6462f80710286014c30f8617188a374c2c18e3302e617bc728400d926619741a3834900a63184355892504e2313c13981b1044e0a643b3400b80fa0264002801100e224cc02983510eca1aac5fe80ab0d1a1cec35186bb0dc2104c20b8503001631fc6428c7b1bee31f42d483e107be003400783ef029a09840b0827304ee2f940a7c0cf0129002e08e8bfd06a201c432e83271442054c0a784a10016037c070816104be09cc13b827507fe0af472e8b990b522ebc2e48c908a07105c209809906a201c4029807d000a1d943558bfd01561a3439d86e10d161ce434280110a0631fc6428c3318fa16542128e2d17c9140e20b841301320d44038805300fa00143b286ab17fa02ac347872b0dae1a3439d86e10d761a8c00889330cba0c9c5108a2702a6053c006800b01be058412f827304ee09d42508503057a2e642e58a2d071e121c29042bd98022fcc62180490579140e32e8011064e289c03880b1085210945168be90cc6023c60080491885128632e8a271442197c2ff8c351959105e209809906a201c4029807d000a1d943558bfd01561a2c39c86c1002231a462d8bfd069e0d2c11e8a7514f61714160441381320d44038805300fa00143b286ab17fa02ac346873b0d761a8c209841718fe10ac4c98c98882f0264002801100e20c9c0a9814f0016037c0b0825f04e609dc13a8e8f17fe2fac61e8df5009202c404744138d5631842158e9c87b7036405c42bd819e023a137c26f04e60af205fc05301561a3c39586b3017d0d460bb8c890ba102fe1138e3c80fb) (ReplayFast.packedGroup 6 0x103c2188425085e00341388e41190201cc0be80f90155002e002800111da308432e893302be0374008815301ee01d40058c490d56316c0a285a9190a024c054817d1cea3202054c053023a02aa049c40f0832264c63d400b80ea001400088ed18421974499815f01ca2fec3fe81610022054c0b68c6b127a19fc39d8687001605f46408c89168e2f941fa807e801700440008c6b000a23b4610865d1266057c0728bfb02a624f433e87390d2e1a2c14c807501ba014c055811b081e106c2438521190100060088005126600046fb80bf0d560514062800b1bee0f3c002893300a6185c32f865d0c42024c714888f184a2edc061888502be01cc01183ed07d6103c212842f07de02ac64985ff116e12cc34585ed0baa198c39c8b490dce13f422240939266014c32e80930152057c0a9802301ba0fb42078425085e03e4055807300de054207cc0530d1e1cac34d83ad182638ec6544093800a221404940c580be10c47438df4817f00046fb8005126602fc005c00b085e14841f6814906b2221424f80f9184902fe0088e9f000237dc1e78005018a223c6128c4b0186221405f40c58002188c30b80c501530014049ce31000a109403ec3ad185100b66fb8005126610c41f6802306b2254461183a71849000600280f70002024c35580bb110a02a400080930d5602ec32e893302be03740088153110a097403e8053005a304462f8073023a02ac207844d084632746e98ca0823b014c6f8402d8002024c35580bb0cba24cc0af80e501ba00440a98885000a03dc104825d00a601d4016811d015500b600280f70d56014c347872b0d3600b42d4897c805b1a2c39c867d00a630040168067048232ea049c00117ea004403e82030125047620d841d0a31024e0028933186202ec60f8c27184a306c03a841d012605ec00585c91805024e11380c3000a03dc029865d01561a3c39586b302e6081c2e181b104dd01f60008011000a03dc08e86ab017622140a980a9017624cc12e838b180a047c03e83ad193e050c28e407d8cba24cc0af80dd110a097400280f700a601d404980ab0d1e1cac34d807d1cfe148208fc0bb0cba24cc0af80dd110a0e2c602800501ee014c08f807501561a3c395869b0126098c2d48e7b0235098e0298e3b18c9024e0498c16823f014c62f8c11194201cc249811e841331bc62c85a918f10476000801117ea0474101c8851bb104761c586170c3e161c60280050cbe30c460f8c27183615b408e800b1ba617fc61483d10bda0cec5d4411d8ada01d40028c1f044e030c029817280fb0eb40a14001802224cc03e800100be080a000c11d00fa0044499865d0412000205fceab181d000674f80051266307c6138c251836030c11380bf0a42129c601817b000102fe00289331d4a307403a8c1f0186002c616841f017d047603e80111266197408e820982be006c101c3db1be9052600289330c2e18840a4800a82a724cc5a38be282931484740851c823b00141d98c2e80fb0044002893300a61974207842b086e10d403e800b023a22140af802101ba09c40a281491922303c03a8aa0829310ac6ee414593aa2ff462c411d800a00c621584351169004600280f7126619740088031184232140af8023023a16a463e8df707da31ec21283ad18fd04760068031802224cc32f8031028a1aac052811d017610e41f483ed1d36322a0a2c031000a24cc32e8149028a37dc1f68c250046057a0a2c14900222fd40188933014a05120a8cb4717c1051600280f71266014c32e8c251862306c61380bb00c201d420e827f050209b4166814518322f6c05c800b185a06cc11080bd058a198c5d285c312410526018800512660544018893302921484243851d071600445fa86170c42054c4428e8082a70e2c602800500a630c460d8c27017615b41aa827f071e306436d81b304421bd435b820882a30fb4011835912a238920a4c011006224cc1d680a50c2e187c1c58587000a24cc6148c31183630b406d86630ada1f5405c40a58cba029205dc0051c5500c601880bb00221aac49c811d800a03dc4998c2918623a2c15f40bb800a00c40a1800b002203dc499865d17ea02ec50a8149110a057c01080dd04e227dc2d4811d1bee3a2c649411d823a01f42138c90829330a42138c248287001407b89330cba10a4101842f185232740af85a9004209c463040bb8c2e004430f838b0b0e00c400289330c4202ec7458cad1852313c654856d110a198c60984b309262d0a05dc005001600445fa86230c2e02ec062c885062d02ee207800501ee19746188c1b184e0afc03a827f050209c460c8bdb036202f45ee4031802200141d6803100160314355825d127202ea062c005075a00c4005801117ea0312018c0b5000a03dc4998eaf028a10bc01885a919210316062840f1266014c32e80bb110a057c01080dd04e204741e78df7176e303c0398aa0823b103c00280f700a6047403980ab0d1e1cac34d81430b520464608414380a6046460b411d881e014c00780750156397c4be40bb818a103c00280f700a619746128c311bee0afc613827f050209b403a8c1917b609cc055802f07ea39cc04040a982f6305c60880938b523022008c065000a24cc32e8011184231fc0af801b191a10d404940a582be006c646401180ca01f40088933014a019403e801117e2))) (q (q (ReplayFast.packedGroup 6 0x98a2f4c64704b9176e2e2866686bf0d7c16243898b66180a1c0c38100320e222eac047080217461ac83828b9b186418145c98c4e0ae22d7c6451c0d165617282628ad30de41374567824e158e32684b28ac30b8c283455f8c9a0c422aec2cf0bf9156e30f86608a33189418182c1009a0d6c1c1451188c60b32287c3790571141e32681270621140e319866089c3193409384cf095912a629f802683cf079c23f40bb8c5e02ea0d1c11104dd01d629f853d004d01ce03a80730b5d06560d181950171129e08482cc892718bc330432d85c20cb219fc01503f10c9e193833e87c30fa438a83ec82ef05dc0bdc17507c105de0bb8d1d02fa34fa0bbc17b02ee05fc68f444d81b211321f0c17902ee34aa006c18701b2003208dc05509260f8436c811a894316f4205449f8c1e19821b1c36306c218aa24ec42705891216231827e89070d344404481886a0b1223fc2e319bd063602e818c88fb065c05c40a380ba028a22cc5f90cc1113629681ae888b0c9c0bb807088470bac199400f8322003a20fc5b50cc110760268382883700fc032420d862e1a74106418d831a02e21fdc2e1065101fe1fd807e88330d5c24e81b0882f0d5c1c14413804a0e12207c62d0cc10286050816687ff10d428d4331873a0cc2064c0c900c90f961ab838686bb0d741ad862a8473014c11c831685170a2c330431581b21152186c13300df0c3430e8314801701bc00542fd80960bf202cc05917410f8620d898887bf035c16e43dd9b7e36f21e0c06f1479052e14f85ea80cf0f0c1e0405380a6019a038c0710295081e02b820684c301cc130414d80e20532105c0570415083e02b820e841b015c106411b80aa046a03fc06f00fd0f6e399870687b31ccc37743d78e661bfa1e9c73d0d7d0f46395869487571ce4389439f8df21bda1cec6f90de10e6e37c86de87331c8c388438f8e461c221aac7230e010cbe3a0832e86a31d04381433b8e761ab2198c7290c190cbe392860c82cf015c0b3431781c2015470e430580c23742181c62f0ab90c0631983028433017c10c42ff8cba0cc2166c63108fd0b16030839a858318bc2ad42bf8c5e158a15ec62f0abd0ae63178560854b18c424242818c62120213fc63108f909be318848284c718cc180425f8c660c1212ec62d0cad082632e832e840701841ce41cd80c20e7a0d8c0610731060e1e7809c82e7190c703416d8c6637ba0a9c35f1bd100060008bd682a300045e8414980022f3a0a2c0011795050e0008bc8823f00045e3411d80022f0a08cc001178103e60008bbe81ef00045dc40c580022ed205fc00117a902ee2dc86608157030c49e40a98b7a1012053c2271469027642a800880fb14044a9406d8d0a1ce4350400992720022032c05b00d900c601f8dda80130024000809d177500be49689670636250a004c009000202745e240098c46185c03e80a7064e01943b286ab000219745e1802f069e00241a58a10801300042838de1001100be0008bc31796197c5eb802f1ba617fc018406580ca029c04e8327000219745e583d917ad029e3b286ab0002188c30b807d178101963b2809d00c9028e0c180b8813b188c30b807d82660c42032c07d00022f240328bcd07562f5204cc1071205024e09080f2810306e40fe407d886a264a018c0010cba2f045e683270b5215a2017c0011782141c5cc8bd0805b164422c40118d2202aa007c0db001b10a405c400b92e60202002c6810bb900060008855001600140008933005d002e000800512661aac007800b168e026c006807b0d6a1dc41ee400d800a000400580071266003c02f87fd0cba0d1c0d080b9086e0c2c0068c0b02fa31d2007c001000a0c2c355800d1ca202ec42a8e74801310dc6fa40058022002c006809d014e000400289330cba306c60f8009183a0d1c1a4825e8013002c0028c1f1836089c0078df7184a0f3c00080f70c3e185c01680090052161c35c88b3111a026c2ca807c805b003404e80a7000224cc32e8431068e17841a485e70131003e008800b001a02740538001000a24cc029865d1836307c113800f124a09c4139834703620732007c005001a027405380011266197405d8c1d068e0d2404c85e700621782006c00112660034007802d001600be0628006801f003c000402d802200340178df700020014029861f0c2e306c6128c1f044e0a6401680090052161c210856d0d8a1dbc3ba402f9bee001449986230c2e3a2c189888511690036000800d001f00bc42a8152801b000400689330cba0d1c355800f1cc200040028c1d052e1b92007c001001a24cc32e834700be014c04987fd02be037400581a10172103c05180ab00e601d400740a380a61a2c34787390e5619f434d811900020c2c002805300c61d246058e5912d5024e000800d06161aac0028c2701762ef4601800b183e398c207841913263092006c6230c2e0034049802f8186000400286e4801b188c30b800d005e024e4428312805f028c0028c2718360a6414f82a7183e3074618827f050224940328c1917b609cc614802f140e0fd471c400d801a0046442888a801b002c0028c1f184e306c006841b082230b46e98c28801b089c0028c2700ea014c05587750d1e28ac60e400b90aa0006002893300a619740088001184223b4442815f02a6008401180dd001631f46fb83ed18f6) (ReplayFast.packedGroup 6 0x2f3a42fc4e710bd2f3e27484ef10b12ed62128bb4978f13a45e34bcd8b9618f43324bcb89d22d7a5e4c341144708545114bc789ea26ba5e2c4ef09d22d525e1ca79063223ea5e0c31f11412efe27484f509de2afa5dec4e909de2d5a5ddc4e916e92ee618d8a86976f13a44f348af863e22ba5dac44b07d12ebe18d88c4975313d441d4ba589ea20da5d0c6d9061d2e7e280866497330d443964b478e6a0e3c2b74605874a181258cc5370b961fca254c2bf06060df42544b11859e0d3a550c4f3137d2a661758a958c960c4a545c4ef10dd2a06277880694cf18341a08a38948f193409384ac948b112c2974a3d889617ea51cc6d90e7928d62ce86be946713e44d64a2f89ea2062516c31b104528ae18d8944944f14dc2e585aa85ff0bac1a082fe9447192c39e436586ca0d64160482b9442288c41584f11085288e27984f9154d288627a84ef09ee20c2048c0450121287e42684f91561287651f84f91035285e18d89ac942b162c36848c3863a230a483c31b120d284618d87dc940f07ac14749ff8c7629b228dc31b0a35236e18c88da93ef0c6c52348bb863a22ea4eac31f11351fee21287fa93272624333498f8b961a3c4c4c335069d261618d8a4492fb1974175865692f710c42f249078632241a211c15908451fbe18c87ee8ecf1d9c3cf497381620fb2485c5a70b26242a4b5c3ed084a103242ac855153525762808b2683470dec0d1470f8e1e0f5c35d49598992130459a489d863e22724aac31d1181233e18d831d119d254e00c81fe92a30c6c53d4947863629c24a1c469004d24f618d8a909273064c05c44938cba124a499c31b149d087e10f8570925b185c33041c7838e06ec18148b3916626f248ec31d1239246e2c786d092330c6c54a49178b461952489c5c70b1e375a481c31103130624075815891f30c6c52a48f781b2115a476c5970be5232627389e4916f0c6c54643a3874615ba45ac63d0b8e1992459c4e7137d22464488b1891630d1418848918b8e2c42447c5c50b962e0a446c5c50b962c4a1d6c46b0c55019e1d680669117141459948858b961c2242ac3190636246a3eec31f0fb91ff618d8a568ff710c42ff47f58b862c5a3f9c38d0add1fc62e285970e111f6e35b86550c7627623ebc117092d1f0e2e28dd68f2714d439347918636298a3b8c77115211e3618d8a668eeb0c6c5cd477186362e7a3b7c5c70d1d1d9e18d87ce8ecb2e2c18d8a808d8b0c6c53e45ef8ad61c2228dc31d11910f1e165834e877b16242f743278c7a0f1a0bec4cf0a35046e0be811a85430a8419340a78532029a07dc0df01f50ec61d883bc854718c43624059854601623a4c5890bf111360c3844c878302f41e040c98cba0574011815b016e0fb40c58008807700ec0644741808a080220cc43308311cf6175830e8d37074c34d473b804200540ff47398c4e160a399c629062506ce0d9821f040d1cae21b872983221472107c1b7041d1c9602481148e4713a427b84f5105d1c66320863b0c7e2eaa38bc5990b22168c5cb43c38c9614ec2be43ad875a335a16ec0d305b9019e1d68ce100ce33921d6c3ad07851c562d285a3121d128e251894686e31fcc3fd83710fe91c4e315835d0e23150c01347098c6e371c332470786ae0c120e7c707039e1fc40e987fa839f073c0e888088e0f1f6c3f481d50fb91c0e16a85b705b917be29985f90b8e17ba380c047011d1bfe00c81b08d4b1a943d684bf0f551a9626284bb0f710f4602e8061095602d4059851c81f700cc0b180fa80db0f443524037806e01b237cc5bd011d182e160862504dd0f2629d82c0878f171c2b743bb8c160f221d7c3af077633421dec3bd1b120f1c6c543bd877a0efc6d043b1874e0ecc1d88d92875b0ec41d683b31b5d146e326851a8def33741d18cd48307060c0a243c38dee0f0c1e28da08def366c1e38d9c8deb14ec18146f38c4a1864257421d843a332a305c39b0e6d1616299854a8b03161430c85808c0b182c30284948ad3118c2b446f18c6e1992377c5bd011a1032373c1d50aa51b962d982c08dc3018402e805b19c633042478cda843b087466645c98b92337a36fc05f00ba0b8c18946db80c2017c272c53b0b050cc632083311c2501fe3128629039101b6060817902c6139403f806d02990a0e6f682c483830704141826a853f02c42f2414d81be058c0a6420f853e083a36cc1c104d51b5e18d89d68dab197433046d18c721952362c4630d87193431546bf86de1aee29a854a8d730db42ce854a8d6f18dc32a45d186060b0402685d08d6b170c29b85aa8d67011c04b46af8b761982356c3d70e3d16be375849689a313442d746ab83de1a8e3138cde8d43132c288469d8a6a153234dc59b0a991a5e12d85ac80a700ac029439987321b4234ac1c104311a4e2d986608d2323841b688d08a37049c231827f095a12bc219851a838b07140e3862a8d1f18f4333468d81ae22e2345c0d70d0f061c05c4685886a073211ec23d199a08ac6b2423d847e089411e8cca835b06b439646838b2636e46b6856d1b411a0629a85508cff17cc33bc6790e6919c6077815e8cdf013401346578a82190e325862a8c2302c410c801700c9183e21981cc86bf10b41af460d86820bac10444dd89ba196a2fcc5330a9917be2b883510df517b608382628b3f167c32a45eb821e)) (q (ReplayFast.packedGroup 6 0x17b403e8c6c92a313044e74885910a01f462789f292670dcc137488580fa2c22302c07d0bd218144f84713809a0e1401281fc892f1ba424b4605989e324203ec4e700f9167e324871282ab045c037407d82aa28e403e45518536031c71a407d82aa15442f685e90b3e1814499807d096a04245d082cc80fb0d0430686d90e7a192c03e896516c60754299858b142a37342a6407d8c6e0c744a88c9303aa01f4442896292a3162c2cb88f516222d92499c551099217a42f6855102aa167c302896916de2cbc0ea863b1926162c5338b688c0b31444f089e713b21fc44f18bfb188d167e0aa85510bda31a463f860d0db21cf43258af70c0a18dc499807d0b3e258a499c1d51926162c2778af48b3f172c2c5870882ab055470585510bda24cc63f41558bda17a4017815503aa167c2a88637063629d429a8c02926713bc4994605897e1314572459f82aa25442a841558aa217b42f4865d0c0a259c318878318a2278462689cd188e167c0d18c3f0e5a37145e689df0cae30740aa4c3f8b3a1f6a2cfc6370c36167c3a28c9f04b116be2d7872c8b3f116c39883d90b3e285424b88a113be045c6e449678bda31fa302c5ed13cd15462738c910bd215442438c3e8aa3328c64885e90bda27944b38b6d165a075429a85010c7e042465387430e8a154437e83d90d021a741b482a5096a1812653cb6d0cd22f3419a8c9b16cd15463a187450aa21c9a652c3a50929328e2f48b74994307740f68026993f0cd460f4c9d8636272a64dc64b183d32663268e1a992332442f48bd68d8b1b144f44c978636270264ac4ef16191c3e3878c84992719546e6869c992317a45e24bbd8dd61cb25c3c4e916992c265de8b08911f29bc2748a508f7f13a43df4887911e2e1c5c8455188b615420e9c1d3110d323e2778b1c991b19cc34e4c8b89ce2d72644c4ff0a022caa03ec4ff00f9321e08484db0599321629a85ac98ab13bc62a4c8389de320a63fc4ef18fd320e2738af29903139c57a4c7f89ce26f263ec1d518f716342fc4c79895a12bc219851c98ef0b0402681f898eb02dc22a4c7388d2373a638c4690c5531be1e78369080931b64df84e913b531ae023817098d3139c2778afc98cf0acc2f94c65961213d456b4c6389ea2b4a5c3c5c3170d0b961728c2715492ac663184ef09e22ac2631cb0709ea2b5233bcc390cee246a630c53b05792efe2d986f495e316cc15f4aa5977e2a92459cbc711652a9e00b802507052a9655384f109ce2a92553caa709d62bc2321c62f0a76190a62fc1f1057d317629f81df0571316e2648a5098b331644f884c31391316626484c7137d314e27784e914dd22f618d831d11792b9e57384c30992314a62ac4e715f12b9e57384c718a92b9e57384c1160d315e02e805b0281315625c8b3898a712f45764c2f8212136c61782cc98a3279425f89cc981314dc2e185ac85cb30241728c4f8226098a4eccc4d13ce13f44ec4c09984e30246254c4d8a0213fc4e64c4b988e26c24d5c5a30b4e22aa457c8af135531262e28708988f13c427389ae85e713c4524415585e6009c0aa8c10988b139c4b342f385e20bcc0134c43888237024b5c96b08151a4e317869287cf0de41ac83e6988317143784c3f9c162cb261ec4f1158d1e5632582150a7615fa1fcc64b0f290fde1fc83f719ed1cf61a0873c981330246138c211853191c70f4c0998520de40ce8c08985330a46138c08987714143784c398b8e163c2f84c37842e30d62c1857f186710d40d84c318b720de415f4c1f85d6307a51cc3410c1a193451c4c278c5e309a57bc4ef09ce2bda611c65d004e0bc43894a678c96299a245c5330e921bec1aa8dc506a21cd445a83270916246a41bc837184530ae6128c2b16a130be30d8e1e985b0d641f54c2b89d62b42614c60d0682042436c826f0c361cf2613c5b90da92e8630d86290c1a0d045d041d783ae2782612c4f109ce2b1242fc4f310bd20de27984f1106d308e56884f910d50a8e32e82a292bb13fc4ae4ac189e2139c5604c21984213ac2738ad498432d542788ac88c13182417d4c1f9472082260ec64b0a8618aa60dcb5f09ce2df260cc50509fe2ce260bcc1516aa13b44374c1589ce13cc43149b1936213ac4ed4c1389ce277a44fc31f113d30461358332981f277427389e8981b303440384ed13b5303627384f31009302e084826e98130c6c602cc05148613ac5374c0589ce13c45204c038b3a13242a68c019b9a1952443c1d5110d2ffe084860a97fb207c273882085470bac1514bfb8c621b262da86d48aa31b241eb82fb17d615425fcc36904dd2fde279876097eb14fc0ef8302879316cc1e44bf3821a009a5f8c6490c552fb626c852e97d70da407a826e97d32fa441d84f110dd2fa627c84f315a910962128be588621802419cbe509e213cc4194be797ce290c27c882097cf13c4279881897cb2b3427c886697c72f8c56b84f910e12f8e27884f3107927164e289b109f2201a4e2c4f109e620023fec7fd13890d962d9836497c30b3c1274a2795ea13ac555470d8b96289c386868e97bf18b432e82eb0c8e18aa5eec5b306ca0faa420c84109ce13b4421484195e213cc4204bdb949e139c5284bd989d628fa5ebcafb09ce2c1a5eac2c7052926b64de84eb13592f462db86d4892716cc249488383aa074c4414bcf89ee) (ReplayFast.packedGroup 6 0x4641f642e98c5e16cc36a819d05d22bdc4bc892285d322bc44e82e909ea22ea4bcc4f511b7236c4dc492389ea292245dc8bb132d09860ce88a3124609824b9cbc313c91a5e29b869692b707e44aac1b9193124964aa899c9247067444bc8bd114521f617186568ff7131c4f6459f89d22f62062c4630b3d01ee08e807b0189046608c87fa8eef0ddc232826e8baf175c6c246c3954631921b2c36507d60fb42238be48d53198c6ae45ed927e13bc4a245d79b22198c6ca45038b660f2428186f48b9302bc63a45b1831a0a7c2fe4503809a25e41c142d58d460b5208cc0b105a901ee492807b04ee046219fc627037a31da010c021067d130e1ac8026813316cc31780990cc112761c8836680030674000448187da0022222c62904c5000624980008107189415c40018002020c2d984450572189460544458002020c084826f0c5201145ad8001010609bc152861b1b8606e4150c13506250a5e31780f9020718bc1d68c7280b31c642d8400180b2020c2d9862f0002172402281030ef61982000c0830b66000415f428584323262000c001010616cc02281f90a7e0b02130c4ef15ed037e06f84450d520a820cac433058903e617186c280b3009400080190b66020c29e82b903f217b431185028003020c1e4803b0b6618bc139808d032a198430f82b907d60a141438923028a002408c85ff023a00040038297093a16a407c8143036e01642eb826088ab0e9466c428b893a12043004195811a020c1e485b30c5e14f415c8287032a115433086210c2e0a2c1b38923001217fc00384490626049c0e64455811a2a920cac5b30c5e0652174c31b09860c7c45485cb114d0a2e3fd83e8832b188c330418d8c062d242fe4083892616cc31782e90dea020c0c6828b0ef608dc0ca418d9ce21dda042c64b12b5020e2d980831ce225cc22a80831ce20ba42d986f5008e00ec042806700c20d5c081cdcf05ce040a042c0831ce20ba42d986f5008e07e401281bd03720e0c04282d50c021764325830f031a0c4a041c2e90b661bd4046808288ab16cc43e837908aa39c444b445590fa0de417485b30dea020e0418287132a115245fc64b152e18aa22ac60108aa109c1e1487d85d216cc37a887d0b6622fc2d982e909be192429d8047011a020c1c183570afa26562ec84550c051dde3bb860292e70de444bce6f019a180a261c4c3112e0cdc6eb48bf9ce2180a45ec4ef1139227e44f899b063a22fa44ec8bd113a2662351c0af068d0f9e4ca825b1409040e081826285d30f9c3bb82e8875b19341d644018d460c0a174c3e717420d6420089731cdd0b9e17382e9004d2e861f385b30c5e248c73885fe952f0bb454b4b5b80be2b92491c92f0cc110965de8e1287cf248c1438b5b0baa10941f34b5b92460a1c2d9862f14612d666dc8d870cc636da5a4c42b08a92a5e1778026885310a422a4a318cc217f4497c92f001119ae332866b0c7a28c419b8a96924702346168922913f0c6c44f4b2782921982559c5011659248e2d98923051e00ec3178a3783061982491c5b30c5e28dc05b8922912f0c6c18f8896946f020c7468938918728dc2e58a309147230c4514aa389de13c4559455b8ab60c0a491c34700121982467c7d10f8e13f43de48af915e233c491831915452c8e326846b05de18aa584c4610a0a384a11fcc59063608fa261c31f0636164c453415f82e2064c0af423d847e316418d8c59047e08f426188c295ef08f452d4af5824e01ba473c629061d090e2b384de847f08fc52d84c3150908fe2638c5a847b239c18c89c8845b08f4121823f045a3322073c0e701d218aa574c19b127127c6177864301da220418848af915e28324adc30f12b60d1a483c31d1195230e48388c31509228e4f888a3063e267a53ac43d14e92b9602e80b3068e01ba560c515025612ca53ec639168529d61b584c31b1d299e64e8a5c947313044eb47f18fe22962515c4c709822ba24f6c4c1149926c626384c115c91ae629a86b892d31adc32a831b13fd259631b863b16910f3e12b83ce8b6318f45a043cf879e16c242ac8551409258e1ab82028b5714d42d5488f8b1a2e9a3f9c64b0afd1fc618d89c688bf117c22e8a5e8cff171433f86b68db3170c3f9460584ae1c3a1eccbbb16450b960cf807d85d60b9403e85e907b22df430289e90636067453e4605989e01f41ec82e5170e2bfa1ecc07d05ca0f642738b5a87b31fc451c87f100fa181417284e70c1a1b645608bfb16ba0f64593873d16c212fc325895d16b2163c62447f185d60f6403e82e509ce18145388c4f0636303a302c07d05ca320a1ecc07d0bd20b9460d407d85d60674302807d0bd21d943f88e0b07b2181403e8a2b07b2181444781d5063636fc31b859d1925223e1ec860500fa2ee21ecc7f11c160f62388c6490c561a062a0871087b301f42f487f116aa18144b781d516722e4c60c863f07b212d408482cd054a186c1b486810df6371464f866887b317a403e8b550c0a2ce4230896f1726306431f81d507b219a45e6833519362e121ecc7430e8a1bf41ec869d194a1a023f8c19d0fe122162a182130b051fc6648860500fa0c6c447460580fa258c3028c4f13d918164b1860500fa25944b4896300fa259430288851c16276c4e785050fe227bc5fd89b092d3382c4a84967983a009a4b2cc4f12c7))))) (q (q (q (ReplayFast.packedGroup 6 0x12fc21281090ea110963c180b3003605840ac8d45028e1df417f8dde865b17a41968ddf084a175430d864d096a129c35245d5865a377c212861b0baa12d425384b6884b10942f480ab09ce1f122eac64d0f75121e2f487a6884b0cb42438425015619343cd85010f51121e18d8425015619342438780884b0cb402f805d0baa0c6c325806f0f0e10943c545d580be0174325806f0f461ea4212c3350b26066a196c6df0c9a175419680ab0e3219643e384610c961f542128e188cb302ac3258659066a066c2c984e70f811c6627387b68dbf02ac264832c8db702cc00d8659068206740ab465980be017403745ef89de13cc3a945d58c9a0eca2c3c0ab09de1ed22b6c45d092915ae19a806e892315b42f7432d865a17a43c444878a021e2a1d9c3b301550cb6326832c8767233c28084ff0f6d0cb605a80b30a3e02ac2f487d90f760c8c1c6864b0fa50c8e280834900c2017c02e805b1a5e336c6b3822b00de0c8c19a83410d9609643cb8e430dc61d0c18b81670d9e0cb2061c0ab09de1dfa055c0ab0f72193406186290ef1030e05587b900c2017425784cf0e3102ae05587cb00c2017c14c80988157030c02f805d00de0cd436f876d00b609440e580ab0bd21f3c1d987c90a66162c2a686fb06aa1f446e287351c2e123450a43b38bd21b7c3b681ef0ece1e1214cc05f00ba041e31386190625030e02f805d00de0cd402d86df0eda094c05584870bd21f3c05a80b3059e1f4428f87cd0aca02d403085e70b8e244c2f1848d091e368a055c3b30bd21f3c36f876d00be017402d8013003a02ac32c878506361e7c0378341066a1f443c782e1018615ac12982510f960b0c32586db0401030e08384b5076617a43e7863b00c2017c32a819b1bae1cb424885c10ada0cbc3e585310b0d02ae030805d00b632fc1d984870bd21f3c3a680b50166017c028806f0baa3414708878506361e7c1a687d10a3e349c69780c3053202ac285850d1c5d175609d810780ba016c0a087bf0f5a210408385d4908317a43e7801b00261e1408a831b033a1e7a3dfc05d00b605040848ddf0dbe1db402f805d00b61d66037834d04a51c663df87ac8767018402f805d00b632f469183b31a491b7e36f85e90f9d1b7e18e87850cb30b8c70a85eb0cb11b262db82cb0bf91aa632586de87e30fc42d546a785560d3a32cc7ad0bab13dc3ac45878c96161a25bc4870d4a1ecc25b87ce87d30fa42da8bb507c116c670881fe877b18f41de44a1811a12822cfcbcf1081143e2dc850e81e316ec07842c9859202e22adc1eb0de911562e085f0875b012c1c1437d81b2392a130c4d9059906b62f285fa833706b435b4001833e00020bcc3b119a61154672416b825212bc0ca84ac81fb04a4189409d952e0eb2000c09d0b6600041bc8bfe800305e40ce8b5b0b6600040cd82c10a7a189c3128bf5013a098401380fd012616cc160853d02d625aa0cdc19b0aae189c312809d06ea05e42d9819d095203f404986190c4e03ac1be449382420c4a1bec65906210d960938a470c52157a0cdc001013a09842d98bf506ea009c07e830303360d9426f8a9702420df40a0824706250d9601380fd08d6048c54b80f28337000404e82610b662fd41ba80270606124c26f8365033605ac20484471271130e53984e714fd124e000809d04c216cc5fa8375004e03bc0758179033a19642af437d8c361874079436581fa17541b28171049603ac0a042618b660df462f4179813a18bc364409d8b660004317809d03d6156a04ec19f0b6600040bc81c7013a14ec705823d8c96085461a409d8c5e16cc5ee8661013a16c20e3c53d06ee0b020bcc00102f2068613083c882f318bc2d9800102f2071c0d08bdd047911662cf8a4109ea293a1fdc25b07f508f651886610496060a0d0c2cf0341071e15f83030a7a0e0a0bcc19f0b6600040f88c5f0082095416783030c4e187c00c862f00fa08f422c82030c4e01f4249806681bf34ec6848d53038e35346ae817901bd124e11e84de882f16cc1bf8c5e834315740d0860308921792200c6270c320c421afc53f03be08440e442f3824a0d1a02cc63700b109862d986f50a76085404c81f1082d08f609388810abd06860d0818c8133192c2c140018b66026400081f30801071e6a986a91ac10006130800081e314fc0f18302800302640ce80010b66071c1e486f50c9607d40f186db047a0dd40788271052216cc37a81f503c6192c36d83c906ea03c431786a7098627c411b83ec81e319741758643004e03c40748170847b071c32586db013216cc37a81f507920e0c1ab83c30bb22ba20e3c099000216cc0e38291052a06ec24982f2838f067404c80010b6618bc2498b5b038e067c0f18031146e08f41af87191136137c59346a78812116435380089137159c31482848e3310bc574450398322acc5aa41c78b660a4c0e3893a894b0bac64c42f384e20a42174c64d18e1044e38c8a7c8133026417481131c210ba604c826184c20de460583790c4a1b92130c19f033a098445182f309e2236a130c119033e228a08cc119063e0c6c278889a823313c445d4099833a046404c85b30dea0f24026853b0c5e140c010833f03f2192c10b8375003a0c4c1878583186a04ac2528c23068d046604c819d0232067c11e4119833a000413082e90b66112c204840d06ea) (q (ReplayFast.packedGroup 6 0x97a04fc5b70b661fe4433886b0b16172c0708743013d038e3f3802b002220840718175859e051e10a824e81c71f9c07180b58a7602d2071c7e7104200ac0088e05003721bc43688670b2e18dc43585c5003616f43fc80e10e3a1d0c47681750bb5038637e867b0d3a32140ea825b100e05b440b401b90da21ac2e2886f10ce165c31b88310b7e0b0c1a783350bb61d0c3a386fd0cf619e400d40b5842a192c39f40119042051c00882150c9602d407088670aaa1cfa070c1471c0a21bc05a886d042a18dc0e5859701c60aac07085f30e3637144b8826681c73814437859701c208aa05ac64b042a16dc16785b304a600fc0998201037a0c4a008c821039621a4008886d0b66219c05a80978bd221ba008c8690396179c2e38011066a01c43b788670e8616ec0f885b90ab219ec43585dd1062025c1fb86b48023171c410834f05560b0c3fc85e910de00442c7881701c6096c4354147828e21bc12e865b0c3a04ec131414783de219c2ce820d0c6e07bc43381cb047102d62c585f90df6371404f886d00e205d40b7409f859e263c435402b90421f9c0158147100e02d413e809f0bfa21b204fc7e703de219c0e5827d01c2027c437859704550a6e2cb836f098e154c6e6891684fb02d40f7886703960aac167824510da17a443780e102de21a42cb88ed0e3a1bf42a685310fe505be2e387490d5a23b205ac5c103de219c0e5816f10d2381443786371c0a21bc05a820d0473324c435420d896a131c260884310a6043c288416f816a05bc43682cf1622027c19a823910dd05be31e80b50a6617e437d83510ade1bf438e83550e6a17c42f983a90556246c04f886e828f00ac41087e7028e05bc43680ab041908e629986370cce375c3a187450dfa0f6c1d1854e841b0b3c0cb855d06fa180a0b7c81705c2072c3f380ab0bce05bc43780e1041a219c0ef81f104fa0cd414d8215032e21a40d3858f017208e4429864d0a0e049c3148627152e0b041c883750966114c4188437087e36d211cc58f098208e4384429b815601bc09080270a7a071c160884306ea288213ec6370cce1d0c36385a305f6375c23880f5096a1304421851110a5083607086370396165c13e8335041a199a13ec1cb04fa0384133c5970c6e0834133866484fb081410a83bd10d1099e57a88530473141442c422b8c6e264c106c7430e8a1d1c37e87310cf2154c32a83b50be105be316892d04b9051e32e8011081e21ba008c821064a072c1a0860d05d6095c588886d144621a42e3858f0a0e214c0a388670022038a0a3c58f091500462c785c70eb61d5c0f587f9055a0ad40088c390982244c384817f082a1b4a008c75b0eae1c7c38d87311b8a246c3b788b5096a13ec0bf8365067a214c4c1850b0021038e0e585f30e3a1bf41e9874910ce07ac13e87f8805720843f3814710de038c433820d10da165c01582ab058611fc40387f910da05bc38e80e10be505be0ea86fd0d3a21aa015c82101c6219c3f38147041a21b4127886f0b2e18dc3ad87e70eae081410a88690a66171c1de8571071e0f6c3a3871f116a1dbc61c85f302fe0a6c0b7802a841b02ac106420f882a05fc2a8420d859e180c2fe82550856035423e40e38fce051c4378637015602b443680e10b9a2fd418182bf0a62189c29d853d12c221a42ee88070b1e358c17c8d1b0096009c07183130622081419a85710d1e082e1c78746835f19fc0bac3350d4d05a61dd8654828f051c43385cd04b9051e70288690c7a14cc0b4886d059e180c0a3825d0cb6095421c870b0c8a12d4031839b10a602d41c683cc82d3381443485890b8e05a415582c30be61fe438e86fd0e9205be0ea847f100d05a6702886902d21d1c4c4876e82d3171c2c4853306aa0e3c33c854b064e0e842f841479c0a21a41678be10bfa097410285c10c8a15dc1c6885281c3171443540c783de11fa05ac58d0b3a21a4702886e815b0b3c5df8e22814f399c037409f81563814434834f066a0614038886d0c060df42fe40718ede19cc3a4402b818e105471a401b8be20fc435d400380e200ac00184b5065a02ac02f805d013e006c18e805f00ba01bc055805f00b606741a6825309e61d3a04fc78b014e0a6404f40a780be01742b5409f80c2017c12c87450e62160c70c878680e300ac3c0805f00ba016c18d831d0f361d643b5402b865a02ac2f4801d033a2fda00ec05f00ba006e5ad82eb0625000e02e805b0282006c00187bd065a02ac00e84bf1c3e1f6200ec01b00061e2c05a80b30a3e0cb402f83b30bd21f6418d87a902121cf436d87630f3235140a387c68037161c001c0b50166147c055801b0026000c08a801d0a021b842f484b700ba34d402f8d6b045605a40b78d451a0202f40158238803b006c0098003022a1e042f487bb063606743cd400380061edc08484ed0ea9000e1d985e9016a02cc28f832d015602b402f801b084a000c3e281090ec205640d78323003a123c6a281470e7a1e5a00ec05d097a34d2001c4250dc202ac059806100be017400d84bf1b3e35ac69a8491003a05840ac8d45062e1a7c722831d041a082c04f80030471007605584bf00be35ac02e8d3500c2367c24884250dc202cc00d801d021205646a2817501c20c5c34c869f0cea3914038820f064a35d418e80a704ce2b943a782c31afd10962f480ab0f12) (ReplayFast.packedGroup 6 0x18f43a640eb85de03aa291c63f173d12463188644855b18e415641c58c2617d206dc0db0389040e2918102867b1924356409b8af2177a03dc09b00f50b7612482dc837f06fc19e43f7899e0fda071c64901c5044e32781128777118c1dd40cf819e1242062c631018919ae378866a81f318cc07c41138c6e044a3b6c64d15811dae1768c1c8e0f1674485414d86ae0d8413740fb82a61c1c204406d829a01b407d4733809237aa38cc61b0e6517d630c86270c3e1c6221cc2ab087217d236ac6d500f91d5e22d87d70d49075e3ab81d68ecf14ec1d4857c8eaf067c3ab45af8b5e1952253c4d9094d1d5e4f084ed101902a60a980a887430e843ab46d58b7a1b520c5c18b02b51d8e21588b88eb7080c6d047598c62107a3abc5330b1a15ba28dc5bb0586281a256c8550a3622a418f89a4864b0c945d385cb17590c962e285c717450b165d58bb30b862ec20e2c42b038903be17580ef02b9006632484ae801b109c06a805b0492006416286490d1a003435284ac837b0c940de474d8a6e172c2b8447d88fa180a17dc2e105f50a5e17182968e8b0cd427d83648e7f0d0417585068c13049c713869b152e256a040ce1108fe042c040454d83aa1bf436386090a991cf625f8c9284f309e42bf4739866e0962398c36f06da2aba1b5c73106d6235a348c36303610dae1b586908e630dbc34840cb81960252074c0e9128516b6260838d168e38621ccc10f059a18a4232846719420c02194c5ad07320ca20acc2e30056259a072c0e502b11c661b182028e2f136c5c9470d863627ca173c63305ce1204315470b888210f456346ff8a062e4a370c7170dc216742c98b948dc31c5c5cd85450e2e223a36fc6650b3a300236dc5b703d22f52075c34105fe03ac18846d988c6119411e46d3824a0bac45846b58b6e0b2c301463586f609ba192c32508fd16c6171810b0601040e31d86390c6e18d43e38b57165e2da408189e7024e134c18e88fd042a372452384af193201bc2898395152e01a434d868d0499040e31b86350f8e18ec597863916d2040c09384d30d5e085410b847f0b6211a41ca84ae8b631a6c2d846ad8a820e542be469b809200fc0a045b1804e03fc2d841038c6e18e45b4863b165e1f1c31a853b0d5a279c09384d302060e5423f81f70d35040e17184af0c42040c23f46af85c63262356c637063a23f431b863916d2085431d8b2f0f8e18d429d80e30d5a2a5c0f8825100820af2356c6370c76326459742778b7a0a5213ac27719ea33bc13a8cf28d572ca42808b4e8d4f2d4c6448b728d4b186c31483108d4318bc357469f871a15d2331cce319ce198c667445780be115a34dc1e503791a6623182328a23133c288468f8b8616442f846658b3a154a2c5c1910a3d15462c584f70aa118460138dc3126511b65e28bd684f7140c33242798c4e1864187427784ee35bc13c8d5084ef09ec13b8d4e88af06e43374309897e131452642c580ca184416241c58bee115a06bc1c504e102be05b80af0dfe0192051c0d7014503b602f83090c560d740768dc308d9177e21a85de8a430644290466f86ba19ba33ac5b50bf919ce3b889fc855b14cc1564667952e157a095c12b064719342564019860a006419142c580320b1211dcbaf114904560258114845f0104032422986b20e1a104c33303160822111c4ef09e61f8a10ec21d044608bc114821d044608bc66242359132220c4624223843a08d411d8223199108a61148cc28cb313dc27c8aaa8c8b118c5f845db8bc20f0a2eac61d0c4e15f2120c21504a508be117824104763522056c5b30159173630e87388b7f180438185fa895316e425445a58b720b02091c1010246133c0a045a18b3a18ec2c745998ffe209c34d87de8b2f2944279881a8b1f300435d43cd8b3a0f322c5ca8b1099161e27984ef108915de2bb84ed09d2204a2bbc81509ee28622b5c56b143613cc40a456b89da139c40b455b90ca13cc5ab450f97fa13cc2768a6e83c714fc0f1850e8aab217c43584ed16a10f0640084f5100506060c083c08aa313cc58344b7896e2662270c99909de267a25bc4e9133912ce6e68748895716744e8435386a6152a24bc01110e112462018c06891706742cf43e58c5e18c41f2447d844e17ea238c3970955109664685da8827005c209441583d6103e2dd830284670de413f409d813a009a113c4370d1508862c886d8843b088410e8cc6844308cc11382211aa108ce6a582331ac90fde23183f38c9a049c25743f18c7e125c33443d589020d6400443d388c613821e6ca35098e30021ddc6a10996012c13f43b5824e05021d9c5bb0ab50ea621b85e08747186c47341cd884e07321cdc0d90a5d0d561aa890f0b32247a1aac5a50b422e6a19ec55704cd0c9e0fd8081064b0b8c02482628647036c1248064862f16cc2ae42b58b1e15ca156c58b0ae50a1658784d916fd09f60718a971931099e02682008473085c0fc422b8bb215fa106c1ef0b661aac18141bd85ce009c07f826281c715041ca8582813f0b8c4aa8284812f18a430e84ac805718cc43e40118022025a00dc13f04a9004607188690fce00ac0088821013e21b400d85b910d620c40de82ab069e0cd43b7870d0e8e19e41f98c38837b163c2e385f30e3a19ec35a83d510b1006e07188690fce20840158011013e193c00d40e1821e))) (q (q (ReplayFast.packedGroup 6 0x2c405b843300aa15e4300824900ca00f470280410492091c6308153008200ec203824708fe04fc1528ae7006e037c17c80331b6e0f946c840df86a2346201bcd5919da35546ad8d09006e34ea036c1cf01bd01562bc86010492019400a805502ae17ec0e0860d0e05015630085fb033a1c0a005c215001500de01b83b71b6d002e123804118c200ec03680d305ba0b6403285e9007a0d5409f800a8067276437689da801709cc02d800b032e0b22005c57b0af20104213842d08660e5c2f48133069a06ac0ce83110d4a03bc140817700662b9c02a800a80db00ec123804100b601b4185830701a204e409f8185060205cc05c8427085a10cc1cb852f18c20d541468d0d1a5235446c08d7d1b060be4292848d139d0a362038c6106aa0a945738d5f1b2608c41b542758c622b9c658406d80b6034409f806d072e1a1c1b2406d848e0104630813f02e60d5409c81330d4a0a042bd831105d618543bc8579069e00ec0a981b1060a10cc0368407051a09d425688af0d4e2d64573819f06e213b4017400b801636ba1aac3550b3a1c542d3890c87cb0dac2a48671076e169c6d68b5f09fe2df21a8cd13076e343a15acb8f098e2c12031c007001101061ab804100b6018c15a82170242009a15ac12712c50a2e1c38383050716e437a406380b60104068806504220f941ab821505060bbc4b1866704920ffc014809d0a6211ac145819506d20e2c1028063148e0f4c25a84d509a60ad41a883cb89de32021a8cb4f09d22c0215ac2b5087a164c31c83cb0ae60d4436e443d971e139c5b842b588da18e448d8b990569091e123843c8de7049c07642b78c9a12bc37986210c520272154c31d11d5030615782b7130d002e6818db91b0e34646d380c10552002a174cdc304dd0276174809c8ef3192c3bac2e306211cf631d873c806734b46998ceb1a42341c69b80371a61002e019800a8ee317d4408474d91b6292238bc91f11260acc466470b830e14ba23cc4791bc90456392811505711c0627884f9092d17fe22885fe8df3221c5c4435386a620e42798ad28ddb27cc28289ce8d4f36646b885a91b190e761ce8de28ce32dfc5878a7515b9192650f84f7175119164bb8987131601c44bf42c5864a0b1231ac44b0c06102406684048c3b1874313857e880b102438084048beb1fbc4144331897a118427e83308b2f118c28884cf07ee1ab4237c35704fd10f6068841a882307ac1638af10712033c14a412b8a2a04aa1fac59d11890f162ce8a70873b065437940bd83b607a40134053817a014a005c3f50822002a1a9c4f109f221b216fc59709ee13bc4104285930a26ca122c90f151e0c644fd41c391760c6c4ea417b970a2e2c5e68b9282d30c6c54140d7951a1dd44fc40478c3a1854023406d8c3a011e311862901ad0046313861d099e080c00881c31869004602384e7008e136426784db00c21ab40b4817b078a118431d84b5048a080c182815305be18a4237838b002209bc1b4806d050a14d42ce835280db18a41c580611bfe01b456b843d17210046230863b0692141424a839d0e6e19542d384ed033a00421e2c4b5048a080c18281530c520e2c03084e7167618dc1e28b311bfe01b455b8b37087b168c21f8770878b16745fc858e848b09142738b34848b080c1c580610c7611842738b8d0a0a12541ce87370caa245c2ce8b8900da2de20bdc17b09ce2e2a0bdc153060a12d416f838b02f6118427386ff0e2e18fc275849515aa1bb46ff879316f905a631480610c9205a20bdc4e7167105a6273816909d62b520b4cc2b040605a4530831b05c6273a0b4c4b505be0e2c030863b08c213ac56b8505092a1bb41ce87270e6e14d448b8acd15a601b62fa83c8808f091403084cf03621ab40a98433040630cc18284db09b212d4322804716aa2d440368b530b463122036cb5100da1c246d485a91af20bac138406d8c4e18742ce85a70afe1be4300404789b2133c26d83051866080c0d8843300c21ab41228645016212d4313861d02d218d40238db30e120edc1e28d9719d215fc3008249045d011e2678153036210cc03084b509b60c1461986ad048a080c3228169016e011c2da85fa808f133c35686270c3a18a423782eb04e210f433886a7152e011c385806d02f60c1c61a4047808e09ba0bdc13502f510f668a8d0b087a3442385ccfd19fe10f467846a79a7a35046a1843d8b5210f456246358c522a5c31a8c2082d306c42198c33060a05a45b68b71088217146d9416982a606c42198c33060a18a41c587790d4e37fc137836902d22dac59585a116b905a62d1844102d11a9e3858db3184a171461e464580c22cbc5ba84b50c522dbc13783690b422d842fac37f152d091603084cf03621ab40a980b1040630cc18284db09b2189c30e838b0bea1d8c322859d0b4e168c2bf86a70c021be43a68b61048a23f23a6c50112ba091447446f9969a23cc122c245177d19163b18779096a18a43a686a70efa1914565843d16ad19163c08abf0df21914000878589f2216237cc36907921be23c0c501087a2ad23bec7790ee11d363a687708ef318ec31b8b2e8ee312d45fc81688ec7140c5ba474d888210fc55f46f9969a0db455f46ad82022fca2fac6290bea192631a8a968c8b2d3437f8b250b422d422fac47b021a042420386f90809036606c87628bbf) (ReplayFast.packedGroup 6 0x2bc00785d9021e1364031826104be0a94310848c815f028c203822b07ea0c7c29583dd015d018e171864b0a420c3a007c0a3080e14141718633085208ac32585130a4a15242be81530d22018c32f8009001e17ea051c50505c618cc32584070146043c26c826104be0a941ee862108ce104c14940a38a0a066405184070bb20b8c3258135051a0c42057c59d11ae13d447040a38a0a10a420382e30c6608ac1fa864b08e2144c1c082170a4a07f405185490afa0dac0574549842e047e2a081bc815f1a44057811e83fb18cc2ca816d17a2042c0fe41998332101a1b9c52f059a09fc1b9832c8a5f1194059832d06f60a92296c5430c4a150419682cc8a4b02c422485be81470d1c05c831108a2028c300446f8c9630d404c846508dd0e6e25585a70b3a257447f41ff851e07fc1484199873614bc22481988a2b013c16445138b0218742bf861f0c2615043488305016216fa214c4290a2a141417185130e56141a28ac5050a261abc10b85790ace11a40de4513867a141428982170379144e35785048957169c255450584560fd418f831b0b3a2292255c59d122110a6269842886d70c7c1b544718b6a28f21dfc5d7077e198a214c4070852144c28a8470870b0eec1c243f58b4e0fd2238c1a9017110a6093852f08e211440ccc19901710fc62d3859d098e2382115c407007e08aa1eec5b5078b112c1738a44870b0e14242435186a209ba01fc215024e2bd401f8a99110108ae1e28407007e0f7421484ab07e212d425d822b0af50fc620383c5007e10a42a484ab042a16221e2c407007e0f7418d83c5096a08ac3fd43c5880e00fc18d852d0a0a08541f883c48457085432584930a4900fe1678241028e00fc10a864b0926065c03582c9045602e21eec3dd042a10a42a484ab0b2e16744f44597897e16261f8859d13b915ee2ce89c08a9316744fe452d8b3a298a1eec31b0a0a167432783dd042a298c1f88a70834704240d145058b3a2a42214c2150c96124c214449589ee2a02214c63305c607b418783130592049421443f188c2192c1f885050c4e1252292c2e904c209fc08682c9047a0d5c04c44078b3a101a286c2eb0682240c17f416982d227ba285ce3f0901142636b8a68892b18dc32580990afe0e2c2e084950dd21bc2146c1a90519101e2d1840710ea13b45ae43f18a0a11841878313066a045c1f844d589ee13a442d449385de124a257ca891c2a0f42203c407034a168c70a84a9916e27e2246c46708ad101e20385a31915121e2778b0a890713c42778aa888fb1e444e84439945a2022216c93d13f910a671f809906c608f20f6c1ed0b61101e2d18b7a87ff161c27b886687cb2a241e8c31b13e90ede10480e485bb136416e43998b6a3ada1bec4cb09090196032808d06f907fe02281fe86fb0b34233815e80cb0b34152846708ca255c032428188721bba032c0650709068e0d1828086e305342e642e98c4a1b62001c00305d10ade00182b6813b000c04e43658006165a1a8c0030e6502f600180bc865b000c356432b8006182206cc00301b106f600181bc85cf000c23e42dd80060e62074c00301d10b2600186808533000c388427d800609f214bc00305cd056600181588527000c337428d800622e2140c0030c2109de00186668493000c45f4075800601d2113c00306f90886001822683df000c57440c5800603120e7c003052d07060018a9682ef000c254417380061a320abc0031d05003e001800e81f3000c70040c38006373a05cc0030171009e00180268167000c6e140ab8c660b8c3484079866a0caa03bc5bd011a0a4a030c31b03ad017e1b9827e80bb085c3f940558a6e0882009cc010aa5000e02e800300c20154009400380c2017c030810f00050186009819d00ba17bc055405f899e0f4202ec1ab0025016e2e18c6680a3066c2e9401f88ba11d200ec08d04ed004e00e80b30186004c5ad801f1c2a38240ab401f82da1aa425a831f1c2a382400f87b109ee1d7a00fce190e5e1bf400f874f09ee1da200fc1cb03de31ec3d784f70eb9004e06180b3003a2d6c2ca816d1c2a38240ab86a900ba017c38c877b053203e418f8013003e131c26087aa803f017402f87190ef60a6407c801f09ee1eaa00fc05d00be01bc19a86a900c2016c02884f70f6a1da43d8874b03ce164c1c687730a12066c6eb8cd919f201e403b850d0a16173c723401380c2007c009874f0ea61d7c3aa81ef098e0e341c3875d06de36220abc76109ee1eca061c06100be017438c80c302ae05cc001832d095d05ce0cf875109da1e0a0abc0b3003a0c6c0ab819f0ec213b43e240c380c205cc0bb800307ee030a0bbc4d90efe13a43c14173803a02cc18d815709b21ecc27487c482af02cc00e831b00c2000c1fb846c816702cc02f805d00de1c6414c8bdf068d007600e81570c961e8a0abc1570c9a1e6a0abc4870b26017c02e84c100de1ea419a8dd70b961e92077c5c30be1037e29985890a9501960258c6a80ab384462b81ab099e000a020c10f1c2100f61b686de806f16e41bc860a801b14fc0dc83028017002c01b8397027e00f400680d500b622e41b2400d827e00f4099800d01aa15e42968675085100f61cb857900b61804345857b0af2180402d80d3072e02e4369813f09060d9201bc1b1060a10cc01b813f0a5d00de00583050362)) (q (ReplayFast.packedGroup 6 0x254005800f0b6604d42fd8151019e10dc5f640cf8b6617ec0d685b302362fd405980d9038e17640674151801e002c2d981350c0606ac701411b802a0dfc0a8811a82d7003461a41358016003c04a81350b66071c20b8bf502c702cc0acc32d04c1053e27684f91585033e317853b047a0924067850a826b003c225864f001600040a78095026a06320a8c1c70c5e0b04312861f0c320d4209ac44908a216cc0e3864b07922efc29d804d12ea02e406781b1186a0f0c10b85f7016607e408f807b052d033e23184cb02550256327800b000216cc04a84110016003c3278001012a033c09a816a81b30b3c18b8b1101b20e22067c64b079214ec10a81a106ea058c61a40958c9e002c000800f02b202540c1800b0b661464078862f079214ec0a885d112fa09c40b98389019e0a420b9c00b07920d5c1e185d902e6002435040958b6618bc2388399089602540bb8431035905de165892f083d02561cc82cb089611c431783c9177e17641ba841f012a12020acc64f00160004007815902ee060a0c6c5a70b261fac27c88d88307169c2c986590fd505de005800f0c9e000409a81598c5e192c1e48bbf009a05dc011837506b60d5c1ac8e270d6613940ac8247030600220bbcbbf0a7616cc0a88471073218d42ec866d07d105ae3918593144d058e5df85b302c6180c336864d0a7607f40a883e10c69058e29d864d03fa16cc22584510a32054405c83950ed9055e3278896829b064463c41238612298425d8a508033006412440e782420c4c123814901ce0502076c64d02d5003e0078123001603b40a6864f000208342c9815702b70c6c4e24157904a13cc53f41518b661b9420e8302829b16cc1678145834e06320a1c4770c55024604882908247003c07681228193189c06441238b4e164c47a84eb11b1046e15f830306fe01d2064c619019103de15f837502ed03b600585b30c9e000401b859e81bb07940de40cb8d921ad406c83c681930c4c0068218806f071c1bc8037058214fc1964093899e1a62031c53d0739006606480f2801f193c00580010b660f245df800f003200fe026853b0c9600fc0e38c350382085c08f802701660cb40648092807f013429d864b0c5e2a9c1c184df15ce0d5c272824702920bf437981408033002c1e48bbf009a0dd4325853b001e30d410b80270c9e0de457384df048e052431780e701da0502007c64b00160f245df804d0b66049c00781c708c6133c1e981c118f20644283400f824e00fc327800b00c6192c29d81fd001e0f245df804d0b6618bc55383830a320cf41ca897d006a00641218e0f0ac207e40c3815704420a42031c3c9177e01341ba81c10c5e14ec32581fd001e00fc2838063012a2c8c22b827c812b16cc32e83ed068e0e2420482870369018e31783c9177e14ec02683750382141c01f83fd12ea100c0c1809d01b20172007c3c9177e013429d864b0aca16cc0078063012a071c61a8217048e047c0138517185a08dc1ea814501ba05440d8830b0286046c07b409580c60f245df804d0c9616cc31781a1070614646fe84df15ce0d5c27282470292190c0ac8307078e0cfa031c3c9177e14ec325837906ea137c5738c35048e0524349400f801e0f245df804d0c9616cc13e8217048e018c0e38123004d018e5df864b0792013429d81fd0b660e0c28c83950ace0b9c2e4851c801f192c29d81fd07922efc02683750382141c1a18094801716740ad80cb001e018c00582dd029a164c1e8415b8b26056c00580630b3a12ba0adc5930016167443984f7161505362c98a88826b11c42da897b0c6901860308a928197164c2ce800b00c6032c02083e48197167400580ca82670c6c4e940638356018a07ccaf309da2112065c48716ed018e203800b0e0e067416781970196089c03186028197101c007855d033a018e2da8062815f13d457f406d93d20c7447f400f8e0e002e00781ab0016003c203806d062a113c057406d801e101c0ce800b088e018a005c407001e002c1a180f88017003c0d5864b001e101c35a8c1f00da0d3c169800b015f065c05c406d801e06ac036400b801e101c35a822b0c96097c0fd819d0c9e17642fd80af0b6a032c25583f1070204d4005857d080204b4099400b88660e4c00583be8267100409081330a2904d6325813509be10040fe406d801e065c203800f00da03e604a85d9069a180204ac1a7017101b600784070c960d3c07c85d9015e085c036812d065a0c441c985d480db192c0078407069e03e42ec82d30d6a067411b8759012a09b411580410a22053429682cd0afa128c0ad839b0ca607ec0368d011a2e058c6a2414d8c9604d418885d5029a004212fc2e308fe0c9c18741fd8bb20e5c2be41d3880215f20ccc4ef09ea23520c7c1d3114101f603e84228307060c03d411f8c6202cc12440af8c9609e2051c3450171003e28282e30bd6003a031c59d1065003e00785050852192c20380a30bb2018c2c5851f031e1dd2031c22b0852003c031850505c6028c31984070c96176405580af042e193c26f83f1037a0d741cd8d9f074a3642057c0990a86047a051c22b0852003c03180a30a09018e28b806281470b8c319864b0146085c0de854106c615f2051c2e30c66192c2c0857f06c6150c0de40638c9e137c1f8839b195d003e28282e30c6610a432584070146) (ReplayFast.packedGroup 6 0x18e431d8a6485230d2c2f941f983f213d42778ad0844f13dc113421986d20862146c4cf09090a2e27c84eb103d0a1e1438a3f09e22942143c4ef09ea290a0b5c16b19062e1a140cb4d09da219a13ec4c7098226ea13cc4c1107d097e2608aea848713242608b32846b20042758804823f047c4dd84bf137d08ce4c684ef132108ae40784ed13c5089e274881e83c7078c2978232844716e41bc823318ba14ba110c82309ee294a061c3b70665002601b80c3001108660e5820c8427214c2768b24820b0f7c00e40758222041403a420f910608d40e88926841b0a0400e41fd8b8a19fc3e18c41041e17c20fccaad09e22c0a077c44101dd07de2208acc80ff02cc132807e8287050c41741f58b860e8434740638a76018a02ec54300b907be1ad8478806f14f401b41cf88ca24ca0e3c64d04f906f62c985ac836b13042d040558c8201520d8c077079e12820d7c4ed135d06b62778a56834306ac41540898112013a067c64f019d04b632582e3042a0c4c0968e10833313042638aee832306bc3e1418d991e2e320c5c55b09ce13b4438418389ce13cc42d4177821e11141304173866e1f0a0b5cc8315fd0536109814c82a327ac27789c2829b09940e440ed81da02ca0a4c14909de13dc4344149960213cc423414389ce20c209ac3c109ee28ca094c129174a2122094c4f709f22ab208fc4c50976273a08dc905097e23ba076c26501d9021e04386da81ef1aac27f888a815f120c0578acc81e704cc53240f192ea01ea076c21300fd03ae54384ef14b9025650e84f7145d01f604a84f700f9039e2c383ff15fd02ae055822311bd037627584f1169d03662db84108123024414740c5899e118c02f832d0a2102c627b84e910c102ae27b84ef0fcd029647084f70fd1026e164857e808b18bc2ab8142806f0dd42d240218a7613941ab8c34801f12545508802801711ac07640098b7203da003c009000e003c00580c7016a168c01040098b460022006c5b9006d00262c98045001e026c005800905ea00341bc8adf035613c45c14009801e011404d8007001602940f881df0166302c48c80090b7206ac1a94009814a077c0f880b3038e0b040e08009065a186409080eb01e6062c20040a5857a189429e853f065a09ba04dc5a3001e011404d8593001e13a45b2409b8b262c4a022c007001e02d400540218b262802008c011160a13c4557401189de318a006c593002100260f881df004d001e00780090016003c00380450136010426c800d0b7614ec010846f0ab21a24152400d838e046c0a8800d02c5026e00580090a760d941e983a900b901162d185a7008a385400787ed09ee2392022c5a70089025646884f90fc501f627a87e0808b001c00789ab03560c6c2d188ca800f003c0038008807f04bc38c402b863a280200ccb1309de2e0a008c919140100262d385a30b262452003c00b0a76003c32780110b7603c420782c1000e00640e3837902e619741f58151001202dc1a3819d007d0066327800709be2b9c008800b0a76103c2dd82c10c9600641ab84e5048e052435040198c9e001c26f8ae7001614ec008840f03ea03c4325862f0089001e008800b0a76103c0fa85bb058203c4325800f0c5e006423181c706f20924013812907d60024003814d0645001e317853b081e07d42dd81c708c60924160837907d60024078802702520704325847b005603cc2b18185072e02942f080070afd006632981270022002c29d840f03ea03c4325862f00320adc1ca8045804e07040734019824e0044005853b081e07d42dd82c1012a192c007827d00321884311855f0056159c1cb8df70136001c143839508120362015c4190ecd0066005853b0022103c0fa85bb058203c43178b23004e0dd400c40218a76192c1818c610cbe0dfc1bb8c37023d006600780c48023002c00c865f0b7202c400881e503ee385406e802b016620aa008c0b10016003c00c865f002202ac6fc80b70b7214ec32580211c4e30d410b868903f2011403e815f0b460d4a055c64b02a2389c05585da8023002c00c80b10ab216e432f853b039e389c552849107ee004424240c58b4e168c0cc88e48163002c04a864f18c20314058822f02d604d41bb835709be019a09ac00b0032197c630864b02d614ec61a821702e60314058822f08fe04d20b9c53b06fe047a09ac00b0b720eb432784df001e0504185813502ad05ae00580190b7203141cb83f7154903160058c61001e03140a883570bb503160058c610c96003c062835b06ae1d9c2b341518362176a062c00b0032318432f853b0c5e2c8c0a8828b038203120a8c00b18c20dfc00c800b0b7207bc4154135869e069c16c4019801614ec325800f0c5e1bd4160804d003202c416c841b001a07e41718e1501ba0d74047835900f60022006c53b0c96003402e843509c9006600586f50a760b04026864b001e193c00c8135007e38540fc8e2702d504d606c85e10679036602681c10706141c39483d28033002c37a853b05820134325862f0c9e0de41ba81c100322b9c61a84df042e039c013401980161bd429d82c1009a0dd40e0862f024e0364010846b1c2a03fc00c40d9801614ec16086f5009a0dd40e081270c96009c0068312819f132415a40958016003c47b842708560f0a007c00f001616cc04a81c70236033c0788162819f)))) (q (q (q (ReplayFast.packedGroup 6 0x564396421992d21f6a0acc21903ad008e26c805f042a192c24986310a5a02f40ac88810cba0bac011852f0c550b7e03481c082b308541fc83a305da0562045c50f06363032027c08b021a0dec02742198dd6371418d83010266193c54e8765052e2a4c12c8501071a0cd40aa849a841b00a40d741518266047c32a872f0e6a1bf433c821902a20b7c2fc858509de072c1b4820d13dd086639786fd0e5a0c6c10c84ef14fe298429985f908ba0bdc19742198e6a19e439786fd14aa086452c42df938e270c10cc5f90432161216ec2dd0636089a091c2df0636003a08fc1230636047a0e4c61b0c3209fc0e483690c09019e03383051ce20cfa1d4cc7f18d90e9630b849e874300944a940df81be09fa1c3c38715c10e7625986d0857f0b7418e8182844b08941de42b18562202a15ac5c1057d077615a84f303b90e6e1cd84e709da21b21cdcb5309e621821c9c39309ce13b43fc439392be13cc3fb438789ea2c5a1c2c41304cd0d4631b836d09921b7a0fac2111931025623f81f5035d01f604a831f00f90b9e1a883f6843f14cc1eb83db043e17e20fac1f503560b9a1c1c901063a27aa178cacf09e620d20fac21b03560d243808142829b07d435c89b48047150c0a6400b8046002a04fc029013d017e232805e829b0bc40a642758c5a09d20e1c1c30e9906f631d81bc86fb0da4001436b86820f1a10ec69504390b6e279880885172efc0a3821501a7094406982da802311fc008828b033e0d8e602831b18950d6e327811911450d3e5e3831b08b10c5647c89c2850f0a1c18d88b28607231c18e89a282b7056c5f343019b7e0c6c13e428b802211fc0d7c28b063606ba041c08304fd0516267814482870df40a142d1920e269a14bc78d03ad04ce31d863902660a5a11fc64f047d04d604a831b02690a0609884008343049c269814082bf227425d889e80eb189403a826e828b118c1e983f7032a03be1bb827e802306740778011032e06ac0fc82808223132416840ef833a0682008c19d0021005600a811102bd004600881ab0556001c327835b08fe00440d582cf033100460ce8011177e001c0d5834f066a0d4c41b87c317c500460ce814500220d2400381ab02fa044c173865504361cd4396838f0cf237141a9883717c61c042e280ef1572148c56742e788fe06664e2831d033105162d981ab028907e623184cf0c9a049c63c40118c9e068400081ab000e0d3c19a801103f21f0c36140c981920c0a16cc12709a6018a140c30905010b462608b3a856313cc4f5428189820c5213ec4c912a106060c08052845f1fec18d827c81a303441174279842e2a5417983a28183030438b426b8c7616ba12fc0410b3d08a601481f78306089c18f808e8183030454f80c103ed042e07f810b004d082646e84ef11e507de158894c83db0c7c28741e791fe13cc3f441dd89ce1f920ccc2b509ce13c4469418385b213b427b88dc82e71134173412d83060a02094c4d70cb500a62f48e150051048608782d2805300a4169802902ee305a066cadb09e22df2063c43f03ed02c656d84f910ed023e1b584f909d6218a042c58d170900a60f380c7025a38540588041005202142da8e1503da0484047822905a209aa047c08f019a09aa090ce150b3d040e1c682ac810b0104042833d11021582042ce15000e20ac04289b1098e13b413c40858226040c0944029808204b41718e15005205b42ca81dd041100a60f685dd010a12d4171833d0c6605cc32685610d5e049c09086a305b6084415b802700520d8a0b9c33d000e021470a80f9022611fc0e587fb1456066412f8425066e15da090c2e301fe0c040908493048e0502042c0411c2a02120a7c5330ae1021604280b18b2a05b40ee82e304110216171833d0162085404240b1867a001c2bb82270162053c0b9833712262d8c276887885eb171c633414f85ea13dc1c140b18162053a14fca1309de283a135c29f0bfd082660880e504d6082206fc36901bd0e0e274886486eb2af427a8aec8453112c20682290809073634281cd0bf50c2e58f84e916e1063618584ef0df2221c1ba818c86170c2c446889086172c843fa8b1c85a70c2c57d84ed1099089e11382d286fb13b42798abe85fb0bf458643758b8e2e021b5c83b09da2b221b3c3e306cd0d7628186ff0ec613f45a5435b906e0d4c5f4867f17c50d66220852686a3132c1be835707090cce1aa80be82f305e41d883af06650d3643b84ed16bd0cf60ce833c860b364c0bc830519c90cf6020833c8207040c32a434b8c9630d21a2c04b070d0d0e5158b4509722c6a182c3b9060a36ba081c735071e040a12fc4c704bd0cfe67280531a050cf60d5859e86670ec437b43279b7635e42d48da8864717142e18b42861713dc274886285fb13dc43b414f95f213b4425410382060c2c0a7831505fa2c64276883c862b2ad4276882c81bb037456184e7159d0c2e27584f910ca214458c885c829f053c41a430989e213ac3c240ef81de015455b42fd95962c6456142f5909e13b457e423594be13b440e41af846a13e40d741038c76040c27684eb10590a2e1458a4109da206216ec2dd100a13a440142dd89ee13b44de42d98fca13a43f142d3903613b452742bf8dfa19ec35d8c6f0b5503e626a80f8857b21a42768b4e856b1f9c27688f28493195c1648248852f) (ReplayFast.packedGroup 6 0x37a00cc019002602542de829500760a3c10e81dc803318c40038019051200c405f8660803300d40ce80130226072c00381990b7a006432a872f0dfa154c1b4804b000e066408986550e5e1bf42de8545039617e401e404b8076106c06a840c807b00f40dc822d008f1fac2798900807b07fc34a822d03b90066009827d063a0772009c035000e086c1618047002608545e48147039607a400c81c70aca09cc3278ae709be35b41388d770296324c31b863b167613bc5774019806a0b0c0098241042a0c3419a81470396032c0cb8007067e06741cd8019003715540c8818a80331944088842512b1004e01a82c3008e065c01e804b00260954034813f00c1004e00d80cb019e001c0e58013003207a40e581270586011c0cb834904e6001c29986390da2324c39787350dfa0e3c2a7836900e202fc1298051040a09dc3528401055a069c1c58367017101c6093864d00d6091c05c84930e32041c09b83e30939014619a86390436001c1298205060e0ab40a7838b08420e9c5e98ccd013a0a7431282bb0ace1b0427d83ab00a1018609380608027033c17587310025012e01a803d024e0b0c023819700960954034813f00c319340058c7908d2009a025c035007a006c0cb80070396012c1ce819d0291012e09384b50016069c025824702820674392404b824e326438c809707e606541c88528807b00d401e85bd0036193c0038ae709be32cc6588660807b006c3278ae7000e137c06585450702364c398819d0079006e1618047000e05f4089804b06e612d432a872f0dfa0b0c023837300360b0c0238373039607a42a980b306d204ec137404b833a05f40658353007b02540e581130586001c02586550e5e1bf43a4803d05e1012e0888243077a01c41028335014d011e10881db049d00d6003854500c2038c01a8127008e134c043889d098e0dbc6588d9301220d140258025072a0ada048c0d10281021e1dd805d838e085c1b24047806a038c030864f114622f432788a30992001c3188463099e32cc3b584f1018a070a01ac0e3000e193c44f863b012200d4260804706b62272023c5b709b2067c1a88086806b038c327809100c222bc44f863b0c96001c45184bf0a021954384819b0e5e1cb42e083350dfa1bac02e875701da2274318803506e612b435d836904de043409e8101065a0a0405f824912fa15f402381530a2e0c9a076c0070c76195439686eb0c9611742b6826b0716045c0e9409181c6227c31d8061000e024426086550e5e1af4076814d113a0dbc22e847509ee1b7c0e582f9020a1f743ff414d8c96136402f81198a5a30d410b837281db130431d864f038600f40e5819f01290246071864f1146046404881050115024604880e380c2192c10a849301da038c09bc0bd029903b6076819f01da018416e8023041903b6030864b042a124c003864f01160c0407685bd011a04dc26f82751966372a09bc64b05d2302c0d180fb110903b6327808b06020184003854501da0196325821509260ba4084818518160c14209813700ca094209bc631017a0dc4149408782e60252030c087033e01840be82dc80c3021c0cf813702a2227c04380610b6e001c0e684c1071a368426c82dc82e705cc5224137810e0184163811f8b6e180c22485e50bf90186043819f0266021c0038061113e130432a872f0dfa04dc0a88533071a047c0ac84f71139056626c805f0eb50546181831b063e229a09bc09503960562030c1af05ba0184027c1e9009d018604384d900be080c00381630422076c12782510bba0aac01f8369026e13040da868300c104de14b86bb0dfa1c74284832311d900fe13f803f0549021e3278087026e382c44b821b010e04dc70581270c9a09cc003815107de023411f8157062209a46e58cb117de04fc0c08bd282af188c30a8dca82a3021c09b8e0b1549053664c82df04a104de043817d0245040e1e9818703f1021e04381570206193c04388a3113e12fc00381330caa1cb43758dc5115e096428083350eae302c1b4858f0959040e0438102823f28442cc410383da0772043c133000e193c043811f020604dc163814d003a072c64981d7063606b43b2414d810e047c003864f0a8a03b626f838101da364a09bc103010e001c0a882868207048c043c133000e022c084814d058e021c18086550e5e1bf408181370d7608441be414d821204cc00383010caa1cbc39a872d0dfa19ec1c78679020614d434e86bb03960da40d8836906da151c137845b065e0bdc0eb814d136d056632a872f0dfa17e401e83968207001c18082190e6a0e3c0ac829703ae081418d81031525013e034804e872f27dc4da436b94ae0c7c471435b879a12b21a8c64f03960c4e64984ac85971c84189425f8c6e18ec536831f11e102ae70a825e8123072c003864f113e228c39e84ac806b00d404a819d06b500d62db81cb01560b2c1b581a7006a067404840ab8c9e070c4518351115d003e055831d001d0e1e48e81d682570854269812715ea12946e4812b068d0cfe1fb83d3072e1472175c6370c720e1a076c36f06da285c1b7836d147d019610a8185060a18c4325849300d2019417580ed04910196084813f00c90c163118e3f07f10616092818500dd04de0148301021204cc00381591926163c0e58369049a302c15281370e31056600383010432)) (q (ReplayFast.packedGroup 6 0x560ce80150102012e0848631032602340b885bd0cc20e940ab8e3f112900560ce80150026022402584e7012d012e6148e0b0096021204bcc291c1616340258b66811330a40098c20809328944f283fb16d900560098015185231144b74015810218c436a80130102012404484670c52186c01481090c62151404b82a5002a084415040978c52188430d8457013900563a080150165022601481cb1c1604240e7854504de321c1b481bf04ce0d742a982110df63714028834b00b219ac0bd86691186139c19b8a7880a32e4c2738b7480930b940448049013e02ca024ce0b0096025c1ae8029021209bc1b4805100921d0c0bd84e7144a2dd453c873916590226084806906f6022204fc211013b0e8c1798718812f136c6438373042206141d182e5068d014650681d714060f9c0284081802630bc610401993be19dc4f1401380320cf400c81ab0102004c03cc1dd063a3032009c0130102167a009c545005e020400980790982084a03cc4f309ce12fc42840518b961c3a009c545002600bc0408019012e303400386b70e5e0d24028834105fe062435280490725014600386b70e5e1b3c37e821b072615ac0ea80490a9a17e422d862900a2125c15e816500f20fe2028c0070d6e1cb46e284f309ce2144028885c812f02040c540918412139c27488de8103067400c405b976e272a028c21500e1012637e854d17d61b9a00cc0190026151402486af00520202024c545003200bc16e819f00321514017803d812200e66298bda80670bb40fa402f805e00f40be402f85ce040a00cc019005e3854113802f003238540148050805f010400cc02f0032227c0af80070026227431d86550e5e1bf4019804906de154a019c013000e18ec18f86550e5e1bf444e836f09d2063c332401b86360c54533892905ea1fc200cc039005e006402d84b70026001c11782190e5e1af437e801b06de00cc003822f002624fc0ea8c9314ad006e00d855280b7001c11782190e5e0c6c04b8007045e086439a86790e5e1bf402d40978b6a112c23882b503ad016e18d8013000e016c35f81d680b70c6c3f88a671252319c2e281d6807300bc0098007007208bc09986550e5e024427086fd00b60dbc37385ec81230c6c1d4405b862a31f449f40398c9e137c117821b000e08546b68007045e086439786fd0c9e137c009812305ca09b46bb81b702ce1ac419d8039063600cc2f6829f00b6153412d847314ad00e60eb823304b61a7435d803903b101c600382590a020cd40aa826a80b7195439786fd0b1e1b9c0eb40338c6e27fa00dc01b0a9500be02d802f0032004c01980678b6a18c426c844b00be291438581a9080a10bc285841e80b7016c44f863b005e006400980070982019c0a68159071a0542033c6550e6a19e432788a30076143a02dc21b002600bc00c803309b20dcc108814d00c2072c0dd805b00ce130411a406780be080c0998013000e19546b68d770e5e059c37e86e30aa619f41b4803f00cd016e00c84d90396017c101802f000e0c6c038809106d2016a048c03f02f1016e00980070aa61bf438e805a80e308ac1ce880b09da277a02dc31b03ae28e426089d300b624aa030c0d3049d01766fd83468067022c017c013000e193c0cf8301005e227c31d803300920c4a019c19f0c9e228c18d831f09ce2282017c019033e0c0400980070436012c09986550e5e1bf4019802f0bf2130a017c3010266195439a838f0c9e00bc4d1899b064214cc1c681bd0d9615cc15386e3036500be0ea89490a6600ba019c31b033e0c0409986550e5a1bac02e831b033e0c041b48c0b08b6018427389cf006627aa030c9cd13be00ce0198e1280bb195439786fd0b0a304c4f5404b8212073c325821505d208f42498543034501262a2820e80770c6c18f88ab188621fa017c1d505ee25244a08945066200ba01ac31b13d624c46218a008033006401a8e15007500d600c80308037181c00d403188b20d3c18d89ac80370c6c0ea82f908ea24fa00cc0130a8a006426c801b0052038408787130549006e00c80130a8a067c04a819f09b20e1413f82a50c52119419681b903760e8c38c80c305e5006602083628027006c009847f0c66001c0248031067a0062018c41f073200c405f40198026001c708847f03c2006403080291c2a00d40e5805d00950186014825e8097324c025836a80bb00a43fd8051863e060a025c29b09ee21ea024c013067a004c70a80350077193c1144035803605dc009401b8156004a00cc0ff00920b8c319809f0d5e03a414c8247017d004e01a81ab006a067400985450032006c007803b012a00f6146837b00b900ee1fb8395099e049c39d869b004e085c0e3401b8026003c00c8013006a032c3278545003602542de802b0c62198409f83328057017c01d401b8032151400983a1005600ec25a80350196001c00d839a8077192c08c402b8026066200cc0190026003c0ce8034803305f401a819d002600d4065800702260064155803b007a195439a872d071e3714375802b0a66012c18e89d714162c244f1404b924223bc482838d04b214042b983350936011e1028154805700ac48a403d84fa0c7408d403b822600ec32a87350cf223b401e85c70b860e1a01ec2b1063a011a01dc113096a09f408882430b8e05bc29988ed05ee1c7439386fd08b6) (ReplayFast.packedGroup 6 0x9a040c03d007201c4022c0ad008a0082038c03d016a00e4001817d18a90146538831b13b900e600d803900e217a4000805100f101c60098051003601c403ac23b063e0c744d04071833a079c18e82da80a300e400d85e9007a00640008021024617a401c803d0032008400d804d800200340ad403d8036004c04884e700a100e6001801b0072001c26489650caa00ee39a867900760b440ce839a8073006c0018039016a085400384c912ca19543968dc500262e7459e807108c22d7201cc003003600f400384c912ca195439686eb09e2013401c8c54809b2b7c55d8ae316122b1a01ec0070992259432a872d0dd6004c5ce8b95167a2c245ae4021859e0c5c71083888033192c1e480190041006e00d85e900062e3c0098b7d0002305a010c64b07922efc010804d047100b631f8bcd04162c6200dc0130bd2000c21e8c150002306a00cc2150041000e2f480030436006400d88a3033a01e200dc00300320c7c10d84e700f2067449240198006086c2f480190172228a00cc00309ce086c2f48c1513ca06745e140038bd20064001801b1145000e00c8013000600b403a86c5012605f401e40758916179c0168035016a05f201ac013005e05aa016c0130032000c01686c50602001c10c80b7018600d429d8075050d00d639a86790602179c0998287184e020401a8a7e81871c3407540818e5a371439a8679071e005c2e38677122622d43ce87a114c2284c221843b02fe0ce404040b7816e0d8a016c02d0915020673281bd0d3e260429c8206805b179c04880b500060064016819d010100b605585b904460de461884b518ba07c448b80b30e6a302c1c78213057a01542aa400596122d32001c0190bd2004c5be80b90006024c061400380262df42f3802d0c9614ec3ca828b042a08f400281df03e200dc558800317d100b65c98a8512de004c5be8b850b22171c633871b1b8a00b2061c17d08d902e62f4819d182d02ae31d86391665024e1458045842a07c40e3402d96722e4c31f835d04f622d42e08795170900662f385e90026006427384ef09e223ec00384c9005a22740e1823b0126227c31d86550e6a19e401d88c0805b006400dc19d03b90066220801909de00b4264801b008a001c0558a670d6e19dc39a83150cf211543ca40ab8126382c0ad4045802600bc0534003821202cc3bb8003059a07040224075806e08f201cc5b906f2317461881f1000600dc196401b815600b4264800709e213bc22085e704321cd433c85f10b821e5400d83970cee01d46218a4a803702dc00d8038816f16e41bc8c5d186207c40598c0b011502ae01684e700260142053cc9714a501464a38c0e805b17a400984f309de00b404c80511562382c5f4409990ee382c586402d8bd200b2028c5b908da30541bc8c31021231740f88002805b028c028802d0c9614ec10a8021013208f42d283611562302c5f440a38026306a03ac94f063624da00cc0910882179c2f480b509ce01d446484c913ce179c00c40758bce02d42f48075014606740c540a38992001c220867701460f2c04980dc8147132435b8737073e03dc1ac407589ce2dd427385e7016a00b45b384410b22171c2f8871d0d8e13c4273846d182a2b242b4837900ea16e407a82b90546072c17d8a24805b139c220805906ba00b45b3409180260674096408781460242016c5c7005900ae1708337065100560738013802a38542f480130242384400ac0ab033e004c2f480d31022035405b802b0b6e17a400980150156034c0d58811010e0342015c5e90026005405580d3141a20444568a09014e280c27c89b90056035205bc0ab033e004c2f4801501a622b449a81d10a8a07ec0558811016e26a415784f9137202e406180d481730b5c05c40d589ee2722069c0d3033e02aa069c013002a17a405b85f509da2f0a043c4d9078900ae26c80870055034627c81c2818713641ee40bd89ee2bda05cc3551aa102de0d580ab815617a405b80151146004c46440b7815617a400a88a30026139c5e140ab833a004c2f48c16815302a40988e0681530b8c16540a78b3618f42e3821f0e3e17cc1188224814700e418c83a8808f0cd4023409f85de03f204ec71d0e86005a01fc4e916cd0056009803f002a026e26e819f05a5009616780290c96032c10a81750482124c0124097811a01746d04085871e0f6c035c7470e3e005a024c0bd0091007e17c801e80bb054c07d840a8093093c12880690592026c61a858301b60d5c05440178b8e005a01fc5e9002a004c236401785221dba00ac0150356005426c803f033e025c1b980170422019c16381db00fe093409c8260807f0054009803f012e013c26c805f03820dcc019821103b6151426e80230bba0b1437082031b4a36e4128807f04c2021409781c91a72123c5a2403f802a004c04b8545033e027c26e84d906e6084404e810d00be070408080290dc201840e584b104a601ac097803f00de0da419a85530c8a1bec3668049016e039402e4049866a178c051815d058a0fb40248d4709c636aa04fc4d906e600cc0a640978026025c00a409d89b209840cf809706e608440308719074604940c482610c52017204bc4dd0113067c047402580d20804164802504790216086832d03820844444825080ff076c108807f013d005600980151852305a040c3090285))) (q (q (ReplayFast.packedGroup 6 0x2c00281eb002200340468033003100360058003000200140f58011001a0ecc0a28122801b07ac161800f001a0934019801a801f146c32682110a1a09c2002c01300020014705800f015d0016002800f800200cc062800b0c9e004c00a819d001e1b1200ac0010066031400a400b8006000400583b31c1a0514558803303d6005c046801992961a8200bce0d076605142a8400f89de0082005c0130016033400080130cb61334057400d8c9a027a005c0011c1a004c5be8c9500660312000c00300160b1c000800d03d6036400e8010801b000c0058001000e17a4009800d001e19cc26085b7058e1adc3968dc500a230ec2e085fc801b002c06580028003002c2f48003000200342f48013033e0d32006c00d0016000c2f4800180020362006c5e90145002e10d800304e6002c0f583b3001a06ac00c8007002204cc618822f0caa1cbc39a872d0cf60e3c33c8dc50046009c00f829701e6170c2ef8073002e015c0fe40278006002c1d9800d003207ac0088c31035600f43f84023801a000c00581eb0032004461881ab076600f4533401f800600340d5800b07660064099800703d60044618822f0caa1cd41c7801f007a0c5200fc02708ba00ea00cc003001a1374005801914120c2c0d584dd153e0ecc5d385bb03d613640418bad06fe0ddc29b803f03820d7c12b826517660b140158a3a8033000c00681ab09ba002c1d981eb004600641ba8b4515da2d045358b4b0b2213dc04e88570cf601dc12b8c08803313741ec84dd064a177426e85bb003201642c8838d00620ae44b1801f1aae0d0c25c8537005a272424482f70e0900c602c8531038a15bc6ab838f07b601ac018401f80b20da44b18591071a355c018809d0d7a007c0428b18803f075c00f8b1a806326a454d8a5b05ee14dc22e87048047000c00681ab09ba002c2dd81eb09b200d4041837f007e01fc253808e801b17a400680030016008c0f580111561009e02a87fc804717a400684df15ce000c00583b30bba063465a80ba801b17a4001800b03d630c40088c208017003400584dd0356067c0098045002602c2006c00b002600340574021814e2c32006c00b002600345bd84f115b1003600580030046114c6148013033a003406380650041008e009800b1065008600786e100620e346ce860f1b6213f4010400b8046067c0054023801606ac26e80230026009c01c8438804f004c17e40238006002c0d580230006002c26c837303b6084402780130356137400780d704a219cc03f8261025e01bc19a834d07ca1304489400b8006002c0ce85bd011a01742f4802709be011c32582150b06124c2a08048808f004c007800d097a16f43708097071a00c61f28b96804f012c001402180a22d7a007c47d167d00363628b7c8017004c0964005802620ca001c01300060014007800d09a6002c03a832b00220a0c013400b801600340028033001e0d94018400b800600340198365001e04ac2698013001600840cf80f880430b64010400d8006067c0078005035e000c0cf800c805f249418d8bc0801b003c002802f002601d400682be808b0a1427c8438805f000c0cf802e807b13a4117800704321cb46e287350cf200f418d805b13c6005c4ef403d94f629dc22f8a730076297a017c02f001e0014001803d012a07c40ef8135007f13640b180b301dd00f6017800f000a000c16e803589b2088a017c02f006900ee31d84c1122e1cb43758735071e001c1c689130b8e12640238574806b004c002800f08fa130421c803509f20a1201ac013000a003c21c8035007313dc0534035800a001c009800f08fa000c26c814d00be0f94101838d1b410016002802f833e000a013c1270b720322002c005001e000c01384dd0ee203443b8800d0179009e0018005001e004c26e8244804b0b640058365024e134c3178115034201a401382b706ae0b02010c03306ca134c2dc801b076a067c08a401b80d20242002c0050136000a00cc03f162900160018129000a13641118088800b000c002803306ca026a002c003033e004c00c85e910ee001400985e9001e21dc001806700350066009801905fa137400140198026000c09488770032053400d40198006004c094800f09b22e6c4bb8a8f056621dc59f8b970dc20e3400c801b89f22b6a00cc21b00be0dcc10182111af635a4030824b0cda06ec66e8cfb1ae60284029400f8356000a002c4f71619000e2f480130006006c0178005004201b400080190206003a00cc01b005e0014012800300320082012c4c1055209f200cc01300da00641c1801300da006405580070caa1cb43758025063a27cc4e78b0913b50096009806d003202ac00386550e5a1bac4758909161223ca010c905063a27ba002c0050bd2000c00d802f02d2004c3628001024600142f4801b002600bc3628003009a05a2002c039000a011400c8020800b00d401780130072006c5bf8007004a2cc45bb84c10d6e1cb43758004807300bc00d800300262dec05a8b8312da001c01c873f02fa28a406786d10e5e19ec5c486f90d2d00e65c880b51706001c59b84c10da21cb43758b0916a500be00d803b007a00e401785e9000201e400d402f802600bc27788e1063a270201dc03d00361324003800300e200ec35b407192420c74505403d807a01c42f480010102022c00d4091806e) (ReplayFast.packedGroup 4 0x40148009001e0b5c002864b1c2a002c12e847f0022091c08e80c1000e02fa008c65d0c960b8c54a830f025e1a8c021807a80170014325800105c6003400180090c86002c0858e15021e00a412e803703ed002e17181e502da09e2004c001001a004c70a810f01f100160008e1500020024014833d001601f40058009000a1922005c04100010026005800d000203fc004400f83e611fa006ce110001002e0008005000600a40098e11021e0294006831f04410016000864700523844054847e80070cf4000c00509ba00040088003001e13a400540038026001426e80010022005400184d903c6002c27581c2802b01d41224011835600160008015000a004445140158c8e381c002800109b6021a002c19d00090046273800a801f227457b400b805e25ca002c59f000230a403c8c168003000c0008011058e001400581a50256047a005c0030022004c06c800f001610e42768050802300040018005002e005400180050002004400bc4d3024e018c20a4011800a00440b0800109a2004c5e580988023001400180010022003c00ac0070016000400284d1002612a4269812b00660f941b28021085a171c26389130e8a1c22007c001000a000c0078011876616ec26980330049003e000800509a20036009834c801706ac002c0030002)) (q (ReplayFast.packedGroup 1 0xe542b34003800200a40028003000e002400783c9001a197411b83d505aa0e2473880f0801b0014004800105c6001c1e4864303de098a003c00d0006) (ReplayFast.packedGroup 0 0x105c6000c002800b0c421974131833d0ac21abc10b8e0f0216))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26990 : (runProg 6 (evenMask 217) (s26990,get4 s26990 0) p26990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h64 h69 h76 h80 h87 h91 h94 h100 h109 h116 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s26990 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4941,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z915,Z5409,Z915,Z915⟩,⟨Z1957,Z6168,Z1957,Z1957⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨Z270,Z5059,Z270,Z270⟩,⟨Z1105,(R Z5634 u117 117),Z1105,Z1105⟩,⟨Z2186,Z6592,Z2186,Z2186⟩,Z3353⟩,⟨⟨(R u76 Z470 76),Z5173,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5769,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2407,Z7031,Z2407,Z2407⟩,Z3780⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5306 u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1759 u100 100),(R Z5843 u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2662 u116 116),(R Z7728 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4278⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4984,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,(R (R Z5562 u109 109) u117 117),Z973,Z973⟩,⟨(R u7 Z1996 7),Z6260,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u7 Z308 7),(R Z5080 u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),(R Z5651 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2224,Z6664,Z2224,Z2224⟩,Z3441⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z5191 u127 127),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R Z5787 u127 127),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z7186 u116 116),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3829⟩,⟨⟨(R u80 Z798 80),Z5346,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u36 Z1819 36),(R Z5863 u117 117),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2682 36),(R Z7828 u116 116),(R u36 Z2682 36),(R u36 Z2682 36)⟩,Z4443⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5013 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,(R Z5600 u109 109),Z989,Z989⟩,⟨(R u36 Z2047 36),(R Z6396 u116 116),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z338 7),(R Z5119 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1207,(R Z5726 u109 109),Z1207,Z1207⟩,⟨(R u36 Z2250 36),Z6761,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3545⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5238,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u91 Z1580 91),Z5809,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2547 121),Z7385,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3881⟩,⟨⟨(R u65 Z849 65),Z5376,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1835 36),Z5984,(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z2825,(R Z4630 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5033 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,Z5618,Z1046,Z1046⟩,⟨(R u57 Z2095 57),Z6476,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,⟨⟨(R u1 Z398 1),Z5151,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R Z5746 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2299 46),(R Z6876 u116 116),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3663⟩,⟨⟨Z652,(R Z5286 u109 109),Z652,Z652⟩,⟨(R u65 Z1700 65),(R (R Z5827 u109 109) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z7563,Z2611,Z2611⟩,Z4114⟩,⟨⟨Z895,(R (R Z5393 u109 109) u117 117),Z895,Z895⟩,⟨Z1897,Z6056,Z1897,Z1897⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),Z4910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4946,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z940,Z5415,Z940,Z940⟩,⟨(R Z1974 u110 110),Z6188,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z2946 57)⟩,⟨⟨Z291,Z5066,Z291,Z291⟩,⟨Z1115,Z5638,Z1115,Z1115⟩,⟨Z2190,Z6612,Z2190,Z2190⟩,Z3375⟩,⟨⟨(R u76 Z479 76),(R Z5177 u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u91 Z1381 91),(R Z5773 u127 127),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2417,Z7091,Z2417,Z2417⟩,Z3789⟩,⟨⟨(R u71 Z742 71),(R Z5311 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1764 u100 100),(R Z5847 u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2667,Z7799,Z2667,Z2667⟩,Z4306⟩⟩,⟨⟨⟨Z35,Z4989,Z35,Z35⟩,⟨Z977,Z5569,Z977,Z977⟩,⟨(R u71 Z2012 71),Z6276,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z316 7),(R Z5084 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),Z5711,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2236,Z6680,Z2236,Z2236⟩,Z3447⟩,⟨⟨(R u91 Z535 91),Z5198,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5791 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2485,(R Z7246 u116 116),Z2485,Z2485⟩,Z3840⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z5350,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u36 Z1823 36),(R Z5867 u127 127),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2735,(R Z7840 u116 116),Z2735,Z2735⟩,(R Z4466 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5017 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1002,Z5606,Z1002,Z1002⟩,⟨Z2064,Z6416,Z2064,Z2064⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z361 71),(R Z5123 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1222,(R Z5730 u109 109),Z1222,Z1222⟩,⟨(R u36 Z2259 36),Z6807,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3566⟩,⟨⟨Z615,Z5242,Z615,Z615⟩,⟨Z1606,(R Z5815 u127 127),Z1606,Z1606⟩,⟨Z2576,Z7490,Z2576,Z2576⟩,Z3885⟩,⟨⟨Z859,Z5380,Z859,Z859⟩,⟨(R u36 Z1839 36),Z6004,(R u36 Z1839 36),(R u36 Z1839 36)⟩,Z2833,Z4650⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5037,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1071 u87 87) u117 117),Z5622,(R (R Z1071 u87 87) u117 117),(R (R Z1071 u87 87) u117 117)⟩,⟨(R u121 Z2123 121),Z6492,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z5157 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R Z5757 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6882,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3708⟩,⟨⟨(R u80 Z679 80),(R (R Z5291 u109 109) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1712,(R (R Z5831 u109 109) u127 127),Z1712,Z1712⟩,⟨Z2620,(R Z7616 u116 116),Z2620,Z2620⟩,Z4150⟩,⟨⟨Z902,Z5397,Z902,Z902⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z6080,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,Z2884,Z4915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4950,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z945 91),(R Z5513 u109 109),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u7 Z1981 7),Z6212,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2950 121)⟩,⟨⟨(R Z295 u69 69),Z5070,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1126 u94 94),(R Z5642 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2200,Z6632,Z2200,Z2200⟩,Z3386⟩,⟨⟨Z484,(R Z5182 u127 127),Z484,Z484⟩,⟨(R (R u91 Z1390 91) u92 92),(R Z5779 u117 117),(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨Z2427,Z7160,Z2427,Z2427⟩,Z3806⟩,⟨⟨(R u71 Z751 71),Z5333,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1802,(R Z5851 u127 127),Z1802,Z1802⟩,⟨(R u36 Z2672 36),Z7812,(R u36 Z2672 36),(R u36 Z2672 36)⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5005,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z981 28),Z5579,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2019 71),Z6292,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z322 71),(R Z5107 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1195,Z5715,Z1195,Z1195⟩,⟨Z2240,(R Z6694 u116 116),Z2240,Z2240⟩,Z3500⟩,⟨⟨(R u76 Z576 76),Z5203,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1496 u94 94),Z5796,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2507,(R Z7281 u116 116),Z2507,Z2507⟩,Z3860⟩,⟨⟨Z811,Z5366,Z811,Z811⟩,⟨(R u36 Z1827 36),(R (R Z5871 u117 117) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7846 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4570⟩⟩,⟨⟨⟨Z88,(R Z5021 u109 109),Z88,Z88⟩,⟨(R (R Z1020 u92 92) u116 116),Z5610,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2076,Z6436,Z2076,Z2076⟩,(R u28 Z3081 28)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5138,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1227,(R Z5734 u117 117),Z1227,Z1227⟩,⟨Z2274,Z6856,Z2274,Z2274⟩,Z3594⟩,⟨⟨Z624,Z5271,Z624,Z624⟩,⟨Z1659,(R (R Z5819 u109 109) u117 117),Z1659,Z1659⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7520 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4058⟩,⟨⟨Z877,Z5384,Z877,Z877⟩,⟨Z1873,Z6020,Z1873,Z1873⟩,Z2848,(R Z4670 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5041 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5626 u109 109),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u46 Z2149 46),Z6516,(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3320⟩,⟨⟨(R u65 Z431 65),(R Z5164 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R Z5761 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6979,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3722⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5298,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1729,(R Z5835 u109 109),Z1729,Z1729⟩,⟨Z2635,(R Z7665 u116 116),Z2635,Z2635⟩,(R Z4174 u117 117)⟩,⟨⟨Z906,Z5401,Z906,Z906⟩,⟨Z1925,(R Z6096 u116 116),Z1925,Z1925⟩,(R (R Z2899 u54 54) u64 64),Z4921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4980,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u87 87),(R Z5543 u109 109),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u7 Z1990 7),Z6240,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z302 7),Z5075,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),(R Z5647 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2213,(R Z6648 u116 116),Z2213,Z2213⟩,Z3424⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5187 u117 117),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u28 Z1405 28),(R Z5783 u117 117),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R Z2449 u109 109),(R Z7168 u116 116),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3824⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z5342,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R Z1813 u100 100),(R (R Z5859 u117 117) u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2678 36),(R Z7817 u116 116),(R u36 Z2678 36),(R u36 Z2678 36)⟩,(R Z4418 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5009,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z985 28),(R (R Z5583 u117 117) u127 127),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2030,Z6376,Z2030,Z2030⟩,(R u57 Z3020 57)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R Z5114 u127 127),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨Z1203,Z5720,Z1203,Z1203⟩,⟨(R u36 Z2244 36),Z6708,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3517⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5227 u109 109),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1568,Z5800,Z1568,Z1568⟩,⟨(R u57 Z2522 57),(R Z7292 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3866⟩,⟨⟨(R u65 Z840 65),Z5371,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1831 36),Z5964,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 Z2815 126),(R Z7851 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4594⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5029 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1025,Z5614,Z1025,Z1025⟩,⟨(R Z2082 u100 100),Z6452,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z5143,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1231 u87 87),Z5740,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u76 Z2281 76),Z6865,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3647⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z5281 u117 117),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u65 Z1692 65),(R Z5823 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,Z7553,Z2605,Z2605⟩,Z4094⟩,⟨⟨Z885,(R Z5389 u127 127),Z885,Z885⟩,⟨Z1888,Z6036,Z1888,Z1888⟩,Z2857,(R Z4730 u127 127)⟩⟩,⟨⟨⟨Z264,(R Z5047 u117 117),Z264,Z264⟩,⟨Z1082,(R Z5630 u109 109),Z1082,Z1082⟩,⟨Z2171,Z6532,Z2171,Z2171⟩,Z3335⟩,⟨⟨(R Z461 u12 12),(R Z5169 u109 109),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1302 28),(R Z5765 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7018,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3763⟩,⟨⟨(R u7 Z720 7),(R Z5302 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,(R Z5839 u117 117),Z1755,Z1755⟩,⟨Z2658,(R Z7685 u116 116),Z2658,Z2658⟩,(R Z4249 u127 127)⟩,⟨⟨Z911,Z5405,Z911,Z911⟩,⟨(R u46 Z1933 46),Z6128,(R u46 Z1933 46),(R u46 Z1933 46)⟩,Z2920,Z4930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4942,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z916,Z5410,Z916,Z916⟩,⟨Z1963,Z6172,Z1963,Z1963⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨Z287,Z5060,Z287,Z287⟩,⟨Z1106,Z5635,Z1106,Z1106⟩,⟨(R Z2187 u110 110),(R Z6596 u116 116),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3357⟩,⟨⟨Z472,(R Z5174 u117 117),Z472,Z472⟩,⟨(R Z1339 u94 94),(R Z5770 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2411,(R Z7032 u116 116),Z2411,Z2411⟩,Z3784⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5307 u117 117),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1760 u100 100),Z5844,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2663 u116 116),(R Z7730 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4282 u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4985,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z974,(R Z5563 u109 109),Z974,Z974⟩,⟨(R u7 Z1997 7),Z6264,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u7 Z309 7),Z5081,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R Z5652 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2226,(R Z6668 u116 116),Z2226,Z2226⟩,Z3443⟩,⟨⟨(R u76 Z523 76),(R Z5192 u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R Z5788 u127 127),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2454,Z7220,Z2454,Z2454⟩,Z3830⟩,⟨⟨(R u80 Z799 80),Z5347,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u36 Z1820 36),(R Z5864 u117 117),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u36 Z2683 36),Z7831,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5014,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z990 28),Z5601,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u36 Z2049 36),Z6400,(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z340 7),Z5120,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1219,(R Z5727 u109 109),Z1219,Z1219⟩,⟨(R u36 Z2253 36),Z6793,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3546⟩,⟨⟨Z599,(R Z5239 u109 109),Z599,Z599⟩,⟨(R u91 Z1585 91),(R Z5810 u127 127),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2548 121),Z7389,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3882⟩,⟨⟨(R u65 Z851 65),Z5377,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1836 36),Z5988,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2826,(R (R Z4633 u109 109) u117 117)⟩⟩,⟨⟨⟨Z141,(R Z5034 u109 109),Z141,Z141⟩,⟨Z1049,Z5619,Z1049,Z1049⟩,⟨(R u121 Z2112 121),Z6480,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3231⟩,⟨⟨(R u65 Z415 65),(R Z5153 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5751 u127 127),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u46 Z2304 46),Z6878,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3666⟩,⟨⟨Z657,(R Z5287 u109 109),Z657,Z657⟩,⟨(R u65 Z1701 65),(R (R Z5828 u109 109) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2612 u116 116),(R Z7566 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4118 u127 127)⟩,⟨⟨Z897,(R Z5394 u109 109),Z897,Z897⟩,⟨Z1898,Z6060,Z1898,Z1898⟩,(R (R Z2876 u87 87) u127 127),Z4911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4947,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z941 u27 27),(R Z5416 u127 127),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1975 u110 110),Z6192,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2947 57)⟩,⟨⟨Z292,Z5067,Z292,Z292⟩,⟨Z1121,(R Z5639 u117 117),Z1121,Z1121⟩,⟨Z2194,Z6616,Z2194,Z2194⟩,Z3382⟩,⟨⟨(R u76 Z480 76),Z5178,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u91 Z1384 91),Z5774,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2418,Z7115,Z2418,Z2418⟩,Z3791⟩,⟨⟨(R u71 Z745 71),(R Z5312 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,(R Z5848 u117 117),Z1765,Z1765⟩,⟨Z2668,(R Z7801 u116 116),Z2668,Z2668⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5002,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z978 28),(R Z5573 u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2013 71),Z6280,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u7 Z317 7),Z5085,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,Z5712,Z1182,Z1182⟩,⟨Z2237,(R Z6684 u116 116),Z2237,Z2237⟩,Z3488⟩,⟨⟨(R u91 Z538 91),Z5199,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5793 u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u80 Z2487 80),Z7262,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3854⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5351 u127 127),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u36 Z1824 36),(R Z5868 u127 127),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7842 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4554⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5018,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1008,(R Z5607 u127 127),Z1008,Z1008⟩,⟨Z2070,Z6424,Z2070,Z2070⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5124,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1223,(R (R Z5731 u109 109) u127 127),Z1223,Z1223⟩,⟨Z2269,(R Z6816 u116 116),Z2269,Z2269⟩,Z3581⟩,⟨⟨Z620,(R Z5243 u117 117),Z620,Z620⟩,⟨(R u28 Z1611 28),(R Z5816 u127 127),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7499 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3935⟩,⟨⟨Z864,(R Z5381 u127 127),Z864,Z864⟩,⟨(R u36 Z1842 36),Z6008,(R u36 Z1842 36),(R u36 Z1842 36)⟩,Z2836,Z4654⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z5038 u117 117),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5623,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u121 Z2125 121),Z6500,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u65 Z424 65),Z5158,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5758,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6915 u116 116),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3716⟩,⟨⟨(R u80 Z680 80),Z5292,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u36 Z1723 36),(R (R Z5832 u109 109) u117 117),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2623,Z7627,Z2623,Z2623⟩,Z4154⟩,⟨⟨Z903,Z5398,Z903,Z903⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6084,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,Z2885,Z4916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4969,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z947,Z5514,Z947,Z947⟩,⟨(R u7 Z1984 7),Z6216,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z296 u69 69),Z5071,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1127 u94 94),(R Z5643 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2207,Z6636,Z2207,Z2207⟩,Z3388⟩,⟨⟨Z485,(R Z5183 u117 117),Z485,Z485⟩,⟨(R (R u91 Z1391 91) u92 92),Z5780,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2432,Z7163,Z2432,Z2432⟩,Z3818⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5336 u117 117),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1803,(R Z5852 u127 127),Z1803,Z1803⟩,⟨(R u36 Z2674 36),(R Z7813 u116 116),(R u36 Z2674 36),(R u36 Z2674 36)⟩,(R Z4406 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5006,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,(R Z5580 u127 127),Z982,Z982⟩,⟨(R u71 Z2021 71),Z6352,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z327 71),Z5110,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1197,(R Z5716 u127 127),Z1197,Z1197⟩,⟨Z2241,(R Z6696 u116 116),Z2241,Z2241⟩,Z3501⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5204 u117 117),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R Z1498 u94 94),Z5797,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 Z2509 57),(R Z7285 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3861⟩,⟨⟨(R u1 Z814 1),Z5367,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1828 36),(R Z5872 u127 127),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u126 Z2809 126),Z7847,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4582⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5022,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5611,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z2077 u100 100),Z6440,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u71 Z366 71),(R Z5140 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1228,Z5735,Z1228,Z1228⟩,⟨(R u76 Z2275 76),Z6859,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3610⟩,⟨⟨Z625,(R Z5277 u109 109),Z625,Z625⟩,⟨(R u1 Z1666 1),(R Z5820 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7535,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z4082⟩,⟨⟨Z879,Z5385,Z879,Z879⟩,⟨Z1876,(R Z6022 u116 116),Z1876,Z1876⟩,Z2849,Z4702⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5042,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z5627 u109 109),Z1076,Z1076⟩,⟨(R u46 Z2154 46),Z6520,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3322⟩,⟨⟨Z436,(R Z5165 u109 109),Z436,Z436⟩,⟨(R u121 Z1280 121),(R Z5762 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6980 u116 116),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3754⟩,⟨⟨Z705,(R Z5299 u117 117),Z705,Z705⟩,⟨Z1743,(R (R Z5836 u109 109) u127 127),Z1743,Z1743⟩,⟨Z2637,(R Z7671 u116 116),Z2637,Z2637⟩,Z4214⟩,⟨⟨Z908,(R Z5402 u127 127),Z908,Z908⟩,⟨(R u46 Z1926 46),Z6100,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R (R Z2900 u54 54) u64 64),Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4981,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R Z5559 u109 109),Z970,Z970⟩,⟨(R u7 Z1992 7),Z6244,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z303 7),Z5077,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1137 7),(R Z5648 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2214,Z6652,Z2214,Z2214⟩,Z3425⟩,⟨⟨(R Z515 u12 12),(R Z5188 u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1407 28),(R Z5784 u117 117),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z7172 u116 116),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3826⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z5343,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R Z1814 u100 100),Z5860,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2679,Z7823,Z2679,Z2679⟩,Z4434⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5010,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z986,Z5584,Z986,Z986⟩,⟨(R u36 Z2036 36),Z6380,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u57 Z3021 57)⟩,⟨⟨Z334,Z5116,Z334,Z334⟩,⟨Z1204,Z5722,Z1204,Z1204⟩,⟨Z2245,(R Z6712 u116 116),Z2245,Z2245⟩,Z3519⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5231 u117 117),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1569,(R Z5801 u127 127),Z1569,Z1569⟩,⟨(R u121 Z2535 121),Z7316,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3868⟩,⟨⟨(R u65 Z843 65),Z5373,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1832 36),Z5968,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u126 Z2816 126),(R Z7852 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4614⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5030 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,Z5615,Z1032,Z1032⟩,⟨Z2083,Z6460,Z2083,Z2083⟩,(R (R (R Z3123 u92 92) u116 116) u128 128)⟩,⟨⟨(R u71 Z370 71),Z5146,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1232 u87 87),Z5741,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u76 Z2284 76),Z6866,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3649⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z5283,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u65 Z1694 65),(R (R Z5824 u109 109) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2607 u116 116),Z7557,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4095⟩,⟨⟨Z891,(R Z5390 u109 109),Z891,Z891⟩,⟨Z1893,Z6040,Z1893,Z1893⟩,(R (R Z2872 u117 117) u127 127),Z4904⟩⟩,⟨⟨⟨Z267,(R Z5051 u117 117),Z267,Z267⟩,⟨Z1088,(R (R Z5631 u109 109) u127 127),Z1088,Z1088⟩,⟨Z2177,Z6576,Z2177,Z2177⟩,Z3341⟩,⟨⟨(R Z462 u12 12),(R Z5170 u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5766 u109 109),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2401,(R Z7020 u116 116),Z2401,Z2401⟩,Z3775⟩,⟨⟨(R u7 Z722 7),(R Z5303 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,Z5840,Z1756,Z1756⟩,⟨Z2659,(R Z7716 u116 116),Z2659,Z2659⟩,(R Z4250 u127 127)⟩,⟨⟨Z912,Z5406,Z912,Z912⟩,⟨Z1937,Z6136,Z1937,Z1937⟩,(R (R Z2925 u116 116) u128 128),Z4931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4944 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R Z5413 u117 117),Z917,Z917⟩,⟨(R Z1971 u110 110),Z6180,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z2941 57)⟩,⟨⟨Z288,Z5064,Z288,Z288⟩,⟨Z1108,Z5636,Z1108,Z1108⟩,⟨(R Z2188 u110 110),Z6600,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3372⟩,⟨⟨Z473,Z5175,Z473,Z473⟩,⟨(R (R Z1340 u92 92) u94 94),Z5771,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2413,Z7046,Z2413,Z2413⟩,Z3786⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5309 u117 117) u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1761 u100 100),Z5845,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2664 u116 116),Z7772,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4286⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4986,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z975 28),(R Z5564 u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2007 71),Z6268,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z311 7),Z5082,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1146 7),(R Z5709 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2230,Z6672,Z2230,Z2230⟩,Z3445⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z5194,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨Z1447,(R Z5789 u109 109),Z1447,Z1447⟩,⟨Z2459,(R Z7225 u116 116),Z2459,Z2459⟩,Z3833⟩,⟨⟨(R u80 Z800 80),(R Z5348 u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u36 Z1821 36),(R (R Z5865 u117 117) u127 127),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2685 36),(R Z7832 u116 116),(R u36 Z2685 36),(R u36 Z2685 36)⟩,(R Z4454 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5015,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z997,Z5602,Z997,Z997⟩,⟨Z2054,Z6404,Z2054,Z2054⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z341 7),Z5121,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1220,(R (R Z5728 u109 109) u117 117),Z1220,Z1220⟩,⟨Z2254,Z6795,Z2254,Z2254⟩,Z3550⟩,⟨⟨Z606,Z5240,Z606,Z606⟩,⟨(R u91 Z1591 91),(R Z5812 u117 117),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2560,Z7392,Z2560,Z2560⟩,Z3883⟩,⟨⟨(R u65 Z854 65),(R Z5378 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1837 36),Z5996,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2827,(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z5035 u109 109) u127 127),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1054,Z5620,Z1054,Z1054⟩,⟨(R u121 Z2117 121),Z6484,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u65 Z418 65),Z5154,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R Z5753 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2310,(R Z6879 u116 116),Z2310,Z2310⟩,Z3668⟩,⟨⟨(R u46 Z659 46),(R (R Z5288 u109 109) u117 117),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u65 Z1704 65),(R Z5829 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z7586 u116 116),Z2613,Z2613⟩,Z4121⟩,⟨⟨Z899,(R Z5395 u109 109),Z899,Z899⟩,⟨(R (R Z1919 u69 69) u109 109),Z6068,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z4913 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4948 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z942 u27 27),(R Z5417 u127 127),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1976 u110 110),Z6200,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z293,Z5068,Z293,Z293⟩,⟨(R Z1123 u94 94),Z5640,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2196,Z6620,Z2196,Z2196⟩,Z3384⟩,⟨⟨(R u76 Z481 76),Z5180,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R u91 Z1388 91) u92 92),Z5777,(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨Z2420,(R Z7126 u116 116),Z2420,Z2420⟩,Z3803⟩,⟨⟨(R u71 Z748 71),Z5330,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1773 36),(R (R Z5849 u117 117) u127 127),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u36 Z2669 36),(R Z7806 u116 116),(R u36 Z2669 36),(R u36 Z2669 36)⟩,(R Z4390 u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5003,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z979 28),(R Z5577 u117 117),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2016 71),Z6284,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z319 71),Z5086,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1186,(R Z5713 u117 117),Z1186,Z1186⟩,⟨Z2238,Z6688,Z2238,Z2238⟩,Z3489⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z5200 u109 109),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5794 u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u80 Z2489 80),(R Z7270 u116 116),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3858⟩,⟨⟨(R u80 Z804 80),Z5363,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u36 Z1825 36),(R Z5869 u117 117),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7843,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4562⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5019,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1017 u92 92),Z5608,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2071,Z6428,Z2071,Z2071⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨(R u71 Z363 71),Z5125,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1224,Z5732,Z1224,Z1224⟩,⟨Z2271,(R Z6837 u116 116),Z2271,Z2271⟩,Z3589⟩,⟨⟨Z621,Z5245,Z621,Z621⟩,⟨(R u80 Z1640 80),(R Z5817 u109 109),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7508,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3947⟩,⟨⟨Z873,(R Z5382 u109 109),Z873,Z873⟩,⟨(R u36 Z1843 36),Z6012,(R u36 Z1843 36),(R u36 Z1843 36)⟩,Z2839,Z4662⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5039,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5624 u127 127),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R Z2131 u109 109),Z6508,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3318⟩,⟨⟨(R u65 Z428 65),(R Z5161 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5759,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6955,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3718⟩,⟨⟨Z683,Z5295,Z683,Z683⟩,⟨(R u36 Z1724 36),(R (R Z5833 u109 109) u117 117),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2632,(R Z7628 u116 116),Z2632,Z2632⟩,Z4162⟩,⟨⟨Z904,(R Z5399 u117 117),Z904,Z904⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z6092,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,Z2888,Z4918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4971 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z952 91),(R Z5517 u117 117),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u7 Z1986 7),Z6224,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2953 121)⟩,⟨⟨(R Z297 u69 69),(R Z5072 u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1128 u94 94),Z5644,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2210,Z6640,Z2210,Z2210⟩,Z3415⟩,⟨⟨Z491,Z5184,Z491,Z491⟩,⟨(R (R u91 Z1392 91) u92 92),Z5781,(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨Z2434,Z7164,Z2434,Z2434⟩,Z3821⟩,⟨⟨(R u80 Z788 80),Z5338,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1805,Z5854,Z1805,Z1805⟩,⟨Z2675,Z7814,Z2675,Z2675⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5007,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z983,(R Z5581 u117 117),Z983,Z983⟩,⟨(R u71 Z2022 71),Z6356,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3018⟩,⟨⟨(R u71 Z329 71),(R Z5111 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1198,(R Z5717 u109 109),Z1198,Z1198⟩,⟨Z2242,Z6700,Z2242,Z2242⟩,Z3503⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z5206,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1553,(R Z5798 u117 117),Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z7287,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3862⟩,⟨⟨(R u1 Z817 1),Z5368,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1829 36),Z5956,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u126 Z2812 126),(R Z7848 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4586 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5025 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5612,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R Z2078 u100 100),(R Z6444 u116 116),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z367 71),Z5141,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1229 u87 87),Z5736,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u76 Z2278 76),(R Z6861 u116 116),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3611⟩,⟨⟨Z631,Z5278,Z631,Z631⟩,⟨(R u1 Z1672 1),(R Z5821 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2593,Z7542,Z2593,Z2593⟩,Z4086⟩,⟨⟨Z882,(R Z5386 u117 117),Z882,Z882⟩,⟨Z1879,(R Z6024 u116 116),Z1879,Z1879⟩,Z2850,(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5044,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R (R Z5628 u109 109) u117 117),Z1077,Z1077⟩,⟨(R Z2160 u58 58),Z6524,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3324⟩,⟨⟨Z440,(R Z5167 u109 109),Z440,Z440⟩,⟨Z1288,(R Z5763 u109 109),Z1288,Z1288⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6990 u116 116),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3756⟩,⟨⟨(R u7 Z716 7),Z5300,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,(R (R Z5837 u109 109) u127 127),Z1744,Z1744⟩,⟨Z2638,Z7682,Z2638,Z2638⟩,(R Z4221 u109 109)⟩,⟨⟨Z909,Z5403,Z909,Z909⟩,⟨Z1928,Z6104,Z1928,Z1928⟩,(R (R Z2904 u54 54) u64 64),Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4982,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,(R Z5560 u109 109),Z971,Z971⟩,⟨(R u7 Z1993 7),Z6248,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z304 7),Z5078,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R (R Z5649 u117 117) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2220,Z6656,Z2220,Z2220⟩,Z3427⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z5189 u117 117) u127 127),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u28 Z1409 28),(R (R Z5785 u117 117) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7179,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3827⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5344 u109 109),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R Z1815 u100 100),(R Z5861 u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2680 36),(R Z7825 u116 116),(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z4441⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5011 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z987 28),(R Z5585 u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z2041 36),Z6384,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z335 7),Z5117,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1205,Z5723,Z1205,Z1205⟩,⟨(R u36 Z2247 36),Z6751,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3521⟩,⟨⟨(R u76 Z587 76),(R Z5234 u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1574 u27 27),Z5804,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u121 Z2541 121),Z7340,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3875⟩,⟨⟨(R u65 Z845 65),(R Z5374 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1833 36),Z5976,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u126 Z2818 126),(R Z4618 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5031 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1038,(R Z5616 u127 127),Z1038,Z1038⟩,⟨(R u57 Z2086 57),Z6468,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z387,(R Z5149 u109 109),Z387,Z387⟩,⟨(R Z1233 u87 87),(R Z5742 u127 127),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u76 Z2287 76),(R Z6867 u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3652⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z5284 u127 127),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u65 Z1695 65),(R Z5825 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2608 u116 116),Z7561,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4098⟩,⟨⟨Z892,(R Z5391 u109 109),Z892,Z892⟩,⟨Z1894,Z6048,Z1894,Z1894⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),Z4905⟩⟩,⟨⟨⟨Z268,(R Z5052 u117 117),Z268,Z268⟩,⟨(R (R Z1098 u30 30) u54 54),Z5632,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2183 u110 110),Z6580,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3351⟩,⟨⟨(R u76 Z467 76),(R (R Z5171 u109 109) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1322,(R (R Z5767 u109 109) u127 127),Z1322,Z1322⟩,⟨Z2402,Z7024,Z2402,Z2402⟩,Z3776⟩,⟨⟨(R u7 Z723 7),Z5304,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,Z5841,Z1757,Z1757⟩,⟨(R Z2660 u116 116),(R Z7725 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4258⟩,⟨⟨Z913,(R Z5407 u127 127),Z913,Z913⟩,⟨Z1951,Z6148,Z1951,Z1951⟩,(R (R Z2926 u116 116) u128 128),(R Z4933 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4945,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z938 u27 27),(R (R Z5414 u117 117) u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1972 u110 110),Z6184,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z2945 57)⟩,⟨⟨Z290,(R Z5065 u109 109),Z290,Z290⟩,⟨Z1114,(R Z5637 u127 127),Z1114,Z1114⟩,⟨Z2189,Z6604,Z2189,Z2189⟩,Z3373⟩,⟨⟨(R u76 Z478 76),Z5176,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u91 Z1378 91),Z5772,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2415,(R Z7051 u116 116),Z2415,Z2415⟩,Z3787⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5310,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1762 u100 100),(R Z5846 u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2665,(R Z7792 u116 116),Z2665,Z2665⟩,Z4294⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4988,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z976,(R (R Z5565 u109 109) u127 127),Z976,Z976⟩,⟨(R u71 Z2010 71),Z6272,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z314 7),Z5083,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),Z5710,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2233,Z6676,Z2233,Z2233⟩,Z3446⟩,⟨⟨(R u91 (R u76 Z529 76) 91),Z5195,(R u91 (R u76 Z529 76) 91),(R u91 (R u76 Z529 76) 91)⟩,⟨Z1461,(R Z5790 u109 109),Z1461,Z1461⟩,⟨(R (R Z2479 u16 16) u64 64),Z7241,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3835⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z5349,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u36 Z1822 36),Z5866,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2686 36),(R Z7838 u116 116),(R u36 Z2686 36),(R u36 Z2686 36)⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5016,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,Z5603,Z999,Z999⟩,⟨Z2059,Z6408,Z2059,Z2059⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u7 Z344 7),Z5122,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1221,(R Z5729 u109 109),Z1221,Z1221⟩,⟨(R u36 Z2256 36),(R Z6804 u116 116),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3564⟩,⟨⟨Z609,Z5241,Z609,Z609⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5813 u117 117) u127 127),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2570,(R Z7397 u116 116),Z2570,Z2570⟩,Z3884⟩,⟨⟨(R u65 Z856 65),Z5379,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1838 36),Z6000,(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z2830,(R (R Z4646 u109 109) u127 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5036,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5621 u117 117),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u121 Z2119 121),(R Z6488 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z421 65),Z5155,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),Z5754,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6880,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3689⟩,⟨⟨(R u46 Z661 46),(R Z5290 u109 109),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1706,(R Z5830 u109 109),Z1706,Z1706⟩,⟨Z2619,Z7615,Z2619,Z2619⟩,Z4123⟩,⟨⟨Z901,(R (R Z5396 u109 109) u127 127),Z901,Z901⟩,⟨(R (R Z1920 u69 69) u117 117),Z6076,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z2878,Z4914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4949,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z943 u27 27),Z5511,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1977,Z6208,Z1977,Z1977⟩,(R u121 Z2949 121)⟩,⟨⟨(R Z294 u69 69),(R Z5069 u117 117),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1124 u94 94),Z5641,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2198,Z6628,Z2198,Z2198⟩,Z3385⟩,⟨⟨(R u76 Z482 76),Z5181,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R u91 Z1389 91) u92 92),(R Z5778 u127 127),(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨Z2425,Z7148,Z2425,Z2425⟩,Z3805⟩,⟨⟨(R u71 Z749 71),(R Z5332 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,Z5850,Z1791,Z1791⟩,⟨Z2671,Z7808,Z2671,Z2671⟩,Z4394⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5004 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,Z5578,Z980,Z980⟩,⟨(R u71 Z2018 71),(R Z6288 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z320 71),(R Z5087 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1193,Z5714,Z1193,Z1193⟩,⟨Z2239,Z6692,Z2239,Z2239⟩,Z3498⟩,⟨⟨(R u76 Z574 76),Z5202,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1495 u94 94),(R (R Z5795 u109 109) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7275,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3859⟩,⟨⟨(R u80 Z808 80),(R Z5365 u109 109),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u36 Z1826 36),(R (R Z5870 u117 117) u127 127),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7844 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4566⟩⟩,⟨⟨⟨Z87,(R Z5020 u127 127),Z87,Z87⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5609 u109 109),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2072,Z6432,Z2072,Z2072⟩,Z3071⟩,⟨⟨(R u71 Z364 71),(R Z5126 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1226,Z5733,Z1226,Z1226⟩,⟨(R u76 Z2272 76),Z6852,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3591⟩,⟨⟨Z623,(R Z5246 u127 127),Z623,Z623⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5818 u109 109),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2584 u58 58),(R Z7510 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z4050⟩,⟨⟨Z875,Z5383,Z875,Z875⟩,⟨Z1871,Z6016,Z1871,Z1871⟩,Z2843,Z4666⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5040,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5625 u109 109),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2136,Z6512,Z2136,Z2136⟩,Z3319⟩,⟨⟨(R u65 Z430 65),Z5162,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5760 u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6957 u116 116),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3719⟩,⟨⟨(R u80 Z689 80),Z5296,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u36 Z1726 36),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2634,(R Z7641 u116 116),Z2634,Z2634⟩,Z4171⟩,⟨⟨Z905,Z5400,Z905,Z905⟩,⟨Z1924,(R Z6094 u116 116),Z1924,Z1924⟩,Z2897,Z4919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4972,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z958 91),(R Z5538 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1987 7),Z6232,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2954 121)⟩,⟨⟨(R Z298 u69 69),Z5074,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1132 7),Z5645,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2212,Z6644,Z2212,Z2212⟩,Z3422⟩,⟨⟨Z493,(R Z5186 u127 127),Z493,Z493⟩,⟨(R u91 Z1393 91),(R Z5782 u127 127),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2448 u109 109) u127 127),Z7167,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3823⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z5341,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1808,Z5855,Z1808,Z1808⟩,⟨Z2677,Z7816,Z2677,Z2677⟩,Z4414⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5008 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z984 28),(R Z5582 u117 117),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2023 71),Z6360,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z331 71),Z5112,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1200,Z5718,Z1200,Z1200⟩,⟨Z2243,(R Z6704 u116 116),Z2243,Z2243⟩,Z3505⟩,⟨⟨(R u76 Z581 76),(R Z5207 u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1557,Z5799,Z1557,Z1557⟩,⟨(R u57 Z2518 57),(R Z7290 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3863⟩,⟨⟨(R u1 Z823 1),Z5370,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1830 36),Z5960,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u126 Z2813 126),(R Z7849 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5027,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R Z5613 u117 117),Z1023,Z1023⟩,⟨(R Z2081 u100 100),Z6448,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R (R Z3119 u92 92) u116 116) u128 128)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5142,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1230 u87 87),(R Z5737 u127 127),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2280,Z6864,Z2280,Z2280⟩,Z3645⟩,⟨⟨(R Z646 u69 69),Z5280,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u65 Z1689 65),(R (R Z5822 u109 109) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2596,Z7551,Z2596,Z2596⟩,Z4093⟩,⟨⟨Z884,Z5387,Z884,Z884⟩,⟨Z1885,Z6028,Z1885,Z1885⟩,Z2851,(R Z4709 u117 117)⟩⟩,⟨⟨⟨Z261,Z5045,Z261,Z261⟩,⟨Z1079,(R Z5629 u109 109),Z1079,Z1079⟩,⟨Z2164,(R Z6528 u116 116),Z2164,Z2164⟩,Z3326⟩,⟨⟨Z459,(R (R Z5168 u109 109) u117 117),Z459,Z459⟩,⟨(R u28 Z1290 28),(R (R Z5764 u109 109) u117 117),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z7015,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3762⟩,⟨⟨(R u7 Z719 7),Z5301,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,Z5838,Z1746,Z1746⟩,⟨Z2639,(R Z7683 u116 116),Z2639,Z2639⟩,(R Z4222 u109 109)⟩,⟨⟨Z910,(R Z5404 u117 117),Z910,Z910⟩,⟨(R u46 Z1929 46),Z6108,(R u46 Z1929 46),(R u46 Z1929 46)⟩,Z2914,(R Z4929 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4983 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z972 28),(R Z5561 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1995 7),Z6252,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u7 Z305 7),Z5079,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),Z5650,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2222,Z6660,Z2222,Z2222⟩,Z3428⟩,⟨⟨(R Z519 u27 27),Z5190,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u28 Z1412 28),Z5786,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2452 u127 127),Z7185,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3828⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z5345,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R Z1816 u100 100),(R Z5862 u127 127),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2681,Z7827,Z2681,Z2681⟩,Z4442⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5012,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z988 28),Z5598,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u36 Z2042 36),Z6392,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z337 7),Z5118,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1206,(R Z5725 u109 109),Z1206,Z1206⟩,⟨Z2248,Z6757,Z2248,Z2248⟩,Z3528⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5237,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R Z1579 u27 27),Z5805,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u121 Z2542 121),Z7367,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3880⟩,⟨⟨(R u65 Z847 65),Z5375,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1834 36),Z5980,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R Z2821 u117 117),(R Z4622 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5032 u109 109) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R Z5617 u109 109),Z1044,Z1044⟩,⟨(R u57 Z2089 57),Z6472,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u1 Z392 1),Z5150,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z5744,Z1235,Z1235⟩,⟨(R Z2289 u100 100),Z6874,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3658⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z5285 u109 109),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u65 Z1698 65),(R Z5826 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2610 u116 116),(R Z7562 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4102⟩,⟨⟨Z894,(R Z5392 u109 109),Z894,Z894⟩,⟨Z1895,Z6052,Z1895,Z1895⟩,(R (R Z2874 u87 87) u117 117),Z4908⟩⟩,⟨⟨⟨Z269,Z5057,Z269,Z269⟩,⟨Z1103,Z5633,Z1103,Z1103⟩,⟨(R Z2185 u110 110),Z6584,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3352⟩,⟨⟨(R u76 Z469 76),Z5172,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5768,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2404,Z7028,Z2404,Z2404⟩,Z3778⟩,⟨⟨(R u7 Z725 7),Z5305,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,(R Z5842 u127 127),Z1758,Z1758⟩,⟨(R Z2661 u116 116),Z7727,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4274⟩,⟨⟨Z914,(R Z5408 u117 117),Z914,Z914⟩,⟨Z1954,Z6152,Z1954,Z1954⟩,(R Z2928 u128 128),Z4939⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26990 ok26990)
