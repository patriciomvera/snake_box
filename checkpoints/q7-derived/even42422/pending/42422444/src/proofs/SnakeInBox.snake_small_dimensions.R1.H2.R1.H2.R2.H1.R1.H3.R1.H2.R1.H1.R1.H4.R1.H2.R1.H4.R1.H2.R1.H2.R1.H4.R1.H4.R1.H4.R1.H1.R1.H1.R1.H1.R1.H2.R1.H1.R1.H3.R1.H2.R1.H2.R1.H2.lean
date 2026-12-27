import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s34652 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473749) (lf 1044942878038360132) (lf 90117)) (node (lf 7046832169) (lf 1117012562409111576) (lf 7046832169) (lf 7046832169)) (node (lf 59928820162629) (lf 1035944469373550644) (lf 59928820162629) (lf 59928820162629)) (node (lf 136355080093924) (lf 7453160222693544607756) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9887652997285959254020) (lf 9060171800) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1450033) (lf 126450682773532) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1026932871938015290) (lf 1728595) (lf 1728595)) (node (lf 958549) (lf 828752501322055700) (lf 958549) (lf 958549))) (node (node (lf 116558232961156) (lf 100064886734902) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104751532957909034) (lf 116553870114856) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 990912328639266970) (lf 8486457149184428113996) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249067257) (lf 855785094336987158) (lf 17249067257) (lf 17249067257))) (node (node (lf 6509797401) (lf 112155286634520) (lf 6509797401) (lf 6509797401)) (node (lf 55531042021443) (lf 1144008871808286764) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859779) (lf 909811795379175450) (lf 1859779) (lf 1859779)) (node (lf 3309863) (lf 891813892295540772) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1138823) (lf 3514795) (lf 8560199081786545356862) (lf 1138823)) (node (lf 24741897609229) (lf 4832165916) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 16643981364) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 828753600296828940) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187979) (lf 9328459804) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 589852) (lf 3959857203) (lf 3959857203)) (node (lf 51132995510293) (lf 15301640250) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114783975) (lf 7305703368091958116372) (lf 17114783975) (lf 17114783975))) (node (node (lf 204823) (lf 123154362794056) (lf 204823) (lf 204823)) (node (lf 96114251527134608856825886) (lf 139646432919592) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101305045) (lf 8265123246295321624660) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 8191246163922941165590) (lf 3350935) (lf 3350935))) (node (node (lf 12013854883) (lf 116553870114840) (lf 12013854883) (lf 12013854883)) (node (lf 954875284410613892) (lf 9371954890327439704108) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9003074085041039229092) (lf 909820591069544490) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424565) (lf 7674638259462424887334) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577765) (lf 1035922479140667420) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731147) (lf 8043699250522946633782) (lf 7449731147) (lf 7449731147)) (node (lf 17114718439) (lf 7305793435686459179020) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940557) (lf 229387) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578662) (lf 1008926169741606940) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826967) (lf 116561118134336) (lf 1826967) (lf 1826967)) (node (lf 1040507) (lf 7453376399873705295892) (lf 1040507) (lf 1040507))) (node (node (lf 981871590588432522) (lf 1144030862913814612) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362592305) (lf 14227767336) (lf 4362592305) (lf 4362592305)) (node (lf 17114603743) (lf 9150612004428334268512) (lf 17114603743) (lf 17114603743)) (node (lf 3162383) (lf 7453250302382673575962) (lf 3162383) (lf 3162383))) (node (node (lf 125355869642914) (lf 116553870163992) (lf 125355869642914) (lf 125355869642914)) (node (lf 15503843527) (lf 1144014369366392884) (lf 15503843527) (lf 15503843527)) (node (lf 135805726957799) (lf 134705745166440) (lf 135805726957799) (lf 135805726957799)) (node (lf 3277119) (lf 8560199068592405823526) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4899282969) (lf 3359103) (lf 4899282969) (lf 4899282969)) (node (lf 3154468903) (lf 100059450884124) (lf 3154468903) (lf 3154468903)) (node (lf 44535523156041) (lf 126456051843126) (lf 44535523156041) (lf 44535523156041)) (node (lf 811059) (lf 7674521155976508391444) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 1105960) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 94561490010152) (lf 135802505322647) (lf 135802505322647)) (node (lf 16644833492) (lf 1008918473160097864) (lf 16644833492) (lf 16644833492)) (node (lf 1810621) (lf 6125057705276382412822) (lf 1810621) (lf 1810621))) (node (node (lf 6375596059) (lf 100059182235672) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 954857684640104492) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 1103478675124649996) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195163) (lf 8781559990880253329434) (lf 3195163) (lf 3195163))) (node (node (lf 10847144912193109426215) (lf 589848) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12175256455500754599946) (lf 12885426228) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9076843046387410583718) (lf 6051198665889813790732) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457353) (lf 7453340386469849055280) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 999907981276201030) (lf 155659)) (node (lf 90067113590792198824411146) (lf 1144037459110920216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939107644646129676) (lf 1008926169741606964) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16644907236) (lf 6051225687487578062860) (lf 16644907236) (lf 16644907236))) (node (node (lf 112711552868493) (lf 9060286488) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132681343016) (lf 105557948629020) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6107586627) (lf 1026937269984591930) (lf 6107586627) (lf 6107586627)) (node (lf 2007253) (lf 7674584206371291693076) (lf 2007253) (lf 2007253))) (node (node (lf 30238247673875) (lf 1008906381418037302) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953559213) (lf 136347495333928) (lf 12953559213) (lf 12953559213)) (node (lf 6241869909) (lf 8412697194487219961932) (lf 6241869909) (lf 6241869909)) (node (lf 17249018049) (lf 999900282413105174) (lf 17249018049) (lf 17249018049))) (node (node (lf 1297089471254331416) (lf 139646432772120) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 55531042086981) (lf 8043699245025388494892) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930162274341) (lf 1103492970386636836) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195179) (lf 7453340379872779288612) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3506533) (lf 7674755370644922777670) (lf 1204363)) (node (lf 59926672416781) (lf 123151745089564) (lf 59926672416781) (lf 59926672416781)) (node (lf 8117504253868195217548) (lf 918834384642457654) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941709) (lf 828755799320117260) (lf 1941709) (lf 1941709))) (node (node (lf 1695889) (lf 100064886702108) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 1026932871938015260) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726246480931749908) (lf 17046683706) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781943) (lf 882806691967041556) (lf 16577781943) (lf 16577781943))) (node (node (lf 50029725442067) (lf 1138760) (lf 50029725442067) (lf 50029725442067)) (node (lf 140200686117047) (lf 116553870278696) (lf 140200686117047) (lf 140200686117047)) (node (lf 1826911) (lf 123159530176596) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 8781559988681230073878) (lf 3383707) (lf 3383707))) (node (node (lf 8338730055520019054755) (lf 126450682724376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276964839556) (lf 126455380754476) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1892455) (lf 134702523875376) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 891813892429758502) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3473785) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 3892740124) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448523) (lf 9150503894947532996662) (lf 14027448523) (lf 14027448523)) (node (lf 17114718383) (lf 7674755338759085572108) (lf 17114718383) (lf 17114718383))) (node (node (lf 1543675923) (lf 9328558120) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 1026943867054456860) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967005383) (lf 9150566950839874437184) (lf 14967005383) (lf 14967005383)) (node (lf 1007709) (lf 7674755343157132083220) (lf 1007709) (lf 1007709))) (node (node (lf 15944730714125) (lf 15033171979) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389105) (lf 1026943867054456872) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114587355) (lf 139653010145376) (lf 17114587355) (lf 17114587355)) (node (lf 3293455) (lf 891813891624452122) (lf 3293455) (lf 3293455))) (node (node (lf 125355869642884) (lf 475160) (lf 125355869642884) (lf 125355869642884)) (node (lf 4899528773) (lf 119852807700532) (lf 4899528773) (lf 4899528773)) (node (lf 135805324288167) (lf 1103509464806129726) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408193) (lf 7453277332776530870314) (lf 3408193) (lf 3408193)))) (node (node (node (lf 145140367032344) (lf 3539327) (lf 145140367032344) (lf 145140367032344)) (node (lf 7449468967) (lf 981884780365135900) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502292552) (lf 918839882200645690) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2007267) (lf 6125012668180596998164) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 94567328710700) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 918828887084204072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357961290) (lf 14227767368) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544902529118) (lf 8191093041535610290198) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10671579287) (lf 112155286536216) (lf 10671579287) (lf 10671579287)) (node (lf 6644359235) (lf 1144008871808237612) (lf 6644359235) (lf 6644359235)) (node (lf 17248821457) (lf 909804098797781004) (lf 17248821457) (lf 17248821457)) (node (lf 3490077) (lf 7674593222366639472676) (lf 3490077) (lf 3490077))) (node (node (lf 127005875364007) (lf 13690830872) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980291) (lf 589876) (lf 13758980291) (lf 13758980291)) (node (lf 66527500755045) (lf 828743704692031500) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293515) (lf 7674755358550294872112) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548883) (lf 3162463) (lf 1044946176573243466) (lf 548883)) (node (lf 10994520702000933650442) (lf 1117019159478976536) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130306155323595) (lf 1035951066443415604) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040681643) (lf 7010456379322219577356) (lf 16040681643) (lf 16040681643))) (node (node (lf 7527046280383705464964) (lf 119855827861528) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 1008911876090232860) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 14630469690) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 828753600833699860) (lf 8121147447) (lf 8121147447))) (node (node (lf 1252030385236410391) (lf 112159246352442) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 35738356244527) (lf 12214255656) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321741) (lf 123158993305676) (lf 6510321741) (lf 6510321741)) (node (lf 3187075) (lf 8191210135125922136086) (lf 3187075) (lf 3187075))) (node (node (lf 2617548835) (lf 1008900880973791256) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 9371864818334892130348) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076771388835266596) (lf 1103478676869480486) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326251) (lf 7674755351953225105444) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597587) (lf 3244399) (lf 8191291228506517274698) (lf 1597587)) (node (lf 97318390292621) (lf 94561490010140) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 12214288438) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 7453277316283856453644) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302663) (lf 9328721948) (lf 1302663) (lf 1302663)) (node (lf 1387172460461703188) (lf 1144026463994478620) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14832804037) (lf 12885491776) (lf 14832804037) (lf 14832804037)) (node (lf 1693419988264583272) (lf 999900282278887444) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85231410240267290920763402) (lf 1026932874555457612) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551833759) (lf 139646433034280) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825364451407) (lf 136353669906516) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260681) (lf 6493992588950267789338) (lf 3260681) (lf 3260681))) (node (node (lf 29140078370853) (lf 100059450884120) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630151028807) (lf 864791188308672564) (lf 56630151028807) (lf 56630151028807)) (node (lf 56631493189671) (lf 1103492971191943216) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359035) (lf 1044936279760633894) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 116553870114844) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198023) (lf 9371900852629469298742) (lf 13893198023) (lf 13893198023)) (node (lf 1007735) (lf 5682272796012252938260) (lf 1007735) (lf 1007735))) (node (node (lf 5570224147) (lf 9328721960) (lf 5570224147) (lf 5570224147)) (node (lf 101717107859607) (lf 1144037459110920220) (lf 101717107859607) (lf 101717107859607)) (node (lf 14966907031) (lf 9150593972437638709312) (lf 14966907031) (lf 14966907031)) (node (lf 2105581) (lf 8191291198819703324692) (lf 2105581) (lf 2105581))) (node (node (lf 10478164980977407000588) (lf 15436144742) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197695665) (lf 1117018059967332392) (lf 141300197695665) (lf 141300197695665)) (node (lf 17114587343) (lf 139653278580836) (lf 17114587343) (lf 17114587343)) (node (lf 3227925) (lf 7453340374375221149722) (lf 3227925) (lf 3227925))) (node (node (lf 30239724216359) (lf 954868679756480536) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436416069) (lf 139646432919604) (lf 5436416069) (lf 5436416069)) (node (lf 127008828350631) (lf 936859781019861066) (lf 127008828350631) (lf 127008828350631)) (node (lf 3195205) (lf 7453376411968333201450) (lf 3195205) (lf 3195205)))) (node (node (node (lf 352267) (lf 1879244811) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 1144014369366392860) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573325) (lf 12885426234) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023635) (lf 7231817312605183361044) (lf 2023635) (lf 2023635))) (node (node (lf 46732801155093) (lf 105562444922932) (lf 46732801155093) (lf 46732801155093)) (node (lf 12886417590) (lf 1026915279751708712) (lf 12886417590) (lf 12886417590)) (node (lf 104576584825607806998102042) (lf 15033172040) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304358756543) (lf 7453232285785140805654) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14966579351) (lf 126450682527768) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 8043600165833586163756) (lf 15235326147) (lf 15235326147)) (node (lf 6913024067) (lf 936830094205911060) (lf 6913024067) (lf 6913024067)) (node (lf 3244321) (lf 7453250307880231714852) (lf 3244321) (lf 3244321))) (node (node (lf 1035927981531652230) (lf 1008922871206674456) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8043708269824413548682) (lf 1008918473160097844) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500754985) (lf 7453151215494289850380) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490125) (lf 891817192172601406) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3342687) (lf 7453367415764194721854) (lf 1138821)) (node (lf 1417261) (lf 3489988636) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 15301640244) (lf 121510062301381) (lf 121510062301381)) (node (lf 130857723052202) (lf 7674539165976971395084) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 385055) (lf 1105944) (lf 385055) (lf 385055)) (node (lf 105564995960976) (lf 1116998268757737500) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698569923) (lf 1035951066443415610) (lf 14698569923) (lf 14698569923)) (node (lf 17114800375) (lf 8191102047635353419796) (lf 17114800375) (lf 17114800375))) (node (node (lf 12282224791) (lf 105562176553024) (lf 12282224791) (lf 12282224791)) (node (lf 69823216705591) (lf 116553870164008) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241755165) (lf 9371972922318135263308) (lf 6241755165) (lf 6241755165)) (node (lf 3252619) (lf 8191237156723686408214) (lf 3252619) (lf 3252619))) (node (node (lf 11476967587) (lf 3892740120) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 9371900847131911159852) (lf 117111747289221) (lf 117111747289221)) (node (lf 125909316706469) (lf 909818392046288934) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244337) (lf 828755801064947750) (lf 3244337) (lf 3244337)))) (node (node (node (lf 106501) (lf 3482023) (lf 106501) (lf 106501)) (node (lf 130303739125925) (lf 954857684640038940) (lf 130303739125925) (lf 130303739125925)) (node (lf 6376005711) (lf 105565330604086) (lf 6376005711) (lf 6376005711)) (node (lf 1648378493358686254) (lf 909828289194442764) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1695903) (lf 119856096296988) (lf 1695903) (lf 1695903)) (node (lf 34638307680295) (lf 1035944469373550620) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728711) (lf 112163071557696) (lf 1728711) (lf 1728711)) (node (lf 17249018089) (lf 7453340371076686266388) (lf 17249018089) (lf 17249018089))) (node (node (lf 120407194820755) (lf 1008922874092453972) (lf 120407194820755) (lf 120407194820755)) (node (lf 1144019871287591070) (lf 13690830888) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 12913288357932668928030) (lf 123159932829786) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195149) (lf 7305658335394219212826) (lf 3195149) (lf 3195149))) (node (node (lf 88255274378863047984037892) (lf 12214255640) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1468229558850879559) (lf 1008906378532012084) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 108203214782563847118798886) (lf 134703329247300) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522875) (lf 7453376409769309945894) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1237127) (lf 3441021) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 126450682724380) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 123157516910646) (lf 16040714439) (lf 16040714439)) (node (lf 1007715) (lf 828744804740546580) (lf 1007715) (lf 1007715))) (node (node (lf 12013707411) (lf 119856096297000) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 15435874332) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843413) (lf 126456722931776) (lf 1843413) (lf 1843413)) (node (lf 2007261) (lf 7231817313704694988822) (lf 2007261) (lf 2007261))) (node (node (lf 516127) (lf 16644137080) (lf 516127) (lf 516127)) (node (lf 1153027620231151792) (lf 17046683688) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6510338141) (lf 134705744666728) (lf 6510338141) (lf 6510338141)) (node (lf 3277079) (lf 7674737332057157451802) (lf 3277079) (lf 3277079))) (node (node (lf 56628540203047) (lf 12885426200) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 981890277923356724) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 1103509466953613406) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227975) (lf 882806693846089776) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1400971) (lf 94567328481304) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 116553870163996) (lf 16040452267) (lf 16040452267)) (node (lf 114912791199888) (lf 589882) (lf 114912791199888) (lf 114912791199888)) (node (lf 1728691) (lf 8191048004439824875540) (lf 1728691) (lf 1728691))) (node (node (lf 83418980732527781374738436) (lf 119852807651339) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136352328261814) (lf 1144008871808172072) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 16643981384) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153061708850118878) (lf 7231916392896497319958) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 4362330141) (lf 94560953106456) (lf 4362330141) (lf 4362330141)) (node (lf 14161633475) (lf 9371765739143089799212) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 1103509462121775126) (lf 15369789603) (lf 15369789603)) (node (lf 3162407) (lf 7453277329477995986980) (lf 3162407) (lf 3162407))) (node (node (lf 3288670247) (lf 1117009263874179096) (lf 3288670247) (lf 3288670247)) (node (lf 59928551710789) (lf 1144026463994478644) (lf 59928551710789) (lf 59928551710789)) (node (lf 57731139051561) (lf 8781316788803793485836) (lf 57731139051561) (lf 57731139051561)) (node (lf 3342673) (lf 891820490707484740) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 1071964475802632260) (lf 155653)) (node (lf 10920940892388331929636) (lf 1026943867054456856) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 44535388872717) (lf 14227767348) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638249700) (lf 7674521151578461880332) (lf 15638249700) (lf 15638249700))) (node (node (lf 9887797112474035109892) (lf 3892510731) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737416622125) (lf 475164) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107603027) (lf 13690830906) (lf 6107603027) (lf 6107603027)) (node (lf 958517) (lf 7231862348601457147924) (lf 958517) (lf 958517))) (node (node (lf 116558232961156) (lf 100064618414134) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104751532957909018) (lf 119852807651368) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 999919527894007962) (lf 116561923440716) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17249067233) (lf 882806692101259286) (lf 17249067233) (lf 17249067233))) (node (node (lf 6510092317) (lf 123151745089560) (lf 6510092317) (lf 6510092317)) (node (lf 46734412161093) (lf 105564659515436) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859747) (lf 1103509462390210586) (lf 1859747) (lf 1859747)) (node (lf 3326247) (lf 909828290805055524) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204359) (lf 3391845) (lf 7674737355146901635140) (lf 1204359)) (node (lf 59926403964965) (lf 112155286634524) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793800333) (lf 17046683700) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693613) (lf 7305658327697637818380) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187975) (lf 9060122652) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 954875276826345500) (lf 3959873587) (lf 3959873587)) (node (lf 12544308438262509879364) (lf 1144039658134208570) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2089207) (lf 7453277320681902964756) (lf 2089207) (lf 2089207))) (node (node (lf 204821) (lf 125353386082376) (lf 204821) (lf 204821)) (node (lf 96114251527134608588390430) (lf 1008911876090232872) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101305037) (lf 8412697198885266473044) (lf 15101305037) (lf 15101305037)) (node (lf 3449251) (lf 8560181045397803286550) (lf 3449251) (lf 3449251))) (node (node (lf 15235080355) (lf 119852807651352) (lf 15235080355) (lf 15235080355)) (node (lf 1026932878448541828) (lf 125355869110316) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003056068993060733092) (lf 1103492970789290026) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473717) (lf 8560081975002093977638) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483134469) (lf 3408249) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511117) (lf 11543085084) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 8265060179407863906358) (lf 6375989319) (lf 6375989319)) (node (lf 16040911055) (lf 7453367388276404027404) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027202705) (lf 1138716) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578646) (lf 1026940568519524380) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023623) (lf 9150539929242110165056) (lf 2023623) (lf 2023623)) (node (lf 1007707) (lf 7674737328758622568468) (lf 1007707) (lf 1007707))) (node (node (lf 1946378261) (lf 1008926172627337306) (lf 1946378261) (lf 1946378261)) (node (lf 175926223028272) (lf 1144030862041055272) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202833862863) (lf 9371972933313251541088) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211535) (lf 7305703371390492999706) (lf 3211535) (lf 3211535))) (node (node (lf 1026915284114751620) (lf 119852807700504) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177349128326) (lf 105557411708980) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777095) (lf 909831586185822270) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309887) (lf 8781559997477323096102) (lf 3309887) (lf 3309887)))) (node (node (node (lf 145138219417604) (lf 3383707) (lf 145138219417604) (lf 145138219417604)) (node (lf 4228243499) (lf 864791188308672540) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412365) (lf 136351656640566) (lf 53331750412365) (lf 53331750412365)) (node (lf 679987) (lf 8191029990041315360788) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 327691) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 819749693805658152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 13690830920) (lf 1794139) (lf 1794139)) (node (lf 1153055660864929980) (lf 6493992586751244533782) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 4228112407) (lf 3892543512) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 1008900880973856812) (lf 5033730115) (lf 5033730115)) (node (lf 15101321425) (lf 1103490769752735756) (lf 15101321425) (lf 15101321425)) (node (lf 3244315) (lf 6494001601647080685604) (lf 3244315) (lf 3244315))) (node (node (lf 10847144912193109418018) (lf 136347495497752) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 120410416455883) (lf 1116998268757737524) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870068535266164902) (lf 6124985642184786214924) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162443) (lf 7453367408067613327408) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286731) (lf 3440987) (lf 1044943977549987910) (lf 286731)) (node (lf 10994466657705893576714) (lf 15301640216) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 100344827939109294114897932) (lf 1026940568519524404) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960203) (lf 6125012663782550487052) (lf 16040960203) (lf 16040960203))) (node (node (lf 112711552835717) (lf 9328721944) (lf 112711552835717) (lf 112711552835717)) (node (lf 1369121227842879528) (lf 918839882200645660) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1745107) (lf 14227767354) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 8191093040436098662420) (lf 2023543) (lf 2023543))) (node (node (lf 30238650343447) (lf 12214951990) (lf 30238650343447) (lf 30238650343447)) (node (lf 12886450348) (lf 139646432870440) (lf 12886450348) (lf 12886450348)) (node (lf 6241869901) (lf 119860458373196) (lf 6241869901) (lf 6241869901)) (node (lf 17248821441) (lf 1044936278686892054) (lf 17248821441) (lf 17248821441))) (node (node (lf 1297089473536049180) (lf 94561490010136) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 97926090784102505085681668) (lf 8265060173910305767468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280644) (lf 909817292937314340) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244331) (lf 7453367401470543560740) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3539301) (lf 8191264204709729747014) (lf 1335435)) (node (lf 59926403915789) (lf 125351036780572) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 954863182198292534) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941677) (lf 7453250294686092181516) (lf 1941677) (lf 1941677))) (node (node (lf 1302667) (lf 9328607260) (lf 1302667) (lf 1302667)) (node (lf 100067571941522) (lf 1035940071326973980) (lf 100067571941522) (lf 100067571941522)) (node (lf 12544308438262509764628) (lf 1144050653250650170) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023607) (lf 891813891221798932) (lf 2023607) (lf 2023607))) (node (node (lf 50031738724379) (lf 954875280517398604) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200686117039) (lf 125351037042728) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690034767) (lf 125358553464916) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178761) (lf 8191291199919214952470) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 426008) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 136350985551916) (lf 1630279) (lf 1630279)) (node (lf 61029942616135) (lf 1103489672657010736) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408183) (lf 909828290939273254) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 10000375941) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 105557411659804) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448519) (lf 8265096208204882935862) (lf 14027448519) (lf 14027448519)) (node (lf 140203773452495) (lf 8191264172823892541452) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1812111379) (lf 100059182333963) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 1035951066443415580) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967005335) (lf 9371927879724791709760) (lf 14967005335) (lf 14967005335)) (node (lf 893021) (lf 8191264177221939052564) (lf 893021) (lf 893021))) (node (node (lf 51129237069845) (lf 1144037459983581280) (lf 51129237069845) (lf 51129237069845)) (node (lf 141300197744825) (lf 15033172008) (lf 141300197744825) (lf 141300197744825)) (node (lf 14967070879) (lf 9372063005305799114848) (lf 14967070879) (lf 14967070879)) (node (lf 3326223) (lf 909828290133966874) (lf 3326223) (lf 3326223))) (node (node (lf 1368103) (lf 136347495383064) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 123151745237044) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608413863) (lf 1103490773510832196) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440961) (lf 909828291207708714) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1138699) (lf 9059893259) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 1008906378532012060) (lf 7449600047) (lf 7449600047)) (node (lf 1513254010252525640) (lf 954868679756480570) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2007251) (lf 6272586620770541846548) (lf 2007251) (lf 2007251))) (node (node (lf 46732801122323) (lf 11543085067) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651826838) (lf 954857684640038952) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 1008926169741606984) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544902529086) (lf 8560027923010472411158) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12819095707) (lf 116553869918232) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 819749694074175532) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214564942032) (lf 1103509461450686476) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522845) (lf 8560036937906308562980) (lf 3522845) (lf 3522845))) (node (node (lf 819750800901554310) (lf 1117004865827602456) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698520779) (lf 139646433034292) (lf 14698520779) (lf 14698520779)) (node (lf 57731273498697) (lf 7010429357724455305228) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342667) (lf 8191264192615101841456) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548899) (lf 3244383) (lf 1071967774337515594) (lf 548899)) (node (lf 11745468587) (lf 16643981336) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 15033172020) (lf 114912724082829) (lf 114912724082829)) (node (lf 15235375275) (lf 7231817308207136849932) (lf 15235375275) (lf 15235375275))) (node (node (lf 918828891648401546) (lf 119852807421963) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 864788446912544912) (lf 1026926274868150300) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794259) (lf 1117012562409111610) (lf 1794259) (lf 1794259)) (node (lf 8523800679) (lf 7305658332095684329492) (lf 8523800679) (lf 8523800679))) (node (node (lf 1252030385236402194) (lf 119852807700491) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 69823350956091) (lf 1144014369366392872) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321693) (lf 9150593979034708475980) (lf 6510321693) (lf 6510321693)) (node (lf 3195139) (lf 7305793441184017317910) (lf 3195139) (lf 3195139))) (node (node (lf 2885984291) (lf 1026915279751708696) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 8043735273822407524396) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304034852) (lf 101166210785318) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3457325) (lf 8191264186018032074788) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597603) (lf 3285391) (lf 8781650089261079969866) (lf 1597603)) (node (lf 130304007577771) (lf 819749693805658140) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 1116992771199549494) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 855785093665898508) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 116557292929052) (lf 1433735) (lf 1433735)) (node (lf 11363716796102272647188) (lf 981901273039798300) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14832803989) (lf 7822338327135587500096) (lf 14832803989) (lf 14832803989)) (node (lf 206716307161204) (lf 1044936278552674324) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 85232590831888008332066826) (lf 13691347020) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144030826654) (lf 954875276826345512) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825364451359) (lf 139652204838996) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293449) (lf 7305649328194964455450) (lf 3293449) (lf 3293449))) (node (node (lf 55528357437477) (lf 864791188308672536) (lf 55528357437477) (lf 55528357437477)) (node (lf 1468216364308684866) (lf 918834384642424884) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 61029808136231) (lf 909823890007081008) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391803) (lf 1071957877524906022) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 119852807651356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972619) (lf 119858981978166) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 6051207677487115059220) (lf 974947) (lf 974947))) (node (node (lf 5570256915) (lf 112159246352424) (lf 5570256915) (lf 5570256915)) (node (lf 135802102669479) (lf 1035953265466703900) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577716375) (lf 9371954901322555981888) (lf 16577716375) (lf 16577716375)) (node (lf 2105565) (lf 8560226080294565445652) (lf 2105565) (lf 2105565))) (node (node (lf 1302559) (lf 15435874315) (lf 1302559) (lf 1302559)) (node (lf 869299194305118384) (lf 1144039658134208552) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17114587295) (lf 136354877866086) (lf 17114587295) (lf 17114587295)) (node (lf 3162391) (lf 7305793443383040573466) (lf 3162391) (lf 3162391))) (node (node (lf 56628003282983) (lf 981890277923356696) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047028805) (lf 105557948629044) (lf 7047028805) (lf 7047028805)) (node (lf 135805726941383) (lf 936859781422514250) (lf 135805726941383) (lf 135805726941383)) (node (lf 3227973) (lf 7674755355251759988778) (lf 3227973) (lf 3227973)))) (node (node (node (lf 614411) (lf 9328361496) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 105557411708956) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 1116998268757737530) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023603) (lf 7305604288900155785236) (lf 2023603) (lf 2023603))) (node (node (lf 46732801187861) (lf 9060286516) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261814) (lf 1035922479140667432) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610379350219) (lf 1144037459110920264) (lf 122610379350219) (lf 122610379350219)) (node (lf 140204310388959) (lf 7674593214670058078230) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14966841503) (lf 229400) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 8412535047308448284716) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 936830094608564244) (lf 15504023779) (lf 15504023779)) (node (lf 3277089) (lf 828759099465662500) (lf 3277089) (lf 3277089))) (node (node (lf 8486322024707295297670) (lf 1026937269984591896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 1026932871938015284) (lf 1679437) (lf 1679437)) (node (lf 57731273269289) (lf 7674512144379207122956) (lf 57731273269289) (lf 57731273269289)) (node (lf 3178833) (lf 909831590682116158) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 7453376422963449479230) (lf 1204357)) (node (lf 26941055131685) (lf 100059182333980) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 1117018059967332404) (lf 130306155323589) (lf 130306155323589)) (node (lf 129757540335786) (lf 8559982881516640485388) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 647199) (lf 136348502523928) (lf 647199) (lf 647199)) (node (lf 105564995944592) (lf 1144019866924613660) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569875) (lf 15033172026) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 8560036929110215540756) (lf 16712130791) (lf 16712130791))) (node (node (lf 819742003734659206) (lf 12885426187) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823216705583) (lf 119852807700520) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305051) (lf 126457528238156) (lf 15101305051) (lf 15101305051)) (node (lf 3260675) (lf 8560172038198548529174) (lf 3260675) (lf 3260675))) (node (node (lf 12013838499) (lf 105557411659800) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 119858310889516) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307766132901) (lf 1103492970520854566) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309873) (lf 7453250308979743342630) (lf 3309873) (lf 3309873)))) (node (node (node (lf 172037) (lf 3359091) (lf 172037) (lf 172037)) (node (lf 103915460059277) (lf 981879282806915100) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449747535) (lf 9150449851752004452406) (lf 7449747535) (lf 7449747535)) (node (lf 1648386740299874350) (lf 936849886958714892) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1695919) (lf 123154631229468) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 14227767324) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728663) (lf 9150503900445091135552) (lf 1728663) (lf 1728663)) (node (lf 141303956185273) (lf 7305793440084505690132) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86871821664394) (lf 1026937272601968724) (lf 86871821664394) (lf 86871821664394)) (node (lf 9371810785588483047582) (lf 1144026463994478632) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 12913288357382577569822) (lf 126458467762266) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244301) (lf 7453232287984164061210) (lf 3244301) (lf 3244301))) (node (node (lf 125905692565667) (lf 1144014369366392856) (lf 125905692565667) (lf 125905692565667)) (node (lf 1468229558850871362) (lf 1026920777309929524) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 131407277777123) (lf 111063023394890) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162431) (lf 8560181054193896308774) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1368199) (lf 3473789) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 426012) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 8486529194683838267446) (lf 16040845519) (lf 16040845519)) (node (lf 1007699) (lf 7231799298206673846292) (lf 1007699) (lf 1007699))) (node (node (lf 14161191059) (lf 123154362794024) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 16643981340) (lf 100617327796375) (lf 100617327796375)) (node (lf 2040021) (lf 136352327729216) (lf 2040021) (lf 2040021)) (node (lf 2007229) (lf 7305604289999667413014) (lf 2007229) (lf 2007229))) (node (node (lf 778271) (lf 2684583960) (lf 778271) (lf 778271)) (node (lf 1153027620231119024) (lf 819749693805723692) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510338129) (lf 666609718516678668) (lf 6510338129) (lf 6510338129)) (node (lf 3293463) (lf 7674755346455666966554) (lf 3293463) (lf 3293463))) (node (node (lf 10846928735012546469922) (lf 1116998268757737496) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 99739700883462732043010058) (lf 1008911876090232884) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870068535266394310) (lf 1103512766159634536) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260743) (lf 891813893100847152) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1663115) (lf 9060122648) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 119852807700508) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322190992) (lf 954875276826345530) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1108019663920054450) (lf 8559982885914686996500) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10000416900) (lf 123154631229492) (lf 10000416900) (lf 10000416900)) (node (lf 16644571321) (lf 100059182432296) (lf 16644571321) (lf 16644571321)) (node (lf 999920078253867210) (lf 17046683720) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1153061708850118846) (lf 7453277321781414592534) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 4362330137) (lf 3489988632) (lf 4362330137) (lf 4362330137)) (node (lf 8338874188302428700867) (lf 918828887084318764) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 1103490770692259866) (lf 1892579) (lf 1892579)) (node (lf 3211559) (lf 8560081973902582349860) (lf 3211559) (lf 3211559))) (node (node (lf 7046766631) (lf 1144030862041055256) (lf 7046766631) (lf 7046766631)) (node (lf 42336231399437) (lf 981901273039798324) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500509225) (lf 6124994649384040972300) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375445) (lf 909834889216999492) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 909835988728627270) (lf 286725)) (node (lf 1400875) (lf 15033171992) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 1117009263874179124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136355080093924) (lf 8191029985643268849676) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9887797121270128132100) (lf 9328607256) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 35737416622121) (lf 136347495383068) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933443) (lf 981901273039798330) (lf 5704933443) (lf 5704933443)) (node (lf 2040053) (lf 7305649324896429572116) (lf 2040053) (lf 2040053))) (node (node (lf 14228299908) (lf 954863185889493046) (lf 14228299908) (lf 14228299908)) (node (lf 11585104751532957843482) (lf 123151745187880) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810525) (lf 9371900864724097204300) (lf 1810525) (lf 1810525)) (node (lf 17249067201) (lf 909828289865531414) (lf 17249067201) (lf 17249067201))) (node (node (lf 6510092313) (lf 125351036780568) (lf 6510092313) (lf 6510092313)) (node (lf 55530505183301) (lf 11543314476) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 1103478676735262756) (lf 1876069) (lf 1876069)) (node (lf 3457321) (lf 936849888569327652) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335431) (lf 3424613) (lf 8560181070686570725444) (lf 1335431)) (node (lf 59926403964941) (lf 116553870016540) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886822541) (lf 1144050653250650164) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315497005) (lf 7453232280287582666764) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302673) (lf 3489890315) (lf 1302673) (lf 1302673)) (node (lf 3959840803) (lf 981896874993221660) (lf 3959840803) (lf 3959840803)) (node (lf 12544308438262509879316) (lf 15435874362) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17114783927) (lf 7674638249566820237332) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 126452897726536) (lf 1269787) (lf 1269787)) (node (lf 96114251522628260181950494) (lf 12885426216) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832804045) (lf 119860995244116) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 7674755344256643710998) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 123151745187864) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276495052932) (lf 9150611975841031946284) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9003074083391570215076) (lf 909820591472197674) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506485) (lf 855785095410728998) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577741) (lf 1144008871808172060) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 8412634131997808754742) (lf 7449731143) (lf 7449731143)) (node (lf 16040911023) (lf 7453376395475658784780) (lf 16040911023) (lf 16040911023))) (node (node (lf 114361021636748) (lf 94567328481320) (lf 114361021636748) (lf 114361021636748)) (node (lf 105015777091763) (lf 14630469660) (lf 105015777091763) (lf 105015777091763)) (node (lf 1630359) (lf 9371900858127027437632) (lf 1630359) (lf 1630359)) (node (lf 1007675) (lf 8191246162823429537812) (lf 1007675) (lf 1007675))) (node (node (lf 1946378253) (lf 14630871130) (lf 1946378253) (lf 1946378253)) (node (lf 106115691421881) (lf 14630469672) (lf 106115691421881) (lf 106115691421881)) (node (lf 140202833862815) (lf 9371981940512506298464) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244303) (lf 7453277323980437848090) (lf 3244303) (lf 3244303))) (node (node (lf 125355399856260) (lf 123151745237016) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120453701) (lf 112155286782004) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777063) (lf 1103492972131467326) (lf 131407277777063) (lf 131407277777063)) (node (lf 3350935) (lf 8560226090190170095654) (lf 3350935) (lf 3350935)))) (node (node (node (lf 145140366901252) (lf 3408255) (lf 145140366901252) (lf 145140366901252)) (node (lf 7449468971) (lf 918834384642424860) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412361) (lf 139650191573046) (lf 53331750412361) (lf 53331750412361)) (node (lf 111830139851395718072385586) (lf 8559964871516177481748) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161240211) (lf 1138728) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 94561892663336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 1144026463994478664) (lf 52232909840411) (lf 52232909840411)) (node (lf 2089087) (lf 7453223278585886048278) (lf 2089087) (lf 2089087))) (node (node (lf 6375596055) (lf 105557411463192) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 11543150636) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490641) (lf 909804098395127820) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277083) (lf 828753601907441700) (lf 3277083) (lf 3277083))) (node (node (lf 127005338427555) (lf 139646433034264) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893214411) (lf 1144019866924613684) (lf 13893214411) (lf 13893214411)) (node (lf 9076870067985174806694) (lf 6272559594774731063308) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195211) (lf 7453376415266868084784) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548875) (lf 3490139) (lf 936859785516154954) (lf 548875)) (node (lf 10994520702001000833034) (lf 1117018059967332376) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 114912724082885) (lf 14630469684) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040878283) (lf 6272586616372495335436) (lf 16040878283) (lf 16040878283))) (node (node (lf 774698310208405636) (lf 116557292929048) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1369129474381430824) (lf 954868679756480540) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14698586323) (lf 1144030862041055290) (lf 14698586323) (lf 14698586323)) (node (lf 8523817079) (lf 8560027921910960783380) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256632915856673923090) (lf 105562444922938) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1564735) (lf 1026920777309929512) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 8412724216084984234060) (lf 6241869853) (lf 6241869853)) (node (lf 1157564758855778496) (lf 7453340372176197894166) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1297089473536049176) (lf 94561892663320) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 97926681079912863791333380) (lf 8412634126500250615852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280612) (lf 1103509463061299236) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260715) (lf 7453376408669798318116) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597579) (lf 3457383) (lf 8781560015069509140550) (lf 1597579)) (node (lf 11068532859376786292772) (lf 327708) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854109071898132620) (lf 1008906378532044854) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 828759097855049740) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433739) (lf 105562444922908) (lf 1433739) (lf 1433739)) (node (lf 29140480991253) (lf 13690830876) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916741) (lf 1008911876090298432) (lf 14295916741) (lf 14295916741)) (node (lf 2039929) (lf 909828289731313684) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 981896878281670732) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200686117023) (lf 589864) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825498701915) (lf 9371972926716181774420) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211529) (lf 8560226081394077073430) (lf 3211529) (lf 3211529))) (node (node (lf 29139809902627) (lf 136347495333912) (lf 29139809902627) (lf 29139809902627)) (node (lf 43435608825923) (lf 139649520484396) (lf 43435608825923) (lf 43435608825923)) (node (lf 61029942616103) (lf 1103490772168654896) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424567) (lf 936849888703545382) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 4832264220) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966989007) (lf 8412670160794827784246) (lf 14966989007) (lf 14966989007)) (node (lf 140203773452463) (lf 8560199054298754662412) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1812127763) (lf 9328607272) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 15033171996) (lf 105015777091735) (lf 105015777091735)) (node (lf 14161600663) (lf 8412724209487914467392) (lf 14161600663) (lf 14161600663)) (node (lf 1711434936395595868) (lf 8560199058696801173524) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1946329101) (lf 15301640203) (lf 1946329101) (lf 1946329101)) (node (lf 141300197744817) (lf 1035953265466703912) (lf 141300197744817) (lf 141300197744817)) (node (lf 140202699612367) (lf 126459138850916) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178773) (lf 936849887898239002) (lf 3178773) (lf 3178773))) (node (node (lf 25841275035683) (lf 139646432919576) (lf 25841275035683) (lf 25841275035683)) (node (lf 5436416071) (lf 125351036928052) (lf 5436416071) (lf 5436416071)) (node (lf 131407143526599) (lf 1103509465208782916) (lf 131407143526599) (lf 131407143526599)) (node (lf 3522881) (lf 7453340383171314171946) (lf 3522881) (lf 3522881)))) (node (node (node (lf 106507) (lf 9060024331) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 12214255644) (lf 11879702699) (lf 11879702699)) (node (lf 1513262256791076940) (lf 981890277923356730) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 2007219) (lf 828747003763834900) (lf 2007219) (lf 2007219))) (node (node (lf 29139004497941) (lf 11543863340) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 981879282806915112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 14630469704) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093884496544902398014) (lf 828753600967917590) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14966579355) (lf 119852807454744) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 7527091331768779194412) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 134702523645972) (lf 1859683) (lf 1859683)) (node (lf 3178785) (lf 6494019616045590200356) (lf 3178785) (lf 3178785))) (node (node (lf 1035923583015338118) (lf 1144026463994478616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698537163) (lf 954875276826345524) (lf 14698537163) (lf 14698537163)) (node (lf 57731273498665) (lf 7231790286609372577804) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391821) (lf 8560199074089963962416) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 9518817198302440800260) (lf 3277151) (lf 999913478834339920) (lf 9518817198302440800260)) (node (lf 11611234467) (lf 1144050653250650136) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849541) (lf 1117015860944044084) (lf 121509793849541) (lf 121509793849541)) (node (lf 130857723248842) (lf 7305604284502109274124) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 918828891447050372) (lf 119856096296984) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105564995961004) (lf 1035933474257109020) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728707) (lf 1144034160575987770) (lf 1728707) (lf 1728707)) (node (lf 8523800631) (lf 7453232284685629177876) (lf 8523800631) (lf 8523800631))) (node (node (lf 100615985488019) (lf 475147) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823350956087) (lf 105557411708968) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820749) (lf 9371954907919625748556) (lf 6241820749) (lf 6241820749)) (node (lf 3219847) (lf 7453367393773962166294) (lf 3219847) (lf 3219847))) (node (node (lf 2886000675) (lf 11543085080) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 8412670155297269645356) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474425541) (lf 134702523793446) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178801) (lf 8781559996377811468324) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 94561892663324) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465227) (lf 7822284278442500816950) (lf 5436465227) (lf 5436465227)) (node (lf 69826438291535) (lf 882806691430170636) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695879) (lf 116553869918219) (lf 1695879) (lf 1695879)) (node (lf 1387172460461588500) (lf 1008922871206674460) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14295802005) (lf 8043699256020504772672) (lf 14295802005) (lf 14295802005)) (node (lf 206716307144808) (lf 1071957876316946452) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 85232590957989897477251082) (lf 981901273039798283) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1144019871287656622) (lf 1008918473160097832) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 12913153249393756454942) (lf 9372062998708729348180) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326217) (lf 7453223280784909303834) (lf 3326217) (lf 3326217))) (node (node (lf 55528894308389) (lf 954863182198259736) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106405347394) (lf 954863182198259764) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 65427854647335) (lf 1103496269726875696) (lf 65427854647335) (lf 65427854647335)) (node (lf 3440955) (lf 7453340380972290916390) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 123151745187868) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714443) (lf 9371927874227233570870) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 6124994653782087483412) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 116557292929064) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 15301640220) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577519767) (lf 125357211287616) (lf 16577519767) (lf 16577519767)) (node (lf 2105533) (lf 8560289130689348747284) (lf 2105533) (lf 2105533))) (node (node (lf 253979) (lf 15436177510) (lf 253979) (lf 253979)) (node (lf 9445602264933595545776) (lf 15435874344) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9371954918371161129118) (lf 139653412798566) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211543) (lf 7453367395972985421850) (lf 3211543) (lf 3211543))) (node (node (lf 56628540153895) (lf 1008911876090232856) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047094345) (lf 918839882200645684) (lf 7047094345) (lf 7047094345)) (node (lf 135805726941351) (lf 1103509465611436106) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162439) (lf 8191264189316566958122) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1155211) (lf 9060024344) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 4832313372) (lf 11745452199) (lf 11745452199)) (node (lf 123159329751244) (lf 1144019866924613690) (lf 123159329751244) (lf 123159329751244)) (node (lf 1859795) (lf 7453178241490100633620) (lf 1859795) (lf 1859795))) (node (node (lf 46732801122309) (lf 116557292929076) (lf 46732801122309) (lf 46732801122309)) (node (lf 136352328261814) (lf 11543085096) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066955) (lf 15301640264) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204310388927) (lf 8191102048734865047574) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 999903581552459926) (lf 136347495137304) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14161600707) (lf 8486322023603420708908) (lf 14161600707) (lf 14161600707)) (node (lf 1876195) (lf 1103509461987557396) (lf 1876195) (lf 1876195)) (node (lf 3195173) (lf 7010555471708161441828) (lf 3195173) (lf 3195173))) (node (node (lf 26940786663461) (lf 1035944469373550616) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 1035940071326974004) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500738633) (lf 8191020978444014092300) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211601) (lf 936853188446388286) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 7674755366246876266558) (lf 1335429)) (node (lf 26941055131661) (lf 3892641820) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 1144039658134208564) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857051963562) (lf 828752500785184780) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 647215) (lf 139647037456408) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 112155286896668) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1117015860944044090) (lf 1744981) (lf 1744981)) (node (lf 2040055) (lf 7453250299084138692628) (lf 2040055) (lf 2040055))) (node (node (lf 1677910037) (lf 1144019866924613643) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705567) (lf 125351036928040) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832853205) (lf 136353133035596) (lf 14832853205) (lf 14832853205)) (node (lf 3293443) (lf 7453376400973216923670) (lf 3293443) (lf 3293443))) (node (node (lf 15235063971) (lf 4832264216) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 8412724198492798189612) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474179749) (lf 909818392448942118) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375413) (lf 828759099599880230) (lf 3375413) (lf 3375413)))) (node (node (node (lf 303109) (lf 3391859) (lf 303109) (lf 303109)) (node (lf 103915728511141) (lf 1008900880973791260) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 12214403126) (lf 5302214727) (lf 5302214727)) (node (lf 13503584176538181550126) (lf 1044936278015803404) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7600842271574581133446) (lf 125353654517788) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 65425170161703) (lf 1117009263874179100) (lf 65425170161703) (lf 65425170161703)) (node (lf 1827015) (lf 8043735284817523802176) (lf 1827015) (lf 1827015)) (node (lf 16712016057) (lf 7674728321559367811092) (lf 16712016057) (lf 16712016057))) (node (node (lf 119857371897994) (lf 14227767307) (lf 119857371897994) (lf 119857371897994)) (node (lf 1144019320927797406) (lf 981901273039798312) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101321435) (lf 139652607492186) (lf 15101321435) (lf 15101321435)) (node (lf 3260685) (lf 828755800259641370) (lf 3260685) (lf 3260685))) (node (node (lf 125905692565637) (lf 105557411708952) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893165251) (lf 1035927976698888244) (lf 13893165251) (lf 13893165251)) (node (lf 128108608643271) (lf 111063023444042) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211583) (lf 7674755353052736733222) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1630343) (lf 3506557) (lf 1630343) (lf 1630343)) (node (lf 4228259887) (lf 136347495333916) (lf 4228259887) (lf 4228259887)) (node (lf 8781650092566125297862) (lf 125356540198966) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1007667) (lf 7305586274501646270484) (lf 1007667) (lf 1007667))) (node (node (lf 10403111059) (lf 126452897726504) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 17046683676) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040033) (lf 9372062987713613070400) (lf 2040033) (lf 2040033)) (node (lf 1941725) (lf 7453178242589612261398) (lf 1941725) (lf 1941725))) (node (node (lf 2080595991) (lf 94560953008152) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620096901296) (lf 94561892728876) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6510321745) (lf 1103463281961631756) (lf 6510321745) (lf 6510321745)) (node (lf 3326231) (lf 8191264180520473935898) (lf 3326231) (lf 3326231))) (node (node (lf 10847144907794660253730) (lf 1144019866924613656) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 12175202411205714526218) (lf 1026926274868150324) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 9076870068535266394278) (lf 5534689831825006821388) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293511) (lf 909828291610361904) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1155085) (lf 9328558104) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 123151745237020) (lf 16040452263) (lf 16040452263)) (node (lf 123159329751184) (lf 981896874993221690) (lf 123159329751184) (lf 123159329751184)) (node (lf 991349) (lf 6125057704176870785044) (lf 991349) (lf 991349))) (node (node (lf 116558232961156) (lf 425995) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576050203) (lf 3892740136) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253867162) (lf 8265096220299510841420) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1153061708849987774) (lf 7674638250666331865110) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 6510092319) (lf 3892641816) (lf 6510092319) (lf 6510092319)) (node (lf 1613893) (lf 1026915279751823404) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 909811794976522266) (lf 15504007363) (lf 15504007363)) (node (lf 3227943) (lf 855785095276511268) (lf 3227943) (lf 3227943))) (node (node (lf 3288670245) (lf 1008926169741606936) (lf 3288670245) (lf 3288670245)) (node (lf 59928551710733) (lf 1008922871206674484) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835916005) (lf 6493929530858903093260) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391829) (lf 936856486981271620) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 936857586492899398) (lf 548869)) (node (lf 32438747504683) (lf 1117015860944044056) (lf 32438747504683) (lf 32438747504683)) (node (lf 100344237589254090412032012) (lf 1144030862041055284) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16644907238) (lf 8559964867118130970636) (lf 16644907238) (lf 16644907238))) (node (node (lf 95117487743109) (lf 105562444922904) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416605737) (lf 139646432919580) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704933395) (lf 1008922871206674490) (lf 5704933395) (lf 5704933395)) (node (lf 2007269) (lf 7453223277486374420500) (lf 2007269) (lf 2007269))) (node (node (lf 1237015) (lf 981884783653765174) (lf 1237015) (lf 1237015)) (node (lf 11585104749883086422042) (lf 426024) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321755) (lf 8265123241897275113548) (lf 6510321755) (lf 6510321755)) (node (lf 17249018081) (lf 936849887629803542) (lf 17249018081) (lf 17249018081))) (node (node (lf 1297071879068287000) (lf 327704) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 55531042054213) (lf 7822338316140471222316) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162520133) (lf 909817292534661156) (lf 59930162520133) (lf 59930162520133)) (node (lf 3162411) (lf 1044936279626416164) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3457381) (lf 8560226106682844512324) (lf 1597575)) (node (lf 26941055082509) (lf 119852807553052) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 864791188308705334) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941733) (lf 7674593209172499939340) (lf 1941733) (lf 1941733))) (node (node (lf 1433745) (lf 9328558108) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 1008918473160097820) (lf 12282388643) (lf 12282388643)) (node (lf 12544308434414017740820) (lf 16643981370) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023655) (lf 855785094202769428) (lf 2023655) (lf 2023655))) (node (node (lf 32437539397651) (lf 1105992) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691372703) (lf 112155286896680) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008927827197329612) (lf 8486511196778003169364) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3547567) (lf 8191264178321450680342) (lf 3547567) (lf 3547567))) (node (node (lf 15235113123) (lf 125351036878872) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 9371972904725949218860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 1103509463463952426) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522869) (lf 882806693175001126) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 103915460010125) (lf 100059182432284) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 112162400469046) (lf 7449862223) (lf 7449862223)) (node (lf 17114718415) (lf 8560181039900245147660) (lf 17114718415) (lf 17114718415))) (node (node (lf 1204243) (lf 9060122664) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 1117012562409111580) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023575) (lf 119859653066816) (lf 2023575) (lf 2023575)) (node (lf 1007725) (lf 8560181044298291658772) (lf 1007725) (lf 1007725))) (node (node (lf 6241361947) (lf 1026943869671735392) (lf 6241361947) (lf 6241361947)) (node (lf 106115691421873) (lf 1144034160575987752) (lf 106115691421873) (lf 106115691421873)) (node (lf 14967070927) (lf 136354475212896) (lf 14967070927) (lf 14967070927)) (node (lf 3260687) (lf 882806692369694746) (lf 3260687) (lf 3260687))) (node (node (lf 1026915284114751620) (lf 125351036928024) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 116553870164020) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805324288199) (lf 909831586588475454) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375425) (lf 828759099868315690) (lf 3375425) (lf 3375425)))) (node (node (node (lf 145140367032324) (lf 3441023) (lf 145140367032324) (lf 145140367032324)) (node (lf 4228243495) (lf 954863182198259740) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 9372062982216054931510) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023669) (lf 6051225691885624573972) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 136348502523944) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 94562832187432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 1008922871206674504) (lf 50033349713947) (lf 50033349713947)) (node (lf 69826438225983) (lf 7674584207470803320854) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375858207) (lf 4832067608) (lf 6375858207) (lf 6375858207)) (node (lf 5570617411) (lf 1116987273641361452) (lf 5570617411) (lf 5570617411)) (node (lf 15101305041) (lf 1103492968776024076) (lf 15101305041) (lf 15101305041)) (node (lf 3293467) (lf 7453232293481722200100) (lf 3293467) (lf 3293467))) (node (node (lf 127005875298467) (lf 1026932871938015256) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 123151745351732) (lf 120410282221763) (lf 120410282221763)) (node (lf 1908841) (lf 6493920523659648335884) (lf 1908841) (lf 1908841)) (node (lf 3244363) (lf 8560181059691454447664) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286739) (lf 3539291) (lf 999910180299456586) (lf 286739)) (node (lf 10994520700901422022666) (lf 15435874328) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 121510062301387) (lf 1026943867054456884) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040878251) (lf 828747003226963980) (lf 16040878251) (lf 16040878251))) (node (node (lf 918813498284261508) (lf 116557561364504) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 106114751783085) (lf 981890277923356700) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 1026940568519524410) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 6494001592850987663380) (lf 8121147495) (lf 8121147495))) (node (node (lf 1252017190694215698) (lf 9328721978) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 35738356244535) (lf 1035927976698888232) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 8486511192379956658252) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 7674701301061115166742) (lf 3162371) (lf 3162371))) (node (node (lf 1335331) (lf 954857684640038936) (lf 1335331) (lf 1335331)) (node (lf 97926681115943860034904068) (lf 112161729380396) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678058756990325784612) (lf 1044925281758674980) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3309867) (lf 8560181053094384680996) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3162479) (lf 8560226107782356140102) (lf 1335443)) (node (lf 97318390292645) (lf 139646432772124) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 1026920777309962294) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 7305703363693911605260) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695883) (lf 9060286492) (lf 1695883) (lf 1695883)) (node (lf 1387172460461703204) (lf 1117004865827602460) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14295916693) (lf 1026926274868215872) (lf 14295916693) (lf 14295916693)) (node (lf 1693419988264583272) (lf 936849887495585812) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 50031738707987) (lf 1008918476045942860) (lf 50031738707987) (lf 50031738707987)) (node (lf 140200551833775) (lf 136347495497768) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701855) (lf 126458065109076) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227913) (lf 8560289131788860375062) (lf 3227913) (lf 3227913))) (node (node (lf 55528894275619) (lf 139646432870424) (lf 55528894275619) (lf 55528894275619)) (node (lf 56629748359235) (lf 100059450884148) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731273252903) (lf 909823889604427824) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522871) (lf 999900283486847014) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 112155286732828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730831) (lf 116560447045686) (lf 16040730831) (lf 16040730831)) (node (lf 1144045712428351662) (lf 8781559983183671934988) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3422740499) (lf 9060286504) (lf 3422740499) (lf 3422740499)) (node (lf 135802505339063) (lf 1117015860944044060) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577716423) (lf 123158187999296) (lf 16577716423) (lf 16577716423)) (node (lf 2105589) (lf 8781559987581718446100) (lf 2105589) (lf 2105589))) (node (node (lf 6241361941) (lf 15301959780) (lf 6241361941) (lf 6241361941)) (node (lf 106115557171377) (lf 15301640232) (lf 106115557171377) (lf 106115557171377)) (node (lf 140202699612319) (lf 136354743648356) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195157) (lf 1044936278955327514) (lf 3195157) (lf 3195157))) (node (node (lf 30239321546787) (lf 918839882200645656) (lf 30239321546787) (lf 30239321546787)) (node (lf 7047028807) (lf 475188) (lf 7047028807) (lf 7047028807)) (node (lf 131407143526567) (lf 1103509465343000646) (lf 131407143526567) (lf 131407143526567)) (node (lf 3547567) (lf 7453367404769078444074) (lf 3547567) (lf 3547567)))) (node (node (node (lf 221195) (lf 9059926040) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 1116992771199516700) (lf 11879702695) (lf 11879702695)) (node (lf 1513262256791076936) (lf 1008911876090232890) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023651) (lf 7010456383720266088468) (lf 2023651) (lf 2023651))) (node (node (lf 46731190542357) (lf 100064886702132) (lf 46731190542357) (lf 46731190542357)) (node (lf 136902151184567) (lf 1008900880973791272) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584816600607743361050) (lf 1026943867054456904) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304358887615) (lf 7231871356900223533078) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12819095703) (lf 125351036682264) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 7822239236948668891180) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 1103490770289606676) (lf 6913040483) (lf 6913040483)) (node (lf 3211553) (lf 828755800930730020) (lf 3211553) (lf 3211553))) (node (node (lf 1035927981061849222) (lf 981901273039798296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698504387) (lf 981896874993221684) (lf 14698504387) (lf 14698504387)) (node (lf 66527500755017) (lf 7305577262904345001996) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457357) (lf 8781560002974881234992) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1044949475108126800) (lf 1106053)) (node (lf 783720904639398026) (lf 94560953106460) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713566560397) (lf 1144037459110920244) (lf 112713566560397) (lf 112713566560397)) (node (lf 130857723248810) (lf 7453178237092054122508) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 253963) (lf 123154362794008) (lf 253963) (lf 253963)) (node (lf 97318457409680) (lf 12885426204) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728659) (lf 1026943867054456890) (lf 1728659) (lf 1728659)) (node (lf 7986798647) (lf 7674593213570546450452) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 1138746) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956063) (lf 112155286781992) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820701) (lf 125358016593996) (lf 6241820701) (lf 6241820701)) (node (lf 3227907) (lf 7674728322658879438870) (lf 3227907) (lf 3227907))) (node (node (lf 11208532131) (lf 100059182432280) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 116559775957036) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474425509) (lf 101166210834470) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211569) (lf 8560226089090658467876) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 918828887084204060) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 8265006136212335362102) (lf 5436465223) (lf 5436465223)) (node (lf 1648386740300070958) (lf 891813890684928012) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1433759) (lf 116557561364508) (lf 1433759) (lf 1433759)) (node (lf 1499191) (lf 1026937269984591900) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 8412634137495366893632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775456441) (lf 7305766418486741418004) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85232590957989897410068490) (lf 981901276328181844) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1144019871287656606) (lf 1026932871938015272) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 105785658228184424664121374) (lf 8486511200076538052698) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178765) (lf 828753601236353050) (lf 3178765) (lf 3178765))) (node (node (lf 55528894341157) (lf 1008906378532012056) (lf 55528894341157) (lf 55528894341157)) (node (lf 1468229558448218178) (lf 981884780365135924) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 108203214782563847118798918) (lf 1103509463866605616) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506491) (lf 7453367402570055188518) (lf 3506491) (lf 3506491)))) (node (node (node (lf 882795696851353733) (lf 3416479) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1433647) (lf 125351036878876) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 8412724203990356328502) (lf 14966972615) (lf 14966972615)) (node (lf 974899) (lf 6493929535256949604372) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 116557561364520) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 1144039658134208540) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108007568218308758) (lf 9150611986836148224064) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2007277) (lf 828747003898052630) (lf 2007277) (lf 2007277))) (node (node (lf 253975) (lf 16643981323) (lf 253975) (lf 253975)) (node (lf 1153027620231151800) (lf 16643981352) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843297) (lf 139654620758136) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 7453376403172240179226) (lf 3227927) (lf 3227927))) (node (node (lf 56628540137507) (lf 1026926274868150296) (lf 56628540137507) (lf 56628540137507)) (node (lf 12101532530700077023300) (lf 954868679756480564) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 131407143297191) (lf 1103509466014089296) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211591) (lf 8560199070791429079082) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1269899) (lf 9328459800) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 112155286781980) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322190992) (lf 125351037042746) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1859763) (lf 7674539170375017906196) (lf 1859763) (lf 1859763))) (node (node (lf 83417800140907063963435012) (lf 116557561364532) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16644513974) (lf 1116987273641295912) (lf 16644513974) (lf 16644513974)) (node (lf 122610245066907) (lf 15435874376) (lf 122610245066907) (lf 122610245066907)) (node (lf 140203773386943) (lf 7453250300183650320406) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2080612377) (lf 139646432673816) (lf 2080612377) (lf 2080612377)) (node (lf 15235342531) (lf 100067101294636) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 1103489670912180246) (lf 15369789635) (lf 15369789635)) (node (lf 3309861) (lf 7305703376888051138596) (lf 3309861) (lf 3309861))) (node (node (lf 2751782949) (lf 14227767320) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 13690830900) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500738601) (lf 8559955859918876213260) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244369) (lf 1044939579503476798) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 8191264200311683235902) (lf 1597573)) (node (lf 59926672416811) (lf 105557411561500) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510062301325) (lf 15435874356) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 7453223273088327909388) (lf 1941613) (lf 1941613))) (node (node (lf 1216014783430770698) (lf 139647305891864) (lf 1216014783430770698) (lf 1216014783430770698)) (node (lf 3691421747) (lf 123151745351708) (lf 3691421747) (lf 3691421747)) (node (lf 51132995624981) (lf 1144037459110920250) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130743) (lf 828759098391920660) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677910037) (lf 116557292929096) (lf 1677910037) (lf 1677910037)) (node (lf 96111964126363120197550110) (lf 475176) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853197) (lf 139651667968076) (lf 14832853197) (lf 14832853197)) (node (lf 3318163) (lf 7674737329858134196246) (lf 3318163) (lf 3318163))) (node (node (lf 11476983971) (lf 112155286732824) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839618) (lf 123156845821996) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9003074085041039229124) (lf 1103509463195516966) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391797) (lf 7453277330577507614758) (lf 3391797) (lf 3391797)))) (node (node (node (lf 565253) (lf 3252619) (lf 565253) (lf 565253)) (node (lf 97318390243469) (lf 1026915279751708700) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 1144014369366540342) (lf 6375989323) (lf 6375989323)) (node (lf 13503584176538181550126) (lf 7453340366678639755276) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879456909) (lf 1105948) (lf 11879456909) (lf 11879456909)) (node (lf 65425170161687) (lf 1144030862041055260) (lf 65425170161687) (lf 65425170161687)) (node (lf 2023647) (lf 8265096213702441074752) (lf 2023647) (lf 2023647)) (node (lf 9445854497302812360888) (lf 8191237155624174780436) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 119857170497674) (lf 14228217940) (lf 119857170497674) (lf 119857170497674)) (node (lf 1581121) (lf 1026937269984591912) (lf 1581121) (lf 1581121)) (node (lf 140202833862875) (lf 125359358771296) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293453) (lf 7305676349792728727578) (lf 3293453) (lf 3293453))) (node (node (lf 94569074278532) (lf 112155286781976) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503777987) (lf 12214255668) (lf 15503777987) (lf 15503777987)) (node (lf 128108608643239) (lf 114361558327376) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244351) (lf 8191264187117543702566) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4899151877) (lf 3539325) (lf 4899151877) (lf 4899151877)) (node (lf 7449485359) (lf 139646432870428) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 9371972910223507357750) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 7453160227091591118868) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 126453166161960) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 1144050653250650140) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711950549) (lf 954875276826345544) (lf 16711950549) (lf 16711950549)) (node (lf 1941693) (lf 7674539171474529533974) (lf 1941693) (lf 1941693))) (node (node (lf 4228112411) (lf 3489890328) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 918828887084269612) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 666609718919331852) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162395) (lf 8560199061995336056858) (lf 3162395) (lf 3162395))) (node (node (lf 10847144912192706764834) (lf 123151745351704) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12175256455500821782538) (lf 1035933474257109044) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 8781695141208057757862) (lf 5682263784414951669772) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342663) (lf 1044936280431722544) (lf 3342663) (lf 3342663)))) (node (node (node (lf 42334217805837) (lf 100064886702104) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 125351036928028) (lf 16040583343) (lf 16040583343)) (node (lf 123159329734800) (lf 1008918473160097850) (lf 123159329734800) (lf 123159329734800)) (node (lf 958565) (lf 6493992585651732906004) (lf 958565) (lf 958565))) (node (node (lf 14228299922) (lf 1138740) (lf 14228299922) (lf 14228299922)) (node (lf 32439015923739) (lf 112155286732840) (lf 32439015923739) (lf 32439015923739)) (node (lf 999920078253801626) (lf 8412670172889455689804) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1148553160883421374) (lf 8191147084731138834454) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 4362313753) (lf 105557411561496) (lf 4362313753) (lf 4362313753)) (node (lf 46734143692867) (lf 11543199788) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007331) (lf 1103492969715548186) (lf 15504007331) (lf 15504007331)) (node (lf 3260711) (lf 882806693040783396) (lf 3260711) (lf 3260711))) (node (node (lf 7046766629) (lf 14630469656) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140421) (lf 1026937269984591924) (lf 51132727140421) (lf 51132727140421)) (node (lf 136355080093924) (lf 7231799293808627335180) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424597) (lf 999906881764573252) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p34652 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xee28e7c745227e019a38ec03d03261c74108474b8e96027a8e6c78b107e472e3ab91bea3931b9c29d51c78dce0c928e2c55b0a6d470e10c8296a38312d427051bf8242043a8dec33f052546ee15b81eaa37344fc3fb51b784020f3c38c5179824245e28dac741013d46ce10c828a839307240ee51b18d7a0bd241ec857107a19928d7c41d06d612d41d051ad80a203ea8d5c1f7007a018a8d4c2fd063d469e89f8798a34b01948d1d0f10e55468609081f904b61e028cfc03f07a601928cec3410519466e2ad846ea1a3054c05280b70dce0c8c19f82988f03446c40b878103b6003c00290d0a2371ccc3ad911aa20f441c0f05199824204423e0c8330f81465e05280b70531465610c8292a32708fc14d5191a2261d8a872c015013e4394389518f902e1e3a3e9c83f0fa546360cc8250a3170354863518986b20bea3efc7c50fbd461e1a482989483290404f5185833206fa873c2fd013e439c0985141a282061a87dc19721f5460e0408065230344fc39d517f819a0432104c2fd041142d602d90b4a2c319f48b0517d86260d0a8bdc8650f67215c3d9517982ae061c0869177a2261dc28bac8330f1945ce3c788170e7d45c605f823f052545be1378298a2db01d405f823f225d1c763c78015102e1c728b5c23f052d45a613781ea8d631ac48b3c6cd1086215c42a516584061e8c3c2c8390f09458e35e82f68d6719f424185090d6542d613790b4a2c31a34358515fa1ae1e2a404c85710114576889878a908b211c422515b8e92027a3fec8570ff944ae34182a1056141f63c3907d05111f1e0ca912b21891ec61a187c70f61456615082aea2af17a4824515585460c64181486190c621848515153889e02f28a8c45b0aa9431e02c816f218d453e3a3877f013e18d40f1514d8416452e04f90e50f1145264278786a28f0cfc1465145832a16cc0f15143907e1df28a0c771227f20fc397513383f244ca89ec121030d44ee43187b0a27302e419e51378d060abc3e586b0a26b1e2488b828aa26700ec031473990a21ce2826d0c105151ca633286cd209a20ea376c7290dd944c633e8729214544be026808ca25b01c40ca91212257082c3bd910f90a21e22883d10f0ef92b4e0aa8145013e020c520c741109e1cda390ca4114b206dc569471f8fbe027c390874a8e231de43c087110e3e1cac3ee9106a2531d1404f4719813e1d043a287110e321cac3ec9107a20e019a893c83f0fb144963c088170fb9448e3cd828aa24306540ee511f8b6644761b283baa237018c001810ca23302041448739222f21443cb511580f6112405e5111a222027a886d10d013d444e41f8756a2231d5c887c83f0e8944363a390730219442e04f874522131c643ab81128f371c7c3cd5107800e0ed2882c04d037d42f603a90bca207213c3a95101836a2d9287fc03d024243f603190bf813e42fc39550fb84f6016c16581eaa1f320cc3b250f7867e061a87ac2b7066943368668778a1e7057408650f18e221d4c08750ef909e1de2876c8510ec11f5642787d4a1d7027c3a290e98e321f641d950e78ec2439642887428e2b1d8438a90e38e86027a870c76d031104f603b813ca1bf0cf4138835ca1bb029414950db819a436604f874521af1c643ab810ea1ab035408d50d38eb220cc3bf50d1821a018c867c753219b213c39550cb90a21d3a864c71f0f01431e166811a83931e0404f871f0e9107060e0801d0391050603b8140a18b06540ed414181ba0502861c2892183027c3ca90bf909e1d0285ec04b011942ee05290b9814e0cf285bc05b04f642d60cb81eaa16712d408050b18d1a1bac857d0410d5d42b600f8033037d410e375872990c21ca4429c8530d991ebe03b8140866f1a348214335866e02dc19a47278e4e1eba850d0a10f611c960d081a30cf51ace25288030d661c9442550ab8d1e17bc35750a38d1a428a84cd0990f611f2e421879f90ae1e7a391c8450e461f2c1a150a9a0ce00d23e3c7290f8d429e34a86eca14b1f1c3d4c8630f51428e36086eca143218c3ce506985621e8636690690f41427e33e86b28fff211c3ff509d8d321bea84dc80d10421eda403c863100d42664318840a12f1c8c3d682c2a12b211c3d0509384ee085a848c5250c5a0e5c213508f8c52147c1f5842688ff157c4228847103911d623a80a908fd423638086bea1171a5418a82c0a113006c01883a0a10f066411a8216a10b134426480e6a107036407d456586e61592840c0d501f541fe07d802f038941f642787948f77213c3dd507b8e0a41e618486e2a0ef017435383c2a0eb1f6c839c8330eb141c61e1906f8b7a171c33d506d815e02d401a506b8d9a2094834c84710b1419e0cd819d0cf5419635e84e0a0c7116c05e50618a4610b282fc43508d920464278810a0bb148c218505b889a11f282cc2730c9d159603d845107e115862b285610dc5414e03d836d20a5415e225905580ba0dac1e15053881a11241f850518d9a0d0c42a88570f91413e27486cd100e41364318852a097067c10b50498cfa1ac42c688431047215c411466b8cd618c429186e289e31b0c29884f108821ba2823c5d72069411628384eaa0871ac43759041908240fe4318860a07b19f42fd86b4a07719f481cc6910d6512462478491006940de36282a3061e0c0281ac19f04ea07ca357c67d0d5d) (ReplayFast.packedGroup 6 0x1e484950358d0a42323c7c05121051e2603c908687e301ec1f8409580ea0252048c0750121168634385a08f0f016c82341eb80b607aa0f9c05b03e507be02d81ee83db016c0f641f180b607c210bc079042d1de603c904a878701741e1411b80b2046a047c075011d023603a808c812701d4049459f8d0e167a2d3c6870b4d168e34385a28b4b1a1c2d244b78d1212da35fc6850d7d04ee03b813a827f01dc09f475f80b640d23a2c7030dc51d0613f9152813f1d143a08fb51fc23d440aa8fcd00de371c6e1872f013e3ae23a1d07d0415027e06a8dc500b2046c0b8901f013e086410d92511f11027e0ca825b04161e244288743013e1d3e221878e8e5f07e40aa819500de096c0658123028600ec899872b0e5a1cbc4278851107e1c3c3af87790f0e1d3c3b88015246e04cc89090c5041603e40c4857109120bfc34b821f0a1e1ca23c7c4c520351d063a28741222e3d146d88f9f1f9238c4037815f04ce0bf40ca82110f1e205c3b38145246e472c7518219044249447bc511784ba48e479d8e171e8207e4036821d032a082c88b91a8a4730974037815f247249346d18e2b03f200e41a081452486446474e8219044e3dc4928c05101aa016408d80ab098a12ec263810120ce12d40e380350aee0dea8a0d14100c549360af806f04ba016417e819523c6084408d878902e221443a1809f24a649349285253828a49467258443098a3912927c063006e03ea926c21d239548e6037825d1f3648e4712524b80e2389474a821d0196052410691750261435602c90d48e831d143a08f451f3e3f24037815f05fa099c0ca82110f121e3c42888170e861d9c04f92371d46035402c811b02e23fac22184c51fc948de03780cb028604c23a0c745246e3d047cd806f02be07e41a092430e823a72924c58100691d0606a804b0682097402c811b014a1d0401f9247a1663f3a922c41d08f1490e0918143228244ca3a0c075098a13047e88fd50886027c86187410432213c048872b00ce0f341e48fd3083a3f3a91fc72f107e1e6414647938f4620e43c952378e8a48fc91b92411cea48b606a922ca48307e412e812322661cbc41f8799233948de12e9236a47f01c412e80591e76057c17e834124623a5406a811b014a05c47df923f10a21e243b2523f8e86027c919c443098a3ee2918c123028648763b08186a3c7031c06a917f239b05140a18df0a39701c417e82110f1e205c39f917f000602028d4c25d06820a228bfc07102be0bf49188130a25f156c7df476180e21dcc3b7883310a21e343b091e2a22f445c3c447c7a46a0a223acc15f057645fa3a2c7c70eb23ed47f08f511f9a3c34066815d032a01bc0fc825b0e891d4e066815d0e56213c3a991be8e8b48cc12d80750432086c7c4804d011a025406083f3203a1df480f91cb107e1d1404f8437097a406a882c0330062071c84881028efb487421c855b0e82213c3f9846c8eb31f1c3be8f9f1f363cec778807105fa057c06687590262050c74a91cd009601c412e8211041a063c0c98219037e3d9a3b2c07100ea08441068193043244bc7b3475985fa01c412e876510661e34108820d031e064c10c91051ecd1d5e090815f05fa01c412e917f0ea61d643ab884f106620fc395923f0f1a1efc1068287235148fe038911b102e1e3c9028210a47b04848bf477d84ce1df415d8edd1df63bdc91bc06f03f20bf40ca82110f1221443cb919ca45b012c07d477d8efa3d1476e816323411df6133806f02be48b417e819504221e2c3c4883f10a21df43de90c523520d6c91ac33f05e148b60af92371f911f1e91a87c7245a3e7c7cd8f3b1c4a0974038923985fa00e410e820d0f1e205c39f8145010148b615d922d1db91f1e91a87c7246a01bc0af92391f3e3e6c7788e2504ba0bf4066821d2476083291cc15f00de099c91c8fc91df60bf40ca80cd042248ee884878aa473099c037923905fa0654108878b107e1df40fc90c4a473057c91bd1a11ded48d67da8fe11ea23f3471f825b00de06540fc821d246744d410547c79e763d1470b8f4104ce07e4036821d0f8d48c68ba8210a45f124c2805175a2ea1d92916c06f04ce0aec77d8ef71c0207e417e8195043a44d4108522ba2361f0e40b87c286b707e47ee435386b61b541a947eb8f8a1faa914c84f0ebd489e036822700860202912c0c9023a0432911c0bf0531488603b816d242d487e0cb81c48e8f027c3a38833102a14d28a5d14b0421487621c809ea4371d1c04f52198186112c05e52178186113405e521594820212909ca61062a29ca908c273053146ee04f8745107e1d5c8dd810ca41f01c488547d9813e1d1441f87d923a148363ea872aa41701cc38f91d8a4130fcc23c5177a2ee0632903c36507c148160028062a20f441c04f520384c24312900c0c323f947fe3eb87e590a21f928fec07904da02f28fdc09f0e82213c3958067000a07228fcc09f0e821d14427883f0e561f648fbc06523eb001c1d951f385ba0cf28f8c05b04de02f28f7c3d108d147b605491eb81760a5a8f4c2bb0f01479e15d910aa3cb0fcc23551e38422003c09851e1813e1d1441f87d9223d477e15b833ca3bb00e40424749813e1d2440b88350c79476e89f878aa36f10f48db51d9886a0d948ebc3cd0769475622185af236d473e8e7809ea3a71fcc23551d1879a)) (q (ReplayFast.packedGroup 6 0x1af417b82fb056e0cfc8bc51a19ece485401d80cb1f56055403892251de2130435e84c51f7e48648d08fb8a1ef00ec0aa80650e621dcc87b82f0a44b00ec0658fab02aa1af48ed92198e9a1db407c8189093a155c2705215809a3eac6cd8143059e3a5242fd11310ad1ade8819086859f217c3c780fb0b2e036c33d82cf0d6e0bda905c33f066546fe12c8e25043a05148da815500e23a5492580cb0082020439d87370e7a1d44914877301f203dc099818909061424825879d1042201c29584e88e87027c3a18e25043a051401c80810e763eac89f91bf00c6481e74a812123163bc23a1c7431f5548160aa8143007645023a1d1bf1d2a462c3a18ef0a3bb16740e051dba206215a3a1c12100961d0c10c821b1ece1d4c0318069007e3edc8eb8fbd0182107404851d787aa0f347e08fb923ab12d4848c59d1fc30dac1d247c78096041407d808d012a00bc0609091038d1d0e12c815502423f8415b80710f8e018c00292350e851f1e12c815502423f8415b87330f361f1a8e5d18f041547260c9803d0416476c03151bf82aa36746cc825900e2050c09180cb0076018c395872d0e621ccc914882121961dcc3cd813301f2062424185090a5613a44038853043e0a2a8ddc465031146de3158250a36b010c0c99173810245cc105515fa2be082a8d6c0710436064c3a151a1888620828c1c259032644d689a820aa2330dc41b7867aa1030134124842501213f8688d9087231e41cc105873124091e5e03190cf210d1aee35d82f28eaf09fc377833a86b71c0c35185410df10b568d18062813f027c3ab879705aa3d147e48e311fc206541758ea304c60bf415b815f04221e343e0831f067e1e2c8a181db06b607dc7bc82fb0d3e01443c7908105d90bae0a482ea85ab1e5c3ab809f23063f3416a8fcaa11b216440f855e85ab38ac1a08f41028a46847b88da304b60adc0fc803910aa423488c8ef71d3a086416a82c901aa014408084af20ce19ec2ba81c6a343096c0fa8043044e44628cec77f20e6044a8cdc0d52359460e3ab819504b61e5c04f82b72306385c10e820b0f1607e48a19202a307065412d91830f16450c0fc81daa307084410582fd043a38fa3cbc757013e0adc3cb8fe11e8a3f2413182fd032a08443c5878d2226450c87c81db03ee3de402690831d461ef48408efa8f7b048484347978eae027c3cb8f411f9a01bc0af8341211a3a7415b88551dee012c7e6834103f2368c12d80751f9613047ea918303b6063c0c88f710f7a3f4422190c3043220e28c1d0c921de456c3ca843923523f4c10c917f818202328acc6bd0c0d44162628fd08f2f1d5c12d809f056e01c40ca87971b86371c7a881f910aa055439792031e1a3ae43bd90c9221e456c105821b1f12012c6e280750982407c221901b1fe61ef606a805905aa0b2408084af0cf6419c1bb80348f2f07e40ca825b056e480c3bd910f0422082c17e821b1e6a490442a8e751dba035402680fa8ecb48ec10842eb8196445a171c2e30ce60baa3abc09f056e3cec7da8f9b1f3e0bf4131815f0eae3894925821d041a1e2c88791130f2e48f477880d5235a3d9c0fe828a8eaf3cec7da815f1f36098c17e8f9f013e0adc03a87571de201641a0831f22b21ef474a910f00960354108820d031e064c10c80351ece1d9404a80c1220945a602d91baa2b30554918474384b21d0a882c01f220944660369118a2ab01b490a46ed8d821bb28a7c269229d41c602e90708e3b01c438e513180e646da896c25b23a9447621e920aa1ff055c87f511784c645fa104c071041143ce21c919aa18b09748ce50b180e6481a853c447239141fe21f911ca08b1b04898486380da460a19bc6c1066d217e028907e90bb055c912485b80ba486242bc157237d21560ab91a090a310dc8eb484f80da4772423c261225920fe3629154907301440df48378d8242c241ac6c1214d13b636184ec89d31b0c274458f8cfe163a2c8c67f0b2104c60378130810b01b4042420f80e2083a105c071041504ce0378132826f01bc09b408180da02021eec07307b904d6037813487b701cc1ed43df80e60f7a041c06d01050ace34182b285631a0c15842b58d060ad2253c681094d12ae34084aa89531a0425444a58d021292157c683055d0846038821087c301cc1f046e98d821ba2180c6c5060113be36184ee89d71b0c27548338d864112183c6c5060d0c16362830486071b1418146b58cfa1ad2251c68109451bae36086ea841b01c410645938cfe164a2c5c67f0b15163633f858c8f5b211c3d64825908e2092417c85710a91fb642b87ec8e2f20fc38b4751907e1d42410c84f23691c3e427870e8fc7213c41747cf909e1f8a3e6c7cf0f991ee63e787b88f4f1f3c3d3476b8f9e1daa40fc821103d2036410880c9007208440147f190421fc23b4c8210ed120b641c882c8fdf20e43f747e190721f82413c839104d199643186648f8b1f1441b48198f8a20623fcc7c50ff1205e40b88348eef205c3bb4815906620523b9c8330ee51c4e42887128fa321443e8477590a21dd2366c85f0d99216642e86cc90ab2154366483b90b61b3238dc8590d99199641d8664802b1c6c00a47178e2e0052389c71300291c3e3878014a1270bf40af8263063d42360aa9242a10f0334879508382aa48da83ec05b22d1412e3419158a08f) (ReplayFast.packedGroup 6 0x3d0470b8195043a082c3c5913f090a39d48c58edd03f200e40908062890b053402084848453359471582290246048474e918b1ded08a601c81451b4236940fc8155061a4504031872b0e5a1cc4914873921961dcc0408083031208a428886cd0f7235a474e918b1dee033442a9037026135a6065908301ee359e15083009acb096c0ca8d650e8700e43a14d6583f235a46b2872f1be2462c70081211b16387c0288d67059e07e470080cd1b4600fc7218d691aca1cbc6f881211b16387c0288d671c9a1d4c03483d5079e392472284b508960dac83b8101074a12e406c85990cf5368e09087c700c535f619f923c8e870514242c21d22e5087e79d87431f35025604f830d00ea02547cf8f451f920654130806f02aa1aec10f8fe9018212140fb81fb1ef23fb46d18d7d1df601640b7918b1d46032c0a1924d05fe211c4108433017a09fc7f78447088a3fac2688fe49b47013401f8fe3083a16741d18d87806607126bec155019a1aec7bc804d1b620c341678ea30286493417f90f1108f1d343b680f7030e0abc3cf87c90685121606086bb02aa01bc130819500ea0c3442380630e561cb491490ef2292208486592032242084421982a30d2e35f477d82c300b205bc8c587ab017a3a8c404827f0196050c07c8fef0e1e04cc24284470a1213a26bec0cd05a9211e0608261032a00dc01f8fe3083a024410c820b108e1e2c88785a9227e438c82b806907623f9235dc12302423a8c8c58efa843f055403a86bb1df60b340b7918b1d46050c10f81f703f63de47f6804d1afa43da10fc03b02aa01bc130920500c60cfc395821f014e495235dc261032a033435d81f703f63de47f6804d1afa469401f8fe30b3a070410c915e9afb36c41e883cd1fc63f942ce86bd0c0a3f842e384ad20ce071235dc0cd22f20adc878872b00d20f548b18fec8abb1674124c6bd0c11087e13080630e56495441080b324cd025604f80951f36368c7a0825b03f2157474e804b23163bdc0ae80cd0242215415b8d7d1fa6030410f8d871ee237447eb86bb049202326e8d18b1dee07e48d1804b00d2467c1e78fcf235e3f426c3c1211b03468c8d54d7da3163bdc7a0815d009601bc6be843708723f4425e8fd49afb048441090ff0e563dc40318069007e0f541e68fcf1fae47547e8455d9e8201bc12d830d019600ec0aa8143024644cc395872d0e6248a441090cb0ee6420c09980f701f2062415083010906142429587b7101a13a204ad26903f20252124c249048e1b8a10fc0c1083e023a04ac095018249a404f821f24e639d4025918b1dba04840ab8d7c843f0254934809f0aba087a6bed26b0b3703040ca825900e2082c3c5910f227e444c87180630866000c01f8479083a215c78a455d8096030489a434b807e018a10fc1550182065412c807100ea087c09181211cbe01640b784c1098a3b2c7608443039216cc3a08ece843f361c02680c1242a086404884212469025693481f90129062e1a586e2812b49b49348195013e02546be8d811eb6062c73a918b1dba04846c59271240e3cd47af8219107207040ce859b0c35062e05280a7032a0964186812322661cac39890ef229249543b981db2242082c108833f0d2e087c15183030f6a44ec3d68853058615740a78157031502569369269012a027a3e3d1db0e5502560ca8dd12316025409092311dca485410c87c6812b37446c59215012a3b327c9c36b0741025610c918b0096055405280a704b201c404a83f30efa1f1c7728f9310aa0adc19e86e50dee497c7ca4ecda42a08646c587c71f2137460aa825900e2374476681230242397c2628ec1086e0f348fac8210e961cac3ef91f49d9b06546c39207043249c44ad804d0286025476686290c36160c2cb81c2a4e30294053825907aa01a48a3c72b228e1cca6e9c0cd10ad37466e88dd30e5e3b22936d26903f249a40ca809f24e249cc73a804b23163b740908d8b240e49b479a5273832a096409191331b161cac79a9149009a49ac1055271a4d2027c89a801b009601348638d8724df048c0908e5ea3eb47d4033526d8432024431492349b0f362c6c381431d0d49ae10c808ca4d31d0c79d52678872499c0b98feaa4cf10cc21d80bd04fe3fba932c82121c1474e41091d2a4c709fc32752618ac611f28c8c10f232204ca92fc43b22b6205c31d51478f36451c92a5241a4820cca92ec6f70669496e01281bea4b30864048525780c600e471c5255832a43bc929c1db056e0cca928c6f7067946fe86491bea26b065412c808d043244d2926c13122ea0842925c0f7249a03e26c5c259043647226c3c19504b201c4925821b1d0e361c6c580cb226600ec395872d21de452438790cb03b64484108857101ee03e434b82ff249b412c24286650f39492e0ca82592392082c743878b227e44ca921c6f70671490613f86f8a47b0adc178523b86c20ed291cc6a30df148de0ae80cd021d093e22c80bc8497093c36f824aa46b06fc0ce861aa463096410d9134a44b09fc3778338a43318a43715215832a481e12c9134a37f110c8ad5179a406434c843485f819605740874743813e1d0c7d5885f0246481a42fcfab22f238948df821d028a00e48c580811de21cec066885ea2f308047e081fd04b245e235dc34b0d7546862ce83a4a2f33eac7b3921523423a548c58ef1019a))) (q (q (ReplayFast.packedGroup 6 0x119423e8f90848b0bf43be4243a2da3e0c6c481431d0e0354025808d011e03f412282430a4a1b8c1a8829904e6186217fd16d1dc906760c3833f053502460aa80d304c206540388091024e084417e8e3f0072018c395872d0e62208439c877308660514041818907e6155c231847b2039049e13080710f16443c89f914321c6018c0349121086600fc01c83b10b52390c82a8e448123025406981271ba609846cd8dc71b8614dc083828109123ae4025809112fe0bfc7c48839033a15c6314861a85ff09840ca91ab0e5643bc8a492032242084434b82ff058642941a1448984c2065403880cb0076050c031924d0e561cb439882ff245243bc38790cb0ee604cc90191210ae2062424486971c62492a29bc33f1b3a14dc1a58e3e8a6f09840ca82fd0a6e478c10891cd0f1644fc9274d9d867e09846e992051b3a3ae26e9c261032a01c417e82110f16443c8b6913f2286438c8d5806300d24484219803f076216a47c590551f19049e1308195024e3c3417e82110f1644fc8d580631dca00e4712412784c2049c3c082bb1fe60adc178833f04c206546e98f0d05fa08443c5913f23560d2c7728e25a2da38026e9c33f04c21e0415d92051d720d2c71f8d9da17a366e10c823f23923e226ccd10321c11d862ba859e8e9b05bc1388349059a0cca38ed1c304150eb6130819500e244a48a19252841f086410542078f16444c088412984e60a5a093c15f02ba3c32069c0951b323cec6ce8f9b024e389401c820f04e205140aa83ad025209947e182990152030c7de871d00ca218c395872d0e62089410392290e721dcc098813501060624069850b0ab6413a38ec3d507a20f347e08fb71f720dac175c5c3078504a604a8f3b1f36049c712820f075a05540a28271007201bc6d18f67025202940618fbd05d60194395872d0e62208439c87730106118c0c442eb80720f541e883cd1f823edc7dc80550b3a0dac17583a30e6e0fcc0414129812a04a410743ad86923eaa1c0c0c308f10bae0378821087610e47e192431f7d083e0938e2500723e6c79d80951f6a098c17e815f0702368c10787611ece1cdc39580810106019410c83f305d63a541d68fbd01861df40c4833f0aae0a4c05d8476875b01441e891d71f6d0bae107874d01960bac07c818f070606fc02a8fb687033cec09381451c490b5638286fa824f025405f8127025309c48c38faa824f049c7cd8f3b1f6a0e0479d8f9b1f6a098c09382fd0efa0cfc0aa87610312083c3958095017e01bc032812923263d9a094c5570326084488790e30866119423e8fbc824f025405f8fab1b66025405f8f3b02863a54025808d048a090c10c808f02aa049c8b68f6703fe3f0401e8f9b032601d40378fb504c60bf4104878b221e44fc871806508660b541d680c7019a04a47788059017a03f44e181710a4a13fa1d6c4331f361c741af83ad1f720f0c2e1861885ab10cc6cd82731f8610ec2238fbd1f7e158423e4127812a02fc03a8f3b1f36049c29b8fb504e20b5401e916d1ecd0b560aa806f00c61cac398913f22061dcc0c482d51ba63bc23a0c17306650b5602c816f017a10cc89482651f861d0416a912f1f7938c62838821239214ac111904e967b14943714537841e1cac03183818006001488b420f85fa098c91491491ba2003c108412782aa02fc037814322da3a547b3804b032600f4046808f00c6086412182450e561cb48e49103229220443ba8257013a098c132820f03723ed47e1812b024e1c3c1c08b3d02e605bc7df8ef10f7a43d46cd86e50dde14dc371855b083e3ef259ecd9b244a0ce437186e50dee107c7df91c51f790e0612282431b360d3437185250a3e108c59e83811f6d374617e815f026136f613882411b1536ce1a48271053136c60ce8575038936be1388173242d00560c487730029362e32788478af6186a3bec15524391d4e1b083b2813f18ac1294095812a027c7ee474182de01643a04743856e480a397c18901061aee39c876e813f025404f8fca8b3744641d2434b807205148a0422988b608a216ac27f20c50b3e2ba861a843f1d4439d409f812a3d2c10f819504b61d0c04a8f4b012a38e40aa8071043e096c04a809f03f20b3c09181211d5a3c140b780d50236130415b84c5201e480c8df9004859f0b3c16a81f91e0a05bc2cd80a7018240341a58069079a1314802459b83f2012c89a44858aae11f216ac2cf009607e46c58f8305aa029c05280c1201a49c4808834b00c601a401f83cd1ff64754802434b84b6451a16ac1f9020e0b3c025815505aa166c10c8091083a1d4c1a58ffa85ab07e40aa807104b6403490a821901220fcc3a9877d00d2403c1e684bd20090b3e6dd8dbd0e5e3ab2114c6f724c5025604f809504523e7c7a28fc91b6238c41308155028a368c7bc86bb00721214751918b00a23bec06682d503f60b3c7f6448584c206540a280390d76368c0aa806f1b6636bc18680cb090a49340fd82ff1fda211c881870f1042374442b8e4d1df5397e39687310e721dcc04181870a164142726c43306be1aec6d890f7218e0eb407080df20e23f926e8c2b7059a043477d4da3844246d26b4c5970cf5359601c9172890b05240658039032a01bc13080630e561cb487791490e1e432c90191210416084434b857104420bfc9254229812a027c10f825b0452) (ReplayFast.packedGroup 6 0x90e0aa8245001e064c1758f6722da090a1a5c7df07650bae038826321cd0916038826305fa452a11fd16d1ee1081e86681dc833b09c4098c3490911040e88c83a081a7112c1e14093a2ba0842048c0d3012a02440498fcb04e23d041a4813103ee07ec7b88fd722e212247158fd302063a7402881450e863f3c2ce81c50066052625a83a48207067409881f71ee207ec7eb834904e245c471584891fa63d040a487431f9e1674065810300de057484381d1040e08640e04131861a3d046d08da5050204c474e918b1dee0574066823f1c5600e4031872b0e5a48a439c81450102020c09986251cbd08fe74e918b1dee03340ae834904e245c46c08f7082633d04098819d8e9a3bda098c03b00c61cac881885e812702447a08fcd02be034c133806f012a024c0fb81fb1ee23f5c8b68e2b026205140ce875923363bda0cec0390eaa41cc39c87312436020c032843307e611841c08fd282633dc48b68e2b1e82057c133806f1d3a032c0a481030eb23bdc0ce80c31fa6081c09881890ab613047ea42078072218c0408465148106767a08f7122da38ac74e814900de081c10c819d02630524065803900de1dc43b7876d227e1d4439c90ed1042019407b80f9010604c40998465209614243128383080a1fc43d242078072218c04087370e7a20843b9843308ca06242428fd2820700e43aa90730e72432c3988081010603e40328219070607042ce8fce81273d047e6815f04ce47a477b81031c5600e4031872b0e5a43bc39c81450102020c10c862501263a7410382b7045a076c7b8818f1071081e06a811b016e02948de834a8127018c39690cb0e5648a4133815f0502032c90280f702620c3c116809282073f341338f4102be47a477b80bf0206081c4bf897d061e08b48c98f70845b06448d590cd03b5081e05f833f228200dc01e803f1ee23f3c11f82448207050c9168e9c8127412c3c9822c8123034c04a819504c2024413880930206385c01c82eb03ee07ec79a8f5f1e960d24244820700ca1cac8a4855c8913030c14c42eb8072018c3958f4b032a09848a4820b043209c41a490dd24a9040e0498271020607dc79a8f4b069245c2081c0931e9602fc138834922e23cd41388261232a4722049c15504c206540388093020607dc0fd84891c723e0c80880391b3602a4061900d028a1d0c6b28ffb043201542ce81c300660bac56983f307450bae21d843720260bac8024d9b84e205148e18d64891312241a4827100e2456c6c4d18f0abb157410544899b66030c054834904e212240a28d650abb086414a446588ca1184397448984e2387c7248295087610e47278e4b0dee36f2081c0930205049e21c88208207065413081270416040c108830d0d8a495c39887730e5a1ce41408e3900720d2c11281450312020c2888dbb20a1040e0ca8261024e082c10c827106921d3414980a524aa0ccc39582b700c645e401c8e00812709c404981f724460d248b68f8281270984049872b032a4524105821904221b14081855d1d5a36ec244455d817e42f2231c05902de02f2081c0930e5609840ca91490416086405f827106920a4a049c0bf04e246ac911834922d63e0a048c0911ea20564048809501a6024c70b80391ea209840ca807108c607dc0fd8f351ebe3d2c08180a70152030c7ad820700ca1cac39891490f7620843b9820b087610dc10c8f611eae170c32782950dca0cfc0c38323029a0aec73a919b1db9081e7ad83d10aba3d52081c46303f63d7c0fb8f351c2e00e41308195040e0194395872d0e6245243e88773041608640ce814d00fe39d40288839038200bc2c2859d02063d5424e838e840f118c0fb8f351b120144130819523363b7415d82070416086441c802f01f5362670b803904c206540388e75029a359410c819d0ede1db439c8821010610cc1f9846108f23d6a231ce17007209840ca812723d2018c108820b1dba1cac11090ef1e6a480c1879141029a466c73a40939ea205647a8809303ee45b479a40939e9609848f480931db909168409234812702fc6bf826100e245b479a91c9235608643958093104209142318f5b0842107c14d877d869e1b8a231c43708723d5c2688f5c85ff1a8c38185410df902460698095012202fc061815505fe38fc80e81450e8640640ca82611aca08646d18f8908c607ec8ee90208e8700e41e884030a6f01948c0808288c73fcc01c834b00c60cfc39590ef0e860bc217fc15504c2065403882fd04221e2c3c6910f024e44fc88990f90ee6438c0fb87590486374400180cb00ca0bfc231919b23763c92231d1bb1f210bfe8dd8ec8848747343be81451c0102460aa80d3012207ec0fb8261032a01c404a824305fe3e248108e3f007205146b282190382167480c819d0ee21dbc3b6913f0e722084032808308660f441f9847920390bfe04a80d3012207dc1218261032a01c417e82110f161e34887918f227e444c87c877321c61cfc3ac843305fe14dc3be8dd1000601948cd84628efb466c0a28e1e8a6f10cc7008039028a062403280830aae11941f984771e490bfe8e68dd10006032c0328df1010606241f984670aae11dc7644243848645b47c4424586a20a6a121c261032a01c417e82110f161e34887913f222643e43b990e30eb20bfc1218dd100060194122833f2326118e21981890aae)) (q (ReplayFast.packedGroup 6 0x5340a18e189c3f387c38d4feb9d9a128a7f4c6e106b93f9633e86af1086208c41786590b1939be42686ae9c2339bc0a68e109fc7050c0a28dea9fbb09d40cf81ec9faf467c7ead0cf02193f4e1378fcc96532cfc599838516513f460d281a70cf53f3e038825922b53f360cb81ec9f9710f41b283bb23fe0f82387c1910e1d3f26220911e9f8716cc1dc4fc180e610fc4104fbf84023ec27dec26702ce44a27dcc16b02753ede13682969f6b112c23c4f9f84da08bc7cdc199042d3e562f785e919e9218643088409f230fdc1fa8dec9f1b459c81d446588ca0eca7c5c61d0c520fc27c4c437079a3e0e42f83b89ee312f41bb86f90b9a0f0a7b3c03907ee020a7b0c05102013d7e2eb81f29ebb01e413b80bc9eb715947aac6290c2d3d468298df09e9709ec0f54f45819203346ef4f4180aa16740e24f3b80aa00d279ac333066a09fc2a08f298e061be2793c2590326086c10543a988a20ea278ece63097a397240ec1572222044240dc16b04ee0cca1e3c50f0abe206c40e87fd108a12ac25283c70caa1aba14dc4d907410a5614d80a705293c366108f05960e17dc60c4efb8e121b8a77bc68d0d65041606b813a81ff041400d80fe9de309e43c44ee5818211ea1d4c37307850e7e1cf801f07513b7602784171d9f0db41d04ecd9006216275cc7fd1046162c32f84a29d3b123425b4e9586260c12727c51f0d1a15d41f584fb1c9e1852743c397096d39d635584d69cbf1aac1734e4f8c6614a43744e4d853e0c54161436f8cea16842cf805506de0e82725c3970b4939261f5820e9c8b1ed484a912a9c8714a427e4e3f8ffe1ed2718c5750c2938ae28f83eb09f5389603780731b3a120c4058e1f8ffe129270bc68d213d374e13b83389ba315e42bb80349b8f195c84f4dc5891a13ea6e1c49309f936762848d9c9b7b03cc0a84dbb8d9a194484f4da585420c1a6d1d167213d3686422909e9b3b120c2774d9b8d461bfa6c5c7dd224e4324894800b03b9362603984411041360600d81be9aff147c28046bb830e1aec0404d65809e023a520c051038925f61b283cf10c70ed442fd20d00cd20e683f907502251e360a68080863f09741a0831e8eb31a1c0e2474f807e08041e980668e7f15ec30a404587f601148aa471d807e0f241da8465a41a0192230c547064b124c27d432182d2037409d42cf8c6210ba121c0810d76062211fc16305760432107c4930a3614f427d41358c4e0b3a098c13b027a039427d40958436460a048c095012204c47cd812302423f2c74e8ef7026a07dc8cd8f70826b13047ea918b1f9a099c7a0815500de083c7158039028a04d47e980c3098a3f442218ad310420fcc39b808104320a5c05d8478826b13047ea8439026a473a107c0d509823f548c58fcd04ce3d040aa806f098a3f4422188210e56083c033803d047d083e02583c9248d04d61e691048263090c130819500e2024404a8131024604847a58e751dba462c2608f511eba05641908f5b026a02dc2628f5708861e3209ac4c11eba09840ca8071098a3d5c221915b2192463c107813486433d2c0918e7502423b748c58f5102b213047ae8261032a01c421c855b22b6486c864918f102a082c10c84651ec209cc09a80a5052d04d606a8d7f02360adc35584bb240607dc39f8f348263090c130819500e2024404a8461064a030c09a8271064204c48c5900f098a056c80284430e390c86260813184e204840988f04826b02540488243064a1184130819500e205543ac8135016e05d4190901f0e9e1e368ad918f0416086439ec0c3052d0c861928461026a05d40aa8261032a0bf412282110f1a1f0426284c706421cf4223844320591cf6815844520650c86061873d0dca1bf419085690f2705fc0c28a7c8e7b02e405b8d8b0c560a5a09ac15504c20654038873d01aa046c15b86ab026a09148ad8dc52192463c25d9203041607dc10c8f890e7f419c41c4135886604d43a7901e826b09840ca82fd026a084239ec155018609840ca873d05fa09141088433231e1cfc0908f27088e110c7948f1d04e6216c03a84791c020fcc01c814501051d6604a809104860c94061855d889a49821c0c58324910c96192846104c201c42ae83812316403c806815b0872131441090050fe60f34879438184e209840ca807102aa0484782838122b60d246c4455d89820c941388261032a01c40aa855d22b6463c105821902423c141a48294864b1184130819500e2055419280b7014a1d640b88793203a407c21c871da2b6463c38e4793832a091426287930872110c8144793a06210dc815475988c20c940aa81950e7a1d640ba478b8b9a174c33d432582aa0984038879301aa046c15b84c1064a407480f84390ab6208426287f320360f34237432584c2065417e8245042210cc09ac78b0f1a450c3e081e321260c942d486e502fe416409a479382aa065439e82450f2604841c04793832a1cf40aa8759848a15760908f25086e157239ec1211e19157625e8f1c88c349bc2ae874d032a048c93784c1098a11822aec1231d5911960b386e70a7104d6130819505fa057c12282110f161e348a190f90f82078c09a83250a6218d481944619d723b2c760815f088609121c0cf2508723c9a121c091012a3cec09181211f563a54778918b09823ed47df923304850bae1bb83750cf5) (q (ReplayFast.packedGroup 6 0x78a4a0c16302250f8e28f83e308c124260ae80cd028604748c8479184161e443e2863891df242431c480d873a01442d243f98d1e0d6c1fc864119490fe6347894715b20bfc1ad827f0d1e251c4aa869112820cc44a88647017a23bc69d8943061a150438186570caa194433e812b06061ed43db87b90ffe203436684ef19b2136469783f9128a346a66cc68f0caa14842918d2f07f2346a4a3c64106b52516239856a87f30fe425148ef85fe0c342a086570a36370c09283030f6a20942a0835b0d1e1a444778947128923be17f851b0a82370c0b587030d160cfc4778f3492870bfc18685410e061a3c34886570a0a136466c8dc3024a0c0c3da8825128623be2b5868b11de124c2a0835b041e3494714c64111f534961ad845505fe09fc347868b0ca60b6423184730c1a19ec343864119ee346c4768d4c99b33364284850d1575336669285171589251e4828940928b190466c494386b625063208c6091eb23d44a0896f01e22ada4a0c0ed01e627ca47ac9a714ae03bc5ff48b390de2234079887a914723d445180f1116523d607780ed11e924ee02d81ed005602f249cc8431046162a49bc6a10df124be245892d8d5619ea476c62111d924ae38590789217195432b90f0920b1a9419490bc91f7124c27d83a909ad23b61c285f50b15230e2ba81351de2185245ec3eb085d22de2d0859f00aa3b3a3f7c83b0fde102a454c5070a5a13a2394c07b00f2211a048c8a9122e02444478729116d1e8634187a091733e9c1e48fa88e530c2448588e512aa075445c87290c06228245cc07500f218bc128825311fe0a040d59165209522de03d8079116e04d430048b7915202b401581eb111e242c472895503aa3ec2454c88f0bce22a445b88a111ca25542f88958916f22a447289550be21a744ac48a9916e1a6c45448b78bce223c45088a992b223942fd8928914f1a6c450c7090d7d081e1038066912b19f42898da28123024448b4729815e02b403d80790cde1a6c34c91168447089c71440918122088c4ac422b8366164a111c4db1186223c0148019044603f48439020844b00ac0f542238e12223c05680ab201e40cc37087288123242c7f6888f11da024446189050cfa02b403a8079005601dc286812b05461b1479e8e0f1dae089436687b906060aec0f58f36812323b411188c30cfa1b1403d8079012224e428b8135128e188c36687a7114e23ea048c8ed111e08ac461807b00ea01e403b8091026a139c49d892b0c4601fc28c8e0f025624dc47784ff20322502048c8ed111e08ac461851709ce024436f89330e16223c05680ab00ea01dc03f8e0f025625144778729867a0d5a048c07b00f201dc30d86750a020242273c07b00f204d403a802d003218a486e422b91da088c44788950a46146c28286dd05461a4433e86c5012201ec03c822b116e22e4241861b0ada1ca2048c2a30d8a1a4433e80ad00f601d403c802b00ee186c2b6857b03e60244450862500fe1ca470784e712892286450892b0e52120c49648958a0a1b7415186910cfa1b1403d80791272225428f8943090604d430d89470ada188c3944895911e22ec497807f127201ec03a802d003201e409a8947074e0e2471a487f9006128a111c8ed10fe22a444a8222914f06dc825422b80f601e41154895912a19f4362807b00f222e42839039108620bc115c623026a22f2111c88f11521a4433e86c500ea01e445b850f114e427c421879f105e412c11582231c5121fe7c6818110fd3e367c688eca22f193c30e4f8d8cfa144c36291170c463e3288bc07b00f204d44a751058c661baa87bc07b00f204d287ace6d028a37a2879c8430f3e44aa86ec3a5085d3f8e1588e518f4e213484f4e0d80ea01e4128824b0c5e418a3d1c8270f45252e14f80ed056124c614f82b09213205c8ad4907828a378219bc67d06320cda3d0c7a12095223e44782f6920b22544a24901908623de3cf904a91df01ec03b853f09fd22c670681451c1a01d403c81431bc9228603d80790c4624c2447c4db111d225603d80770a3a4372447c87d112a240443f88a911de241415082b10a2e1e9440184a500f6120c483820f0302242243ec8a1116221f4079888e916303bc07688f6914321cc45380f1116d225644a88a1113f21cc03088b0912b225444f88cc921f120c252489f910a018448748958052006407d80ad005607ac7f6807500ee227c44a81211ca205146ee4895854601dc43e8895056204ac3ce8e511cd244ec15d8302913f403c014801901f6146c44f9033015a02ac19e8fe31295227e05680ab030240cc19e889f1fc70c647f150f1894a439e15890e18f4e201286ec48d0a01433600c802b037d432e01c8062a17b1c1437e50a58532092a84bc5bb0cf5421e0958944a1070c2403a801900f200ac83d875904a539ae41d88270b15383603a807900ee38340a68e6a92fb10f44be50818ae619ea831c01900560712827c7270d5d24c609a8930a06701ec03b84930a92140a818c6c5105d40b62fb88e49fc701d403b8e119fc6384280fc691203d40ae84b8866a053090414b42c38e4e0b0a737c7a71cdd408603a80771c1e0534736501f8586427c393c7271099407623e842ca0370a8483450198a520c6482250138a5a13aa807c07b00ee48ba7f7c03900ca213e8c0884e9fdb00a4055811a9c33) (ReplayFast.packedGroup 6 0x33e73683c711b6110c4488ecb00b601641e788e70d7a42f47308e971ae635c40b28ebf1be6108c20b84251d920d947608ea500e6017e12d81f9079e46d4894805f224e033c1dd800f03ae442a75fcecb217a1af41f98e891d4a034475f8ec191661df61a8877c9d7f12c48324e898072016c74b8017004a07e412d919b22aa3a24742c2190b3a070a473c0b50146239a736c3cd11b722441e3805d11b63afc761855b00ba0f547638ead0d7a016472e843900b63a4c7608e6d0c12167474281f721fd3b06271805d1d5a016472e816508721d1c051805d002e01b40398def1d82105c0474ead80b60174749825b04ce3a8475b8349116539b605a805d00da01cc6f78f351d81236e1e390bd1d7e159c02e80b10146016401180171cba0484736808f0276236a736c05d00b239740b2805b1d2614a405883f3081a10747608def087e398c0988e729cc704847314891912246fc7b44891a37a009c00b91bf074210341e380b501463ab423e90e5041e3f6c44884e51cd946fe8de80b50146136423e51bda37a3afc75751bd879a017475f8eaa9cc7033473151bb8d5e1f2c15851b583f2096c8d7c82121b21cac0018062a34b06540e4512184c24482762c0b501463b128d1c1f7045946864309160a33b148c1d0519b84b606441139155010a0ec439d9193a286077278ec04322a90d3e1a784889dab39bc4984ed18c821bea765c027002e1a2434383a49d8b106c23c490f8c4e1822435c509121d0f1e4358e99078d3946728912a9d7f12d47b44e9989b23da2745c4790c5a182244ec6570561225e421879f126121ae43583c7878e225a435c86b00ba3a2c76183d507a2017402c8e5d1d8a04847638eab0d7a226c26c888d0a8214f444e889122c2142442187fd09553a2e02e886b1d8a39e62b190bc91b7017473991931bdd21ae05a80a3079a0f3c4358ed324c23b52435c3c710d642f41e483cd1cf23af244bc89700c2236a73cce7921ba3a2273cc05b1d2e07dc46d486b87920f344354e63828a3c72435c05b00b2009c00b84d923363b4474c8e631d7e0a6c8a38121081a3a2c8d5886b041e3b2c01e81910e5a3f6c1b28e79019a1c4a8cdc4d900b6016429e85631cc23a5c75e91471d123f6c73b915f019a1f1c8d55193828a21ba1e3c557078d16d63ed912720e644a4004810e8b6315cc2d041098c12181c2b985a481a302cc05186090c5e0a5a067c25b21c6456c81c8713219216d42d880cf01a2076c332810910821abc44d43c7878e2266011801701f5178e13391e8878f226405a80a3078e178c1e788e788fa3b4a469c79f0569178e44c80b50146017446945df8bc619bc2ef43c7913202d4051805d078e234e23e8ec2878f22641e490bd1d7a0f1c46988890c11234e02d8e970bce22241cb859d1d1207dc47388d30d6a144423f43c7879242f475e805b1d2e22248a38e8903ee0f1a8c8d00722f30f247fe5147804e005c8d048d5a282451a1e3c8e7078e235286ec59d21b93c76036803901061cec39b913f2226208403181d1021903e60a680f89c2b05340a18e149e27440c086489987a20f34444805d00b2226478e91c102423c4a78ec899079a016409181211e393a1e24585251d0d45ce34686e8a2e30fac30a516d8e3e0eea8b5c313214545761b283daa1b7057486d4fdb8162008c3d74903908623863cf82ae919f06d482548c7a1e61ad210fc1b70c46164a07cc083043e03e2444c8c7119e240c35e88890166028c02e805b079a3ea447082991fb5222646788889207233c46388991206222288bc013000a218a81ac699206908ae311822a919f226446786bd09b6008c00b810121cb016448c4109821604248724ff9879a0f447fc49258e561f541d948cf9142233a491c62f20f5228634f82ef1141233e46388cf12070f3402e805907aa01848ae8f22919f233c481491f8c5e1b8a467c12100b6016401180170d3a136c48f88f3020203c472a88f3119e005c01281d5124a445c49181c5036a07ec746516581e212aa38ec3610e39458e3d182aea02b047c44c48c780b2226426d88c71ed2246609081231cb1231e44c80b5123212fc26d80a308fa231a490d19d03c5231e35e88c712413da6011801702013c7e28f92189243017402c81211e3e2222463c6bd05de3da446388ce9233136c48c90bd2029246644c86bd1232048402e80591e5e3c841e781fb119d246602d80590046005c77a811f02023a62444c9211112061448c515f8242048c7304f1f9e3e0f3c79648c7918e21d402e8023002e235408080f11d860f3c769515d824221d27b4c017004a3da40e2911700b601640308903124a07540908ef2916702cc05182989147228c459514ba1c244aa7b4c05b229607fc0fd8f68a297016c7e281f71f2d451e02d8f9d03fa3d928a0c1f903ee3dca89ac1c9225f004c1dd511f83f221d288bc05d00b643c62b985e09fb701740fc8fdaa1bb005c01281c4a17b02d4051847ca10f1cc43ed83cd23ed41e630886130bb50c7e0ac831ea0db433c088503984b60722388c71103b940ce0c8902184d2077280cc7d30fcd403e83683c29fdb11641e14f8d8b963f3279ec27b23e53cd620b8ef186da0fc2767c6a50df5349612f912889ef13dc3d74cd98e4a07aa56cc4e5026d25560b3826b238d25460b2915a928b13e42b2494384c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1640e78099024605640ad8f2f1e323c4477a80d121ba0d141998eff1dd20adc0fc822c839f0f3c1e4856300b6016409182431ae2073c78c8eef1e36110c068888d1df23b6412d913300de42fa0e7c05900b6073c2068e071bf6381470080d1088601cc45f8dfc9ae3028c02c8027002e023c14d8dfe8487048c36d803b0ace155c02c805b029a1cbc0c4824307e61dc410c913f00c635c46b98e5303f207f47704e5387920164013801705363be244dc05f1b72391c44d8059019e009407483cd079e3cb435e915f1b72017c1e78059079a3cb47238ecb019e394c0eb8efc9ca736e402c805f079a016c88f8ef29c8f01641e483cd1e2d390629284b683a3074435a4db9a02a00926b7c5090906128a0e8c8430a12120c0e8490f8dd2410484f48d580821cba39bc73706ca1c3a42ec7230d691f1e27c87ae8e2f159c487471382ae436235dc2b71035108e0a686ba81a302d405980a30d7a1224068847d0c120a5c2b38687125507463fe84a2819f009407490e5019d073e05a80a3248907360138017084635ba067c05f079e0f3402e805b0f8e033c8c88fad202e46ac86e8f84819f00943e3805f079202d405980a300b6033c6dc8fa7235644cc7bf8fd9052e1224120847d0ace24aa067c02500761f1c03180cf039a437446a41cd9d8a3b2c05a80b30146122423c847d052e106449540cf80be0f3c05a80a3004e005c0e69011081a033a0e6c05f079e1f1c012805b1f62016478580c90076018c039843d06ca07343aa885d02ae1c5c0e89128839b0164785805b1f621c4c0e781cd02ae44323e3c7c7004a0164395910300be0f3478381571c6f032408747c7816a028c23e87310ee6009402c85570ac61f1c784815b0312050c4468ed69c5f059408747c78f8e0092711c0c910ad372e11380809af735ec1e883d3205d35ee81183d52049358e11e8d7290df0f4c6e5405f80be21ba3e3c0c90f8d017e02f80250162017401181431ac604ec7ac4d63804602c401283d10276358a6b7c4b10741358e0a1812300ba028c02d8059002e35ec70a8f391e923b6c7a9808f02ae108c20b84251eae3b0403984351e8622fe899825b217d21be012812310dd223605880230275017e02f815700b201740ad8e791e41017e05a80a300be11f238bd113019221740e78716848f4604899405f804a35bc02f8247117d1dbe06490d6895f159c446405f804a048c02f84af10dd017e012812300761dc489f876f0e7202d40518d6300be48240414d73802e496a6b8c0b301461df4149405f8dc21b6c36f805d0166016c71b8e232266017c7174d63816201740118d629adf155c0128123016201740118189048e358e09d8e14895f02c4011805d004a091c70a87af0a36053471b8d631d8a39041e98e470ac61af42574d6380ba358c487c5690dc5091e0a180b10146008c00b808f0a4610742098247121e083c3d7490f80ba35ec44642478146005c0468143024600ec058805d00b60164011823b048e04ec7ab8f331e7e3d4c79c8edb06c646ac064890f0e592b4e0a68082921f01c40ca87129137009c00b852123391cbe0a6872e81f3010407c488d8ad21b8c05a80a3084211e2257c6d10dba226c2b543c7856e044202fc77d091100961e3852900ba016c02f888d07a600947d48e93095e3eea012c05f078e0174012890f15a6056c6b788991d5535be2b4856700ba016444c8d6f1cba1b8c6b8830b1ade1df41a28ea111b63ada6b8c05d00b239740908ead1ade02cc058892b09123a840fc885523d20adc1998eb695a742f4487c88d07a60f4402f83c70a5201748038ec3095e40ba46dc2bb10a921d635384d6804b21d444683d1004a02d4051805d232218a423c4875911a0f4c02f805d00b2236c79181210166028c02e887503f207dc7f390291f1d236e35e890e913702d40518e8a9123089c042488d80be009402e88991d75121e2b9859e80bf017c1e4802500b2121c0908e5a890f3a64243488184b62b4a243c05f079a0f240128059024242f478b405f879e0f341e483c7004a02d4051805d00be22048c8847d0886121a440c3c7004a0f241e683cf00be110c05a80a3090e11f475e802507920f341e780b501460f1c221805f090e11f48138529095f12bc8ac448782ca155c26e84d91136223435a88430ffa129c2438483021e21ee29a88190eb912be02e80590d4e135c2578f6880bf01647818f1b0d7a226c35a88430f3e21ec8958880804b02d40518027002e236c01283a1096a017c1e683cf1da6033e14d847680bf005c013802511221af41d084ad078e14a402e805909ae1aac17b40258046005c85983f3078e236c22188910a5202c402d8e6d019e148c012816500be0f3c7698e9b081a10746fb8e63026239ea473c7e507b9017e44886bd078e236c73680cf004a059429184431d96016c0eb88e71ca6107420b8e971ae635c47528ec900e60d9402f4e5380b637cc6f18de7081a37c403981212369239e765844307e6148c01281650d7a075c473840d00da059422186090c0e16742d48e530242016c8da8e7d03fa21d2729c05b1d1e3a8c73f812120fe48348d548e79d123a920ebc0d11d81009629183f308863b2c05980591cc23b1420e85691bba1b8c0ad8025069e395a012c05900720f3c732805b1caa005c01281f904b6466c8aa8e851ca5) (ReplayFast.packedGroup 6 0x119c2af46b18cfa1ac2765cfb50e36195c76551bfa13e06ac77c51bd830a25d28cec1b11691159e3538566a3370a7c77f5191a3222abc2888acea32314642898d12a2af455c28885131551460628885131515457e28c8a28a2af343428c8ac89a2b455c68a851915a1455e28885131561451e8a38bf10a3229528a3c5110a26293a8a2c51d091a015402884b6a2671a0c417511f836e4202690cd210a0e143455a4d219a42144c55947238e461aba23fc47f22c121fe311882e905321fc41450d78a2e435a88bc5090a2a3422872c5090a2a2fba86ec8170fb942ce3d390b2a1af14242878ac0a17f01541d250bd87123ae2859c657055d42be0788f06a14f145c80a509d81de26ba840c1b1167d41fe87384aaa0d71a7c17782e4a0cb143c53550298ade1a3c8ab4bbd8d1e2ef2812c1b515d5408e360868d1f69408635590809fd71a047f54f8b9f1640ea80dc6990df13eee3478fba90b306dc3f8c29f055d102603f88590fe2102280ac0f31e0d33f68088cfd1546144455a4cfd8a26146467e50118a2a143c28b8aa69fcf01340474fd999661464546482b905220ac3d388031fb20aca7edc28104993c1e4858f069fb3198c2544fc3824a370a7ddc5e90d5d3ed63418da29d9b3b342554f8fa0d616327c5c29f12053dc62b98f698d4e19ea48ec3410dce24727afc44908f92d362fd85ef16993d660c1817f14053d5e77c909e9ea71f2c35a4f438bea2fa279fc5f51541275e4eb8a929e7b1a8c33d4f398f6a36863468da09e670c2476f4ea38e023a8a797c1090b4d3cb60b583389e5703a41584f25853e0aca791c68d0d651c1e34287070dc51ace07886b29e431a5418a86ea9e371c1437c4f198d4e179278bc0f31e153c56341901a9e230c4c8b090991acd3c3e40188289e1744ac3e591609e131a842f2414182d20502783d09f1d2f210c3cf87fd1d2d3c0e33184a49dff240c35a489d905e1c6c4219095113a1aba77ec5fd0ae63bf2243c5fd090d3bf634d85da9df703cc07889769df3234c4214ef5892e19ea779c675022e039a777c1171dd3125c0734ee781de1aca770c01f03893b7e3428efa9db73694850904a90c3218484f4897912e40ea76cc39b1d6b06f42d24eb19d4e3ad43738eb09daf1ed4765d09505613b1633e868118093b0e3378e989d7f1b04417884322c123ce00b88f29d7b210c3574ebb8d4e181a4ebc18113ad3ade757855b1d613ab60798eac915f005c4574ead89563a9687082b49d471a6437e4ea18306336a74cc57311f53a5e252866305613a4e360868d1b453a2e8b386b49d131a343488bc09d0b130c7b84e4f8c52393a122c15f0489017e2f4805e9a4b01b4692483982ca20e2397c45f0e5d2246021889091871b7c4614ad982c22b6245ec51f117924be344892e9cf711147e14e7981863ed23c6c0410f19082613182089cdb10f48584e6582ce429a731c26522891bc602a86f087b710d41ed440782da101a3e3c16d0f8d034605f80d095a7010456944e78a46139a730c16f1e79395613e8f5e9ca70c5441a4e258a123892700c7051c0138c63138e3089ef05b427b41cd8b7e0732723c70121391de613a87789c0f16cc3884e0580de01c46d24e03832e07aa700c3291d9d37fe13781f09bfb00bc00d81c49bf747e4000800d08c90b5635182d49b97065c0f74db9904235de00683b283bf445c0ef4d738aea189c2d04d719f16185a51fc1210bc5250e33c82e8917f433c032489b843646a2388d1170e2122360ca8942910315246e147758e061bf239bc5090a2e1454552472f879a35ea387c389070e2c9a27bc0e509ed1bc6117859d0dd306640e146b9891a13f22b4c16d0209159e33d9119095f15fc01a44258d1a42bc37443db86c60fd41ed42398b863fb211ac59d00aa070c304823504721ae438b86e3083211d2203c45309f215521d7c0dd218d091e314858107d21852116c22d048e28c40da8a3e848f06c40d98a56845b285c51581b71431075e35385da839f05bc19d41cd8cde19a433a872504de07b2068c231009e0232067c6210b15017e347856f12721aba013c511080d00962d99020802f0ebc0e780591b72033c02f802500b600ec1e483cd079e048c116801707e6009c06890bd1de63cb470186bd03ae2b4c1238efc81a30fcc02c805b0a3e3f6c0e68419081e3bbc78d8dff1db23c54068806d087a220477c41cd8a4a0fcc02d80591c8e3bcc7968e031dbe10548a3806d15a6032c79287371dcd009e00b8027039a107c7234027816a028c23e83f3079208b409183cd00b202d4058805b1c8e3bcc21284171d821b8c7928efd00e610f41b2825b22661cac3e7882107b605640ad84e31e1e3cac3788554802f0f241168123079e0f3401d8059016a028c02d8027002e11dc7238ef31e5a0e841d186bd096216142ce81d71dce3bf40fb819123561cb439c8775048606e492c8e02875f033c0e78db900be009437086db0dbe0164074805b00760f341e790bd1c8e3cb477990dd1dce07dc8af91ab0e560ebc7608efc875f43bc02c805b1de6064412d81dd075e223476f806f01961c3a121c14d1b95073e6dc80cf00be009444d83c904861b7c0e74243845a00ec2b385630ad2155c02c80b501461b8c2578ec51e3237fc091815b24121cba116c0591d9635da0e7c3cf0792158c05980b100b6)) (q (ReplayFast.packedGroup 6 0x17c42fb8d4c8bdb353c2f68d528bf317e46a74225844a02f29a3c03d268d4d8e1008068a6c300f4032535f83f24be29aec03901014d6e2858ac4a6b3036407d53579fa2085a9aac45309f23bc29a9c16b02614d4676983cd1d8d4d3e2ce932ea69b3f4482351a7a34e0a229a5c6ad0c114d262df867aa68f07f40315345807201929a1c0a5017211e299ec13b00364cf29a0c2a306054cfe0b6813aa143428418150c184be430486b51ad9bce37848d68de4a67b00c41d1517782ae4cf48bb810ca67b04746f4533b84b20a3299cc5730bfa168299bc19f04ea07aa669cd8b076a2b460068013039128265048cd313ba060454d4a09a66e2b440bf8a08a66f06140c18976a1bb437431c53178c4e4c5a99ac3eb1afd4cce28d853f09f94cc613e81f0a2c7147444048e191c2194c8b148e191c21aba235c43508d54cbe02a81c69fcb19fc7f286530ca23e3a996c45307e14cae31988369d7f19f428c8ebea65344ec181529180aa4b02772c4131dc9426e84d84ea9fbf4a447ef532784b61c42815c695205620d2992c63105294c8e2e59054a643059471b531f80f209d405e531d887a0d941d9531b8196055409941a7842e069c30a531982ca044a72bc1230242395a98bc5750c2d1ae628e86b8a4630c3491853158a1e3c1a989c2a123b94c461879308a61f1444417530d87b21852985c0f312614c261508302a60f4264181530585460b02981c125107d409e1e49026a603124c2a484d6a5ff145c25552fd8f3e1b141508665105e141479552d580ba016c02c86a925aa19dc17652cf8bae4a92121c0410485421e21b9086a1af097c1464d21a1ae348276cc6311db1392e3168e4a917b18a445e51258a364b3a2bcc62f0af143463608ef4885709ac868442988561b7421441e18b663f2489281e0a5f70f4401f8064a5f31dfc3988063000a0772232c121210e0f3483988570022000c23252f780de436a43fc67f10fd3b363408ecca5eb0a4414780bca5e7142c38d464d8d42193437d52f181e644aa977c2a125db03b47f152eb865a0cac05e52e98a5a20d2973c6170ef21792972c07500f610ba971c07700f61402970c3a901a6109a96fd2a725654b76338867301cd4b6e2bb83950b3d4b66876872ca5af175433d49b1862626c266fccdf0a1e145467052d58d5217822bcc57903761682969c1f71f494b469268554a48f1aac92352cf8a7a370a872d0e517f6142c5f645678916159a7e3c2a125993dbe3628bd09deb1b0c3628c9498530e5424784b691d34b2461448c58d4e3bd2111cfc704463dba43cc879118a018447452c180f64b02966c31306052c5e58b851516314b2e17d82e4a5934a9c496c49312594b1e13682730c2d4936052924ca56315d42d092b1258b01542cf52578cee066c92b52c382d2037408d4d81805e3602960c36d00694afe33e8ebea57b0024410437986f20fc2762c6831d894aee13d81eca5731a5472652a387de38c2161c68d0586385a94cc6a9254e19ea94ad2952545450694c91411ec94ade0d8904aa56b0ba4070867aa5671aac77a52b18aea186c8c285a0a54f0a9c953528580b602cc94252af859219ea956c4c7255712ec33d529983fa4a62954c44f08ed4a9e1548034a54b09f40f652558d1a4952487c68d121d4a8e639831918753f7e7ef81f91f614a863558497055219ea94fc52908494a76646904b180d4a6e1898300939b0c3c4e65299a2823e72080c05302014a5e635831918694a5618a831318654a4e08c8e7481b3036406d867aa52308040fd8f9ca51f12541bd528d85420a7c616528b92024582944c11902e94a1e0ca8244a50b0164058833905c54a0e2fb8af4a5031a9c2ee527f8d1a1a44632527d8bd2307a8eac1b723a949ee17d82e2a4f3029c052833aa4ef17d42fb8b2ca4eb1a3469e52738bee2c92938c2f10d7d40960db9024a4df0e142fc822a88e311cc23880bca2c7458c2c6457d8d4e19ec257c57d095d49b61c884b6a4d7198c27548618d1a2182931c67f0c46498a934c67703ad499e85e884288bb192c22e45518aa21be2931c1b71b454916922879ca4c30e241c38ce29e0703c438d90690ffe3c0a4bdc1b312f5497e0da8af4a4b70e1c6b7525989b63302127c05d049d495e2cf8055037d495684f90410dd5494e13c82d4a49f1a8437d524d817211ea925c4951e79249e00b89269d2719f4749524989023da2923c4950cf5491640384eaa48703c4873d0e710d548f61be8d6ea46b117c294855ea46703c443545a38ae6168a918c5290df9408600e80330741339e343902099bf337c2888ce69b4736ec3d382af0cba195c6d150138906404a8fbc68323ed48b65a585fb19e148966b78c0ca43b0a7c34882c0a03b01d403d80a1015e407290cc50f0955485622984550e013aee75d867aa40b2c1c2fd8be8a3f317c460f4e8b8cfa3a2a834c68320d136ee4268dbaa3ef1ad44228eff0cba1c6a8f9c42f23d3030423e51e38da21bea8eec68d1fc53cae24086631e55476e0d882aea3af03a47434f2b9e5612da80dc1b10fe13ed63488fb48e031c0480d4ecb9d96194432e8fe2a3ab4584470d0491086198447051638cae458a8e6cef90d6947260db81b515dd15fe354857f0cf5471e0db81b515ed30268e38a550a1a30228e3c5070a26294a765c67d1d95471633e8da2a383) (q (ReplayFast.packedGroup 6 0x37a41688ddca79f379c0fe825f1fba0a2c9e6c21b1bc94f2e0ff803d12f94f261a48de891cf098c09d90e311ce377a9e3cd5d034606844e64831a486378c0cb8831224e205c22293c30b523f747e68de504f63f3c6f581631bba07bc9e2c2d11bd14f0e1e6844507714f067018de08f2309943c853bda66e4e261658de8a34b01c48d2532f856e4b0e6f2881b9036377a92bc4c11bb9490e13481f9243f0f3470350f5888a111c86ecdef213b12f46fa4c2d84b60724826818f032a08648238de4840f16b41038c2ca12f3774821c4d11be9081e000800b040d40b6039843523f540660fe8de08797097c2d583cb086e43741dc4f87902e18e27bcd12707713dde06e8f759bbe05847b6c4c11be93dae0aa92c31bbd3d8e2d98361088a0eea798ce4526113b8e2e090969d93188c3108b909d1f2c2487a49cd898612e433d44cf8992133c39249bb91e227344ee48f191e226ea734ccc3153203cc5f14e6791ca27ea72fc4d50cf5263e9538e5e92bb25744c78a3901e228c24c7c0ed01de2d824aec98f12ba03cc4c54e579cae3b241fd8df29caf100c1fa8df09af70bf41084ce5a226388a646c687243d239e887820888d70fd423588e70fe911ae1fa846a98a31b9c6724c2d84d207ec8fd4b23836a256a4d8cfdd1fa6094a4c1c2fb1cbd25fe22390fe92b3099431d494f80220eca486c90d1f0e07dc7d8490d83f607fc7b2490792e22ae40788a5891e326c44d948e59df6427452f48d7a4ae0702464c8d71191236618983151859235e46b81850302287a46bcb2302fe28a2464c98312fe060c4ad48bb81c604ea458cf631ed522b66288c8d061e3312455c3a500664cba445c01d00660e92443c5170a323402442c48b1ed121e6079938890ef120c07784a48e3f40ec84c9036881703b47654021a1ee00844a742938d1a410a07ec2a1248500868168959004200b401480190056403c26d8019005203f443b80a105261a6c056807500f200ac2f3887d110a1c7c35f86d10daa0a64734840a8e3f21dc05080ad053221dc1788293003200a407e887d110a008403d807500f200ac03b840b037e071480c922f0972339c14e82c70e3e07ec1008e8e881701d403c824b10f2102c9de4885916221cc4568185117521de2f388a1111e229a38fc8c910ee235c92188d88817088410e8e7e852713744ac422586520bfa03fc07f081501ae2f383cf1af5008605680a112b24f04442802105323832010c8e500424f0405080ad052607fc100807b00d6006403c802b00ee06fc1128f731ef23cc47bb8f6d03da0b44165843d06ca0f3c2d48ee31eea0ed40ae82630e3d221647281ff0402008434f93c1015a028400c8079005601dc2f386d50d7e22144438293037e08947988f6d05960bf47ba48878d3e179c36a86bf040207ec455823d1116006401480fb00ea01dc47888ad110e03b470782d11cad22ae00c802901f607fc03a8077111623c4456888701da227e4838e669117227c00c802901f601d403b8e15079e05fc4454885921a22140bf88aa804300849e082f0844b02b4050801900560a4c0df8f628043008405580af014202b411293c10bce02b405082991fbe23929e0c5e71142223c45380909ec707ec10081ff1ec54efe893931c9cd309440df4e159c2a39a29dec07500f237946f0821b1bcd4eee0a28188a77344ec984537f8d4215ec9bf53b78c5a167a9dad3b514fa143c53c53b58a26145c6434d7f806212646bf933f09f532fe65f851315194ece365937b8bee4dea9d8d3b10a1a142453c53b194f6145c64253af8a22146453e4eb58c5e0e7475a53ad84a64eae05f808ea473152491c53a98a2620ba9d3d3a71bad4e5e1e683d1272d26d64cb89b501e625829cbd3971b9d4e9e1e68dce945f2b5c0da8a2ea3932c1460781b316c5361e02a8d87074946768e4919d17394e9633082aea7471a1c3428608a41b483498e53a1882603042248478a2cf459c7dd53818c464e029cbcdcd00aa4e5a9cfc19104b607729cec01303b94e6e0448254a73310746b253978d0e1a247f05395957a03c452e53938d0e1a142f653918d520bb2940c60925014e3e315857b0c2d4e360da928aa71715ec32086169fb70c3c81b8343040a3f6a9c4c51720d14e1e13d8cd8a70b35fc9c1c56909f54e060db88e09d733ae475e537d8cf61794392937ca6ff19042ed537d84f60b5c0f5537b836a23829bcc62f21594dde3208e00a6eb18bc2d052dfa5be00d22a9c6a30aa61bf29b9c3190d2217c47bd872722c14c1622d84530e7d3e8e35086410bb93dee0ea93049ed73dac0fc81f71ef53dae7b581fd1f454dc625d8cd89483065c52051a7a68e07f48d351d58d1a188c8ea536f891a4cd2723c6890a3a1b8a6d7c7011b5e391a8b9c52d22e54db60a680410102189456950198dba1b841284b7d86c60f7480c838c96bb2df45ae81b515c94dae18c82a306014da631685a681b7035c06d84fc961305345844e0b829a050c7054e07888a381a3d8d037061e1ec2975c70525d61bf29b3c385019d39ce3408517105d384e0a1814d1c2539a67348dee9c1f383c6f14e71828a39c2734c1451ce5383e0a28e689613050c70745eda6ca17b45ab4af796a22c240db8af6983706c40d98c1aa6cb4d949b38b4e96e74da45dd81b116e54da60da81b316b54d9e2f48b54a6cb) (ReplayFast.packedGroup 6 0x18c0048fd483af068c0ba815306a21e5c87e8ddf04d605ac6f5417582ea25fc6ee80b7034637e46f481d705a2380a4bfc12102e919ae087816b1e89081e2228df882eb02dc1038fcd03e237849eb8ddd1bd20b2c0ba4207840e37dc0a985a90b8a172c6fc8def088a19ac6ee816f02d205c46f58ddf1bea09ac373806f0e9119ae1038df70b8a37e42e58def088a19ac05280b703d6065c6f081fd1bce0a646f481fd1bce0d240ba466b9bde37e42d48153056e04443ae87df07760034008910d04d609949de8dea840f02dc0ff8de11bd2380c16882cb040d16d605b81ed0b8a37dc9678def03d60adc2d48153079e16d46fa8443278a3774a0283b88b6b05c40b98207819a37720ebcde103fe07f404fcdf7013e379a0d1c1a31bee02dc6ae81211bba37a40eb8de305a207c40f585c909761c920ebd0f5024237742628def02a605bc6f5826b02d2377c03791292286449c0eb8e7b077601849ce41d78b6612b20d1cde921ea179c31980b7040e378c0908ddd05a207ac0f881a3098a075a103c1fb04d2054c0908ddd040e0f3c256c4c51bdd0d4615b80b703d64cdc0cb8de51bc201c4132897f056e4cdc6f2826500e202dc0f581971bc207c406690ff1bee11142e58dee82eb03346fb8deb02a602e405280b71aba05d415b8e0303d64cdc0f88de91bc2007401981a3034237942d485cb0b9217140fe867b1bde37e46f3844527b21c7489f8ded26c20f346f984ad09120d3c1d08351052e19ac23e4175819a37dc6f580b71aba05d46f081fd1bce027c6fc826b0b6a37bc2e581ed1fba379426780711bea111c40e409f814a02dc2e2812905323f74184809e8b6b054c13584450b6a20740388d7b801a37941dd85a91fb905d60668df7016e065c7c68fcd1bde16a42e28df9088a1c747a08dec819b37ac0a980b7016202ac6ae80cd1bf2446c6bd81ff1bc237a40cb8e031fa645a416982c7056e16a42e78def0cf60f3c0ba8df502da377c7a287bd1fae1d748398ded0fbe1cc479d80650936001c42883b51be610f47a84d7ba23603346fc8deb02a602dca0882b7216a378401e933103d64cdc03185d7031e3794395913f1bde098c9ec9149088637d40b68d7b1bbd50460a994111bc200f49f58062a82303346fc8deb22d237bc1e7817500d237d4395816d220646a63de8ddea23703346fc8deb02a602e405b8de704ba0d04100842b056e48ac88d86e50f861e6c18f91a904321de43278de50bae0bf46f791ad1bbe05d40b68df4885708046f5834104ba380c6f0803d234e086c6f287870ebe37bc2d4861112fa37c2066cdeb02a602dca0880cd1bbe05b46fa86e70856379c100922b218a0adc3cc8e03227e4af69a38de0885703346ef816d1bea111ca088deb02a602dc05880ab1aba10ac0ff8de11bd2065c70181751fa60adc16982c71bde174433d80e51e7637b48cf8fd7257a1caa215cdf5088e10ac15b90b51bc243fc92ed33700e23792215cdeb1bea054c88d87c3085548ae1a0820124560c8a8b4c0b70bae3f320bac153014a02dc1e784431bf609741318de71bca041e1178296819b50440a9806f019a37bc2d58445079e1c648b481ff032e3782066c107024a05d46ae84cf019a504405b9169087611046f98df124ba0dcc0a980b7016200846ae8e03056e3f5c6f6805520ae4b0495385d1256545a6066806f02a602dc8b45411816e0994135825f1bca37ac6f3819f02de05ac6ee8ddf02423e7c92ecde1007a07fc3cb902d856e07aa31ec26903f610cc22b844b08a218f46fa8df31be20f54816852f08dd25fe0b9897f1be93e261328df904b2379c7c4925ca7974f2c2d49330a79750446f390b527963782a08c2592811503e010940d1bd6503c9ded3bd1bc9503612e826b2819503e12c8265281b379c6fc80c3089e47c20efc3cf03f616bc0ef540b8b524742a04d3371bc9501e2298df4a80b1f6c8398110a80709bc7e981f127ae3782a00c06703fe37846f482d121694ffe21a836307b94ff6004810ca7f70f4c9fcc3c306d637b29fbcdf9087616a412b84c51bba058c9fa8de304ea37947e788170c7a1b9c84e53f582c60aec49091292216450c00781e2924300240058920a7e709ec9218de2a7e301c40ca81f920714fbe6fc80bb014e10ec22284471be637bc6fa83bf0af635c429e847c95cf092c10d81fd15cd4fb61a0915b0f860adc16890931bba377c090910d018e04ea821c15702b20b766ee82dd1bd53e262eb8def0b8a37dc01e83cf03fe019c39587331f121e6c6f3828b84b2086c1454f89818637cc7c48437087637bc2eb8df89f13030c6f9803d0b52410c7c48deea08701c42eb8df904ca43fc4108ddd02b6410a9f3c19304c207dc0ee53e5818637cc21b8439208637ba92ec0c31be6029c92e8de327ce4f940f653eba19e46629f3c0c31be649746f180a727d637bc9f381eca7d7030c9f4c4651be54f9e0618df324ba4f1c6f153e59aba10dc21c8def099e37d292ec0710242055c13081f7234643fc2f182b7087210ec6f48deb1bea37e41a4925ca7c704849f0c11b1bb9482e12c821b2416469a9efc00f03b94f761e685631be54f6e0ac825d10414f6603882632251480612d82611bce48046f253d783ee4f566f482d11bc53cee88c8f3aa7a7016c6ae934700c6378401b8197007e00d488c8deca7a3)))) (q (q (ReplayFast.packedGroup 6 0x9a40fd81dd0f061fe43e2863c8fb318042f68df68fa710ec22284411be637bc6f8807b10b51f063728157056e02846f3827d013e04840628de9059637aca06834124560c8c6fb87bf0b8a44fc7e692bc8f63031c09d8f448cd7058c89f93d91bca1cac3ea8009002220841338de31fba16a42eb88511bdd16d60b1812109ee4fac29acd5d00ca0f341ea8def1bee07344e644f782c600040038003007a04346f0875d22263f4c3ef85a910a237bc2eb8df9071b10ec1359128863b3794038872b104209160ac8dea847f07e4033420d88d20fcc2b281d389c614d20d1c27322a5063e0ad83cd088a0994038921b10421d2c839872b0fbe063c0d185b31bc63f4c6ff8de1056e00f403394031bba253c98c41a380e2099422287d8831f1d2c3ef940a82e709bc14b82190c66073421b83ab1aba114c0588df123b21f5c3ee910f0fca205c0b985c9031e37941328e6d223a18fc106831d025a37ac6ef84f726f9063e137821908a637c48ec87d7221e05cc119930482e73f740f68de5031e05be132820a816316a40588de304de37fc14c8297061226c4317860105de37a2058c5a9086e027c2d98df908b609cc82c82290dca37ac05891fd017a379403b8195048a377a058c26700b237740b182bb11660cfc09083230f7e1f0488993fd2435027e05881731be605bc6f7809f1bc602e41e883d51bda37dc82a84bd0b52170c2628df51bf237740ba81a304d24fd497b8deb02d6377a058c1731be602c421c8df502de045625e8dee8163027c6f180b100de00040048ddf02d205ac6ee8deb024222fc11f40b18162027c6f1815303a637dc0fd811523f5074e0b78def03a637e42e181d9a2b237a20e9c16f1bde027c6f18153034609a4894913f00ca000c86c9148816316a40b78def02e637cc04f8de302a602e405883c307520d7c1b58df11bda01cc7c8803f2252473c3e981fb071a37a46fb8585049102c604f8de304ce07640e98deb20721ec4058448580e201cc2da8de482e300fc6f6416f813e378c2428ddd02de37ac133815302d2377c03781731be605c46fa83cd086e486c40a9129224e156c05c80b70cd614e239ec3c50ea519ae1dc8e7b0dca16a43278df8890b05cc6f98351886e11920bac4430cd637ba0b9c1751bd605bc0b58ddd1e8a05cc1a7d07310ad05ce1a88df702ea37ac0b98df5207205ac1a78def0cd6377c037809f1bc6054c39891ab1bc2121490d466b888e10fc6fc90ff1be1121604f8de3016e098412d8cd2869f05d46f5816b1bbe01bc0b98df502de37747a29039013e378c0a980b7088638bc8da90db20e6379c13087311bca46ac3358de082eb0d446fb809f1bc6054c05c80a5016e099c39e8ddd02d205c46ef8df500de0d3c0ba8de7219e446c3b68484a237054c7e088211be2111c2218df91bde43fe1b98238a19f0cfc2444175869e027c6f18153017202940fc834102ea1216242818c82eb0d3c39e8ddd02d2377c03781711bea027c6f1826702a61db43b9882125f2110c2d481751bdd0d3e39e8ddd02d2377c03781711bea027c6f1826702a635740d18df91bd213146f7844310421e541a78de703f243121a7d3430172029423e80b7069e04a431887168e7b048404f8de30576054c088809f1bc60aec1338153017202dc3ad90730f86432486781f703f237846f3873d091208bc19f8de5064601c40ca888d0dca453c2d490591bf1433e04f8de302a6178a669cde51bce19ae117873c86a30d4404f8de303f6054c3358def0b5e0f3c669811584ce37ac81c81150f63433c034466b813e378c0fd866b1bea0d440a990ff1be201cc3d890391bd63ef48a1911b229313146ee511b84ce0aec0ed800f221540e60b78f51824237723d8d0ff1be201cc04f8de303f619ac6fa835102a61ec48cf91ab00c637b46f0800520ae16a40e4903904c23d423d8c073013e378c0a980b9014a1cac398913f220648a47e087731f7a098412d8deb02de05ac0588ddd1bbe11f47a284e50aae04dc3d8818ca1ff0dcc04f8de303f6179c05c83a920ee16a487f8ded007e0f4c033872b21de44846f2857b0c22177287fc0b9014a28fa1a8c09f1bc607ec05c80a50cd637d421f8df106a20f4c7ebcded147f103423c4351a1ea37e43358df5088637bc1a8872b087e37c41b98067006e00fc6f6840d05364932335c09f1bc6054c0b881731bba28fc6f54351a1de440c04e809f1bc60d442d4912103ba3794007866b10ae3772335c1711bea10fc2dac6111be10d46881809f1bc6054c1a88deb02ea37d40b88a3f1bb90d460b7816b1bba3d1442b4175887e0ea46f8411582a605bc0b583511bb902c60b7816b2352377204fc09f016e357405881a31bf237a416881f10baa4dc2058c0b1013e05a46ef816f1bd605d405280b700c61cac39991490f3604540f59337031e065c6f28de1113608248e18de6822b4f1404f40b1813e02dc05880ab1aba00f401f8de11bda065c0f681eb0d520b6c08a8f3a84974e246f541d7a78e172c0f6409f813e3772066cde51bc2379c125821b15c9027e0ba812103ae37e42da8197033e37846f2803d00c61cac39991030f3619ac6f580cd1136027a335c1530cd50d467a2810e83af04840ba815321ea0d440eb8001000600f48868de104be09947a8cde712ff3e7c6f241d7824205d41a8815303ae) (ReplayFast.packedGroup 6 0x31c01880e104de09c41368de31bd637941e185a9128205c6869888c81c303346ee8f91018e00c4014809f1aba216c6f9812102ae0434886907300de00043988ddf00ca038c07283d520e237da049c071019a37747c880c7005e027c0b180931bce03846f1826f024205c488687d31bf2175c0f6417184de057e017902c81c303346ee82bb032a058c7c880c70ec9024e0668ddd02c6031c0498de3057644243df831e8127024c6ef80e501c603346ee8163005e35742e880e1017610cc22b845903e63f3c6fa8df9056e1f0c4aa40e19aba024c6ef80e301ca17441704093818e03346ee816302be04dc7c884e301c2378c15d819501261ef2070c0711f2203346ee8163040a04940b8921b20e63f3c40b802f01c237e41b383698b5218e21b3c0cd1bba058c15ecf91018e00bc88582b9856e07ba070c27d0bae03820b8c0cd005e05c472a820985523ba20b8cdf9088e11046fa8df11eb619dc842415f8ec6444c0668ddd018e215a070c1f3056e1ef206fc7670f86463c3b19143032a0aec10481db050e424a066cf91018e357406e80df01c2377c037815f1eee0ae46fc827f04f237ac6f282fd019a37bc2688df506d237c456c843f0e2903360af82b91bf209f46f1836704f237940ca8f91003609cc6f381f903ba16bc6fb80dd1bbe09fc6f582fd01be3ddc03780e1018e00bc6ae80cd02e204dc3b390f9231e486c1048443043237d40e184d31ad105c60af82b91bf209f46f182731bce07e413c8de506ce06547c881dd1eee03746ef806f09c60af439690e3087a10dc1d88df11be608fc8298170857b057c15c8df904fe037413c8ddf1bd6379417e827d05790d9e0af82b91bf209f46f180dd1bbe09fc6f582791bca0bf40ca8f910efd0ae615c80dd1bbe3ddc0378f912072438a170c03107850ae606e8ddf02be0ae46f382711bd609b46f282fd04de0af66f181951f22135215cc0e101be00bc6ae82b91bc60af46f785d1022e07ba15ec2b91bc600bc06f80e1057a37a406e8ddf01be03847c8802f05a2173c0f742bd9aba08046fb8de905a207bc2e49348857307e42608df5088e3ddc06e8ddf00de3e44894912722b643242628def0b660096897802482bf12b40af8df9057a17646f180dd1bbe01bc7c885b3088a05546c5913482bf0d9c15c864f1aba027c06f80e102be37ac1708df106ce16a43c5874d1bdd0b8630682e10cf51d3615e809f02be37ac2ec8de301ba377c7c8843d1eda01bc0b091df220d0d9e0af8deb01ba377c03780e101be3e446ae86e50dea1bdc33d8df502c218346f8843f09ca486c40a853a857b057c6f585d9057a378a170c6f505c20cf215ec1f91bd21d346f3419d833a37a215cc15f1bd60ae46f482cd1ed50ae621980a902be37ac2ec8de301ba377c0378f9122b644a43a590c9224e1fac15c8df9057a11442248def1be616cc4288013004a07e46f393c905310af606e8ddf00de3e4421985d91bc61d2c3f582b91be237e4219806f1f221d2c3f5915b102e38c415e84e51bea115c6f785b30c710af6219803100360f841ef836307e60e8c6f642b98866116422d84551bde37d41b38df082bf03746ef806f1f22057c15c82bd0866116422d84550e9637bc6fa8df10fd60d9e27290b0857b0ae406e8ddf0bb2378c07080df1aba0af42d48ee31bee07ec50883671bc928467c8819505fa44843bfc77b09ab443c10843678c1e3da215ec2b9057a03746ef85d91bc6037c07083671aba134c33d860f0efd0af615c80dd1bbe01bc7c8815f0bb2378c06f80e106ce1d2c3f582bd21f2031c6ae8df5142237c42728ad905fa3794307867b07c20d9426a8dee9423377c308877fa50e37921b3cd5d06ce37d4221843f1bde37c41b4c60d1cbd0d9e6ae84d11bde0da421e8df0857b0ae406e8ddf02be01bc07080df1f2200c490d83671bea0af421b84d11bdd0af601880df01c20ae406e8ddf02be01bc7c885d91bc6486c0148023013e10cc1b38df50efe35746f992171bce07e415e8def087a37c41b485a92242253a1b4c64f0c1a1bcc33d42bd9aba0af21b3cd5d088637bc15ec78b1fd90ae66fc80dd1bbe057c2ec8de300de3e446ad8d5f21fe40e48ad91292192449c2628def0b6639ec1dd801306d20d9c0e481e3057a0ae46f4866510820f3c03086af1bee1af450850ff8d4e038406f8d5d0af619ea81cc0df01ba111c2228df5210a37ba2ecd3c5207117462e885d90cf5173e6ae85cf1bf211142d4806f0d4e19ec2df8df7079e3dac38c50cf9be6030c6f38121079e4d8a863c02f03d93e467c890c704960aa46ae826b04c637e46f2860f2565431e7c88257207300bc0f54839907237722e7c5cf25ad3e466f1825b1bce027c01482571f22099c6f58023017a09846f282691bf200bc6ae90470c1e0a4495083329f23008c6f18f451be609846f2825b1bce099c6f582691bf2095c063809f1aba116c6fa8f91067a0ce415b82a9067e0d24307855b256a0b848bb8ddc9f2309a43238df89e8b09a46fc809f089e4802669c6f50c1e19ea1d7c6f90cde18520e7c257087214a404f8d5d075e0b348638ddf01be125c26284c71bde19ec1e681cf1be2139498e87db102a14ec372833c839f0b3412b8cd31bce0d240e7860d1cdb1c0417c4cd384be09646fc894f8c22379245fc1671ed60b346f5463d8b5a)) (q (ReplayFast.packedGroup 6 0x46643ad87c321263794307892d058e37a20b8cdeb06820094090809d0856380c6fb8de10b8a469c3af93cc8227357408940e1819a03846f14113880e37c421e8def0bae133c0f640e1813e1bdc012938906790336012809f0127215446d82b724a237aa012c27d04fe378c46d8dea804735740498def004a377c07180e500461114221843d086e37e46fa8df11be6183433d86f30ac6101a011c0cd1bba3e4406380231bf212140908712804703846fa8171004a377c0498def019a377401181131bce48849f44113812637bc0898de30b6603346ee8f9103f2055c06f41718226378c0498def019a37747c8817103de37e42d993f51bd609c413b8de71bca07e49f991211be61e0c3ef8fc91ec637c48298dec83df044c6f180cd1bba3e44063827f04f237ac6f281630576483a0b8c1131bc603846fa80251bbe03346ee8f91018e13e46f8807302e237e413f8deb02c6479a0b8c0251bbe03846fa84f91be2138c0898de3012637bc2d98fca822707bc2d480cd1bba044c7c882751bca01c413d8deb02c644a489380251bbe039407180931bde35741dc86a7079e05c20f7c113019a377413d8deb02c609d46f280710579044e08980931bde03346ee80c7005e0f3486385a907721f6c83981eb056e250412541718cf616fc6fb4113819a37746f98157024203846fa80251bbe024c6f780cd1bba3e4406390d91bf601cc1e48df11bda13e482940e1805e03846f1811304f640b40708de3022609ec0668ddd02ca024c6f780251bbe03940718f91018e00bc6ae93190eba1f7c885807100e600346f28df1077616a40f9861305be19ea089cdeb012637bc06380cd1bba044c98c875d0fbe444c0708de302ca3e4488593d91af5044e0708de3056e03340498529004a377c072802f10ea07ba070c0cd1bba038415d81131bd503860498def01c237e42d980cd1bba05947c880c71242442a089c1131bce024c6f780e11bf216cc0b88529013e0adc6f483491cda0cea0b8c0cd1bba031c13682711bca37ac15d8171263108260ce8dea826f16cc0fc80de822703346ee8165012637bc7c881f901be16cc6fc80e1890a03346ee8f9102ca031c08940df9b162b441dd402581be00946fc80cd1bba01bc0498def1f22008c014809f04e6038405e80c31be6048421b90da81c300946fc80cd1bba057403780931bde3e442198455089e1d2c6f88df30fbe038206fc0251bf203346ee815d00de024c6f78f9104121d2c3ef80df08aa113c6f88df301c30d941e683b281bf379c0668ddd02ba3e4403782090e9620640708de3026e37a415d8deb056e037c0128df9013e49446fa833d019a37740128df902ba00c404f8d5d0dca1bbc29d853909c613946f883f10c160ccc1a286e30ab6103c6f94209819a37740708de3026e0aec6f582b71bce037c0128df9012637bc04f844324a237d209bcde701c2378c06688551bb9037e0128df901c2378c0668ddd02ba024c6f78f91018e027c13f82791bd6379415d82fd01be0b8409b8443086e138c6fa8df30c92158c8a8402581c2378c0668ddd02ba024c6f78f910b66111401282b9057613446f54025812637bc22280e11bc616cc0668ddd02ba01bc7c8915b0e9643243ef82091bce07e40124209819a37740708de3057237a415d8deb0412027c26a431fa3b237c215cc093063e37ba104c0931bde11140668ddd02ba01bc7c880c7056e442a070c12501c2082401782b905c108260498def019a00bc2228df904fa08240f940e1805e038413d815fa71207aa070cdeb01c237dc2df85c502be024c6f78df9063f1114170c0cd1bba01bc0ae80c71f22442a0afc0931bde37e422280cd1bba05740378f91018e00c401782b703d64cdc87180bb1bca43b417e813709c635c2070c125012637bc0668ddd004600a404f85e701c209f40af8433086e02f46f990cf01861cac6f391030f7a048415b842a82bf033404981250bce038413e8ddd02ba01bc7c8921b20e6057c3de40e1a5ba49a42ed867501cd024e0668ddd05c203346ee80e10126378c6f482bb1bd6125c18f85a9056e3e4404f84d109a6379c26ac3490665134e7c88497063e16a40fc91a51bca03346ee80e1057637ac15b8c2d09a601bc19f881a89a730b4146800b23261e62268c27104ee379c6f281f92349024e24b831f01c20adc0668ddd005e172c83e933703d637dc6f38de504f608046f5816301263f3c187879b2675125e0668ddd09a2048424b44d188660c7c07082b7019a3774014802f013e134405384d31bee08040fd8de723e2378a269c5cb0b86378c6fc82bb03f210ec6f58de7033a37ca268c09f03d6378c0fd81f91bee379c2e187d31bf1125e04d831f0b5203346ee8f91018e043c83992f91bc60ec62eb90f51bf10d9e6f58f5d1bc90c7e01883c3019a37747c880c70866115c2288df51be20594039811382424362070c0cd1bba3e4406380e10866115c2288df51be20594039910a81c303846f38031092e0f0c0668ddd018e12f46fa8165022641cc09085a9019a37747c88d5d26be378c2e885d701c637e46ef844725ed038618f8df300620f0c0118029013e0384061885b034647f49f7431fa13a00c41e185a9092e03346ee8f91018e35740b28439221601bc4908ddf1bc6038c2e8400580ce00140ed42e182ca4272070c0cd1bba) (q (ReplayFast.packedGroup 6 0x63c6fc845b08aa077c6fa8df1224e01cc7de81efa79237aa0c7c269243e07dc6f08de9045e0d246f28245031e447417e40b5886602ec05a80af013e09dc90b84491e8a37e46fa8df102b601cc8f041df84ee115418f8df282e747ac37086dd00d237dc4d885c51bf205cc2038df282e701a46fb81731bea063c6f2847b266d06e605d8297086602ec011809f043206e414c8233048237946f08071032637a41a48deb02b2239a0dcc0bb053205d66ae877d1bd102ce1e68066816302cc6f185a9016248446fc85b31bde0ea40ba8df31cf2415c225829504960b3a0bac0691bee02c49088df90166378c2d98def0b520ea46f881291bda415405d82988253117c220803f07a2395c5be85850c0502c60598de30b5201a46fb80b102520a5c6fc80bb0b6637bc82a8ded0c060f0c1d4835f1be205d46f98e79049618b4217417588820f4423540b180d202cc6f1828f03be37cc10c85a91bee181c301858502ea37bc2d983cd016237e40dc8de1045e4f24751905908aa04d20dcc1f7032200f403381b90eee1cca0bac0691bee16a430380b31bc6077c6f9809f075205d422b81ef08b237e20f7cdf51be210d4039833f0c6609a438093c91bd61b9c0b3915b0f860c8c0ea8b5882eb01740ba80bc83bf16a404f82771bf216cc6f7844b10b605d601683c2816716a40348df704de3f4c7ee80b31be6122414b830904a618bc30140b38b5201a46fb8fdd1bca02cc6fc82091bde063c0588df4816709bc0948299061218ac4d84069804201a42d481df0166378c0ba8fd31bc200f41048def0b560f3c6fc806708aa1cac0f78df0841309bc10440b380d2008404f85ad0b5e37e46f78273049d01a6034805b1bc607ec46e8de900d20b4c059918685a7016c6f181fb00b237742f38023013e37ac96a816327c6178a034c0210046027c6ae806905ba07ec0ff8de31bc237a48f890b5032e0b4c87d8433058e3cec6f683d3078237bc24b871c878337b46f58df908ae11442258df50dfe10a472b8c5085bb01a46fc80210bce027c26a82dd1bc6177c26991fd017a37941388071224237ac8a184bd21ea3ef46fa42dd89aa01a401085e7013e47c421983c11bde49a416e8df308921134a078df11bea16d485a85391bc116d603983cf04c61c6216ec3cf0042008c6ae85391bc242d40cb86a91e7637b416e803f10bd135601084d51bc605d41378fd31bc214e41048dee8a771c940f64539879e00f42198f8289ab01a46fc809f04d2134c8fe8de5224243bc39584d51bde111426844d5a7f6019c01f93f889a709a421984d11bde18f40ca8de51f3e06446f044d1879e1c42034c021013e03341398df3017a116422a8def1be247643ee90c900d2077c4be803d1bc23f4c6f1912112fd077e0fd81ff1bc63f4c6f04069813e00840668df308aa37c422c8def23b21f7c39a87dd2192116c6fa843307aa01a46f185d503be50047a8806483bf008c6ae8003007e00f46f68de1216a065c79d82b705b620e2034c023013e07ec0ef8069056e4f8a267cde71bc2041e136810688570a5c10c816e85fb501c6f842dd886e0f1491d40059bde378c12d8433248637e422a845b1be237d40398365079a43ac011809f02ca377498e87dd0fbe432439a842b00090b2e6fc84551be2116c6fa83cd06ca01cc219819f1bca09640ad90ea84c705940b382dc82eb027c24291f081c337a40ba8de704c601c424b82b705a20b2c6ee8df3103a030c137809f08661f4c8f880e11bf105d6131820500e2125c82182b700b6008c04f828105fa08040fe8de91bee37849f681970866133c269806502ea37b402a84d089a710cc02d8023006e00fc6f684d1a5824c8c6f8843d1bdd133e1a084ce82eb0f240ba90dc899f008c04f872b0f76424c263c13b1bbd0bf624b9043056e379c011809f27120bf46f482d105a60b1c6ee93d30f623f5217ecdeb1bca01dc6ef82fd1199125e09093d0890b37fc0618df308f737a4165c2b705a20b2c1638ddd0b6a37aa215c2b70235101e061857b0176112414b873f0466187219dc5750b490b866f2815927b10b7e08d84bb098e4aba13bc2df04ee379c6fb844f1bd20b846f181f904b6008c04f8d5d03b216a42e185bb0b8237bc35e860906761c441e48ded0b3a37840c881dd21de1cac9a3812127c6377416492aa867705d46fa809324ad07660ec8df685c3029c2e281f10c9e0b443e08ddc85bf113c6fb809f05c20b7a18bcfb91bbd0b8613b8de704b637dc1708de9089e1af423e86070ac616a42e18df51bde05d40ad80de85c3113c04f82bd03f2378a16fcde3057b09f42e2893a85730dac11c4277889e3574061827308f2092c6f480c309121df43188296849711e4291847c82bf09bc0af4209a78e07b20f7c7d52639068e3d78dde82e3027c02d931f1bca1ccc3cd872b0fc6008405e91f104fa09ec6f38df91bd608042208d8921ae0c5c4ac411382b63f02066c0c30345024e09080cd0126379c104805d1bde10f46f8809d00b6378c6f480b3014610cc6ae82bb2346378414b8d6304823b042b0840f08f50336070809f019a09cc90b40e1804600ac00c802d00f600846f88df7087a37bc2e1900e8127009404f805b0126378a066cde7004a10cc04f80bd019a378c0708deb02e21f042b182b70682009404d8433013e35742aa81131bbe) (ReplayFast.packedGroup 6 0x1c11f40b1800a37cc034805b1bc6096c0fc8ddd016216a405a8df904ee13442218092816b01a402d8de304b602d2058c06900b6378c12d80b11bf202d62228136816337740028df300d2016c6f181f904ee16bc1e78953264e44b4049c0931be902566f6840d08ed00161d5806900b6378c12d81f9013e490c00283cd086e37e438885a9012a379403c8279017a01646ee80b110da47d2058c163016a37aa04ac05b1bc601a40fc825b086e0f3438885a9248637e41d58005012a37ac13f80b1016a377423180771ee902d60b282291be902c602d8de300e210dc1e6806904b607e48fa409580b6378c0ca8071086e0f34034825b03f247d421b83cd00d2016c6f1825b03f202540ed878321de1cac11f8007069502560b1823280b701a4058825704fa09d46fc8de500b637cc21d80b51bde0f3404a8de110620da403480b104fa37e402d8df3016a37bc1e581d8816b016c6f980b104fa37e405d80b52646172c6f683a9025237c205ac06900b637cc6fb820107aa2cb204ac03d03fa019c399879b0515016e05882751bca01a405a8df70402016c04a8de080b701a405a8df70402016c011819701c24a446f683d3165903860cb8069016209d413e8257017602b402d80231be205c43a78ded00aa00d41b8861c816b02c413a827d016a37bc2e580d307520ddc30e40b5816209d405a827b1bd601a4140810701c20d048d6410783fa3784070c1971e8102d66f683c9016a02c413a8de500d20a040708dcb15ce3782070c0b104ea379413d80e11bd502d6058827d1bf2111413a8de500e209ec6f58257017601a42d485bf03ca041c6f88a3f1bda00fc1b083c9016a218a083c3d90c3902d62d484450046027c6ae81fd1bc237a47a08ded07920ed489382df2252058c6ee40b180b601a404f80b11be644546f88073020e37bc05a843d06ca08040fe82771bc237a46fc8fcd21f6380c168825f0b5237ac6ee816322d9041e0588df300b6027c22580bd005a00846fb85cb01a502d60588df300b6027c05a8df5089a02f4226847d27ba234205ac0b11be601a4011809f016a0f3c13b8df9020e097c1b2843d00e644a489383bb04be36243958023013e16a47e68de1268e125c9f140b5887a01cc0588df300b601a405a82771bf2097c0ad8719239e16a401e8fcd1bc1041e131816527c102d6034809f004202f42278df90b56097c89881751bd102c60588df707aa01a41008b2c816301a40eb8def086e02c42d485c51bf2097c05a810703fa37844188638820f02cc01b8007007e00f44288ded1bc21f742ce81970f3646cc0e140b58e561f549e140b183ae37bc0348281013e3f346f0803d03fa02cc399879b279e07b4165893a80d3379c0348df7016a02c46f1826f03ad02c60b78df31bce02d402e809f031e02c421d84351bf237c4139807b017902c60c8818f020e379413080711bd2379c05a805d0162027c8949143111a0adc0b98df904e6223c05e41c99bd606e615d93e082e7379c05881071bca09840c880712252450c446915b231e1d2c3e2819502e609c431f8211063237aa0c8cde91bce36cc122418f820e37940ca82611bd2379c05a80bb0866115c22c8df51bf205cc0bac8bf02ca37720b9c07122b6463c2154107820e07dc26741079bce02d402e80b1013e37a40b991fd020e10cc22b845108b237846fa8df11bf20644039903304d243240c781c882e737a40b78df31bce02d402e80b100d237dc04f8de500e209848909143219205d40b980bd0866115c8ad8df5031f22fc4a88ddc82e701ec0b988de82eb3794038827304e237e46f58245071905ce2de85c30c39041e0838de682df379c04f80691bee02d422581751bc605cc02e91fd1bca065423e824b04ee37e473c80b1052a4c9410c818f0ef6443c0b7418f852a4f9c4468de1056e08f46f4870705e505d613785cb127505ce03480b5089635740dc82771bf2027c02e91fd1bca09941258e7907e602c40ca829704e205d46f58411083637c46f6844106c60f743f387e92286463c40b888d04220c6431f40b5816201a46f780b502e609dc6fc818f08f2092c0e683f3088a05d4208841b1be237b41e483dd23fe0ed20e6c36506c23f5c6f841b988f2092c23e819d8c6224aa0c7c20902e602d46f7818f1be228fc6f683c91bde01a405a8173031e37c451f8ded06c209dc6fc844501620ed4893819d053237ac13682e0831f01cc034817304ee37e41348def088a067414c829504da08641228de522b606548e54173816a37bc058809f1be605cc6f8818f1bca01e48fe91f11bc606e402c8ddd02ae447413381ee831f37bc0588df302e637c48ec87dd2192077c0e68de304c222340c7911d04670adc7b58ddc839b08140b980b500d237dc04f81cd057a18720efc1731be237bc6f981df041345bc6f141df816247643eb910f032a098488e92111bf209140b78271232905ce6f78df3086e0f3405a80b102e606e46f2829904e237ac1228f7927b106e604f88b323f905ce05a809f00f647c46f18def016205cc6fc8273017a01646ee894f031f10dc6f483491bd6091415d93d9228622320b9c437079a02c4011809f04d2487c0fb8de11bd20d246f58159020e379418e93d9224e450c1da8e63000e0adc9f18064816b37bc05d81b9053247ac21980b100d205cc6f180b51be6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37bc21c909c80d30014053805b1bde065c1d881ec80b7001c6ee8437088a110c6f9800d812637e2005c197000a029c0f6800b1bce08046fb8f8d0b8a081c6f7400b800a029c04f80c30fa637cc6fc84370bae37ba004c00b0012378c0068013a712001c6ee8005014e07c485b8de103fa07fc6f38df70186172c6f984651bdd00360038ddd024200340038ddd02ba377c00580231f71003600580091bc600340038ddd21fa000c01e910d1bc20adc05a400d804601bc18b4009800e37740908009001a379c009833f247e002403180690002016a009c0090016001c6ee801302ae016a034c00702ae377202dc00d1bce001c8da8ddc8027001c6ee807100de025c6f28ddf0d761e02006c0090016001c6ee81570f0237a415b8349001a01c403792c2801b001c6ee8157235d002600580071bba00140fc81fb03ee379c6fb8de11bd2030c1a48df30242055c00488210e56003400190d88013001c6ee8157024201c4037932f0011003600280a9014602840118d5d25f601946f683cd0b3a01546f78fe10d7a41541b582f9254e159a005c0071bba00140548deb02c6002c6f380c31be604840098de30576178c0fd91a31bee00346f040138016379c0098deb001f42d46f0803d000a001c6ee8121018637cc0b1907d266e06846f293d9227e14d2005c013001607f40fc80691bc2065c6f1400b800e37746f58163001644a48a1911300b6378c15d80b1001e250202dc01300b600f46f080b5832e001405381ea80b7004c0038ddd1bd6058c0058023013e4f8c87e4025807e016a005c0131bd6001c6ee8005014e01c4000800b1bca00946f0819900d2016c39590ef0162380c6f140b18576076a034c005014e07e40f58de280b7008c04f93e300c5009600980071bba37ac0fe80251bc60aec4654025a4ba004e6f5801300de377c011809f0275004e15b80071bba058c8949113000e3774011809f0f7a131a006c009104244a4886872b2286000c00792fb00ca078c6f683cd0b5241546f74009800a030c6f980071bba01c40048de5021a1bc48398ded0e624bea003c0050046027c00380c31be600343ea805b00264f8c24b8de91bc60b342628deb1bde056413383cd1b71004e00980251bc5016e00293e5000d0166117829480274f140038005004a378c24286a700250096256800d0faa001400380c31be60f3421b8e7b263a37e46f886111bca09846fd815b1ed9004e00687d5000a001c0618df3014e357424285a919b213346f793e523a1003600280071aba00346f184850d4e12ec392907d27aa0036395800d03f607dc6fb8de11bd2008c04f8d5d0d7a0b7c2cb857b0fb100360028007018637cc26284c11bde37d421b815b001a099c6f481cf1bd5001e2568de7004a378c12d81f900b61cac3ea90ef000e01a402c81dd00260eda034c0c50009001e02d872b1bce00946f1825b079a37cc02c84c1000e37d202dcde7004a378c7b6825b03f2110c0ad800d81be01646f983cd00190096011809f278a046a006d1f5000202ca003c4430faa0eec006815b1041001601280051bde001c05a4025816237cc01280051bde0174034805b1bc6096c0fc8023013e041c6f2810b1bda00fc1e880e1239e1cac039800b21de37c40ed8451056e3d740e4410b800a37bc1b581071bca01e40588df3000a37bc02e8069013e042c1e18f5d017a37ac13c93f6821701a402d8de304b600146f784511be207e422b8df51f821e54146833f020e379404f810b1bd604543728dd2822b01a402d8de304b600940028def08a237c4039874b0f8a116431d8df8821701a402d8de304b600146f784511be207e422b8df51f821e548624107816237cc01280051bde01a402d8de304b607e404f8071032a46947e791290b52463c40b913f01c237b41b58fed078637e405d90c1042218ec19f8313075a37aa070c03f07a2019a058c0051bde112c02e806900b6378c0fc809f0216041c7ae8de5022a16a482b8ded007e03843f3913f2286018c058920281c300146f7844b022a16a41e1835f01c237c4012920907b904560708df1000a37bc225809f00ba042c0838f5d1bca016c6f18195004a01a412d81f9004644843bd910f0fca084423c83f307be138c09681a2821703846f88073000a37bc225802500ba01a402d8de304b607e404f8115234a042c1b3411580d2016c6f1825b01c237c40398025000a37bc0fc85a920ae37b401f84c51ea243f2085c02500d2016c6f1825b03f2008c04f9107056e06e2083cdeb02c6059c84b40e1800a37bc1d485a900b600146f7806901c237ac0128de304b64fd48a440e1800a37bc225802500ba01a402d8de3013e3d746f283a90b524fc426280b5897a37740b28df4804b001c6ee80051bde0174034809f21ea37e405a8df5087210fc6f98df1004a445205ac0050229001e2568005800a026c00340058046027c00282b727c2055c00340b1856e008c04f810b27c100160028df300d2016c6f1825b03f2016426882771bf21c441e48ded03c237c404ac449147d01662d98094800f02c402c80b5087a110c6f880071be902d60028df300d2016c6f1825b03f2037c09b80958b5e09dc6fc4007800a37cc226809f222a001c1e493dd0129001e0028df300d2016c6f1825b03f2381c6fc827704f216bc6f291210f0643bc3ef872b076e) (ReplayFast.packedGroup 6 0x29fc0c089c68b5718844eb458f992e2b2460792ef1405163631086cb10c2385c425881f0b1a47041898cae8b1b18843658c772382325a0d2ccd71a820614506419b8cee01741d192c1033606942d082390c2d15fe79f8ad48adb4d04180923721a6448216bc2d70df5159e7f18bd0839f073c280454f81c604fa2a1c15527750be62bd82f8869f18841a745398a1221da29ac68911090f9e1f38d7e89ef17dc9c644d582ae44f2269c5171b7913460fc8fbe899f10f48ae44c787ea4ffa1a6c3d5069904de2918136897710dc39e44ad8a4a49b2250c57b1f45019e01c8066892f1124772448582864c6a0eec70303b911ee28e8dc488d7189c3b0423581824e620ccc1990469118e3418da2885719f46dd44118656494a204c5092025101e153857e86eb0dac1ba84b687bf21ec71b43cb80a242a21e3c21d26b90f060cc9046869b00f40ff8066868f0d1c1a686e2877719c44a1416782ce1b9c3a443b79ff2401a0f8c27b03e10ed628883891d710ec633e871b0d62209432988ec875b1a5c7bd438d8d363bf487885b104fa380a1b4c6b10d5e196449c43678a461d121b1c5731c950d3e28a90bc86971a1c48f434182d604f219dc0f325fd0c7e18f805e8647128402f431f86fa3eec42192fd10810c7669e812b15b90c5e66280f315350bf617e80bd0a9e4baa17ec54d0c8e3c6a17cc6410e7e1874315877885cf18949d442e18c36185413c864e85bf01c48a6414980a6052216ec6091ee2181a169c2a105650b3e17382e904f614ea166c1211dd90b2e34886b0857b189c19d42bb836a09b2156c2d50c2e042e186810a852f1b14151883c851b1524145c4931c55032e15692cd0196009213bc559234100966b392cd004a3c9a136c68310761b3441387a704d909d64e1936f137d09c631181b710461e7c136d3a50b19098e2b68653220a185a127c0230cea4cd2122c313048a3a4a125c313048b15644304233a05621943cf87b3046644aa11fc695062a0a7c34186c1105e1b3437690690f561ee42968e4d0467242496642299202385a108c50f0d063c0a104d26119d20e1468142079c7e4c220f7c5112381079607680f11519078e82582b501da03c453c41e18d0e3b6496440138aea008c316833b117a013411b801283bf171499841dd8d42150c32586f883b717a4347913683b31c141ab41d7a14621943d9880924d60c0a0e7c13b027e05b427d41bf837e072459b407d80fa087411141cd84f61d020e4cb29037e0e0c59541bf8e1e2ca20dcc907037203bc07989a8837327d40768c008347145c75641a1a4821bf20cfc44907e106760fc825b21f9064638d86590b15063e3158f3282eb4e0c91741738bca178431985e7084905c694a8c6682df186c12984551e69057e2fa8b4c82bb18a48b841378cce0672099c033042e09e41234107836a041c15a41298d8a471208dc389019d04561cc8e40821b1964824410b840a0c02083c7a30b1d02d605a927481c303b483440df8ca23a2a05ac3f91a7102c6018801f01f5028e05180ef01e2296a051cabb01da300a04fc09d156603b45fd409d81de03c4529409b8b960ea204bcadb01da3082049d2a50c2d0236061905a80d30a7c976405b8a2e03cc8a584aa80b3189420440378c5e1692012d1750265008e1f5857080270234060908e801f03fc48c400d91e226ec18a83191379002e02792c08013193c22a861a800f02fc1188fb6800b0f94314873e8007002c15b800d1bc6001c6ee8003000a002485a8de11f125022004c00b056e00346f18003000a379c062825f04b200246fc8de51bde09dc3af93cb0bce175483c8df08017001c6ee812100060014011800b1bce031412f825d001237e46f58def04ee0f3c9b18fb90e561adc6ef400b801a378c00180071bba00140078deb001637947c48de1032e057a005c00f1bd600346f1800b000e37740908023033e3ee46ef8797006e00f46f0822f037d003e00280c31be600346f1800b000e37740908003013a026413584f71bf2018c395866b1e2500366f480071bba04840068de1007a000c1338deb04b6379c1a4800b0046003c8d882b70f2e0c5a007c0050006096c6f382671bd60d241348df9013e003c93c875705e61bd4938400f800e3774090800d1bc246ac3959103000602641e3400d8006099c6f5825b1bce0d2413080591bc9002e001800b1bc6096c133826103ee379c6f58de51bc237a41a480588017000c04e80050142027c0058deb04ba50346f38df308f6003a005c003013a004a004c00304ba37ac12c8de504be37e412d8de327121e1a001c0030126379c0fc800b1bc5000e0048093000a03140068df100b637bc0038ddd012e378c001872b220643bc1d485a927be215a006c0071bba110421f800c8007025c6f180071bba04840498005018a379c034800900b637bc0318025000637b482b85a9069e4d7a04bc069000a029c9e080071bba04840498de700d20014053809f268e1ccc3cd80971bca226c9058dea812f1ccc3cd872b0fc6024c6f380690012016c6f780050ebe1e1c2d48df921ae431419f8deb24f21b9431b400b8126379c004800b2031024e00480050186024c6f9406980120adc0348de30126001c6ee80051be6030c42a8de680d30adc04d80071bba00140348de1012637cc0618de7024241b49a3409380b6)) (q (ReplayFast.packedGroup 6 0x297c25fc17f135d0bc615f8309001a08cc187833501fe0bc426e89ad14ba12fc60242f1857e0bc44d2817f14a90bc600680ff057e0c2411983350dc216bc1788183057d0bc6187895f05e208f215fc309057e292c2bc8be309ba266c0c08bda8af30c2415f8bb117ca003411985678d2a0c643708861213e14a44218dc30f664c0a25fc2f5062f03bc75342bf8612003411986cb09261b8418b82bf14c6405461a431786120c5c61d8a63136613740c08c36862f0c2400682330ace12fc26e8cdd252a0c5a25fc6e10ace370c092800d061208cc19a85af14120c2418c8695107e1ee443486eb0c6603fc178823d097e3ac22b3c00d01fe0c2411983350dc216bc29e82f114120c6411e8ea7097f27440798964862f0c240068e6918760a843708dc3024a3b5c9a042bf8d22427c728884310820c5c3d9903f063220fc2c7883484671b842d7823318ea309c34a8bc314e60a7c4de92ed18e613740c08c6e84671b2c11982be88cb060c5e542bf8f2627140c1896284670cd426e82f504662ebc6158c3304fb066c78342338466292413ac17f133108ce07f829f0336396475382bf062a159c655419b833629e40788962833703cc07689c082eb322c54180f3179d039e18782a30466394a06dd1230eb5003626d80db07c61b8424986db0daa0034073854922c6177c1908e851ce9039e184800d01f24a1436d86e101b60f9c0cd86ab09264b8c13a8175022a16bc01a92a7131e0ba407381e91e5905d6370849304fa05d216ec5d105d109f61f580da84eb003407c86db0dc2036c35584930b5e23ec167854b11764cd207cc30905f5003618482f306121b5413a80db01961b841f58335093a124c9c284fb0a02390425e83211232003407c8ff31e023fc420e843d08ca3fd213ac54922c6068635186fd02d6068211ecea703e7047478040f9866a00347538f011c66032407c419b8d56124c15387250b5e0ba206dc6d509b6032c24983090dc2163426c80db096e03a40cd8a091c2e210c3cf81f322562f545f88185133d07ce53b8c69030631fa0d4c9e7196e061468640db8612036c37080cb0daa136c2d7858d096a0bec0d2c919133e279c4f689eb137e13dc4c0419b955e32ec0c18d1281b70c2406580db072e1b5437084db0b1a0e541ce849325c6138c36d84d9033614a42a584bf0aea19ec14e88bb034a28240d48aaf02fe32ea0d4c68d10c206a45ea92ed151506a61898315122223a20d2c9cf13da09d42f189ea83371b842d78ec30dc2370c23d85af01b60e5c1ca839d09261b6c36f81a509ae19ec071819a834b1b8406d84b50b5e136c065849325c619cc35386ab124e0694017830905ea0e5c36f81f30c0e168411e89191fbe26020d2c395073a00d40d4857881b7124c37084b7034a19bc25f80da834b1b8426d8493096e13642d781a504fa1b6c75a935884fb15cc30341a58612124c36d86df0b4e167c11e878f0cde15cc17d82cf1b963f7c46440cb834a09f423581a5019609f425a839d0dbe4b6c36a86e109b6163418486db0b5e0b7417d86ab09264b8c94292c9254e15cc16742dd8612086419a82f5123200347fb8f011d4e388c01d875520e61ce4398878d00ca38cc1ea82351fe909f636a86e1034a032c26d858d09264b8c18486db04fa136425b8c290b5e0e742ca82dd05ea24642dfca0513b2060c4b942dda5920bec942427d8daa1b840d280cb09b6163424992e30db6136444c80b104fa15d475a92c884fb179c18480e9141211fc93f86af10861e7c13e82dd18263c2c64d42dd8612060c16e8cb088ff351c7508ada84fb0c24074827d05ba295494682b085bb1b2c370846708fe15d429480db9d6a036c07d427d92ce2a240c28a9e83e71d7c0f9827d262d06a62ca859d042a06a499893168197032c18484dd05ba2f8452d85b58306304a16ec309034a032c36582dd0b7e16d4660860b1a5116d618480ff07e611d42da860f01e6016c2008eae8c1f2b34306c18512e516fe1f986bd0b7d16d66608cb10b6a2a5a305c18315750b7634e84930db62f3c6458a8318f215d407983830cf60a7483f40cb834a0fcc27183090dc21b6c36a82dd0c1634c46608c8b0aea16fc15085df0bce1ad46998eff108621044268f0b0f6640fc3e680ca8c170b74365860b194e4054541460b85ba182c67c85b515b5182e16e81a507e60c2410c81ad85421b8436d86d5214e15d42df8a2d152e177c2f3860715ba3bfc2d483131e2206b44308837088e1e420b0c60d09f5032e15092cd02860a8418992cd22fa45ac0b080ca85bb0b7461045e3862621822efc4930a92220435186fd1e7a176e0b588ba85bb06941f983090dc21b6c36a85bf0bce1ad4421884110961ecc81f881f05b917662d788fa85bb124c30382dd053a176432092388bb32f845e78c230bb23f0c96645d98d9614a429e85d523822f4c0c18a4c8bab2f2c5ed916b182d173e9a1813a8b9314f42b545bf8aea1b7c2d088b7118516ee56a8c191a5640546a741a58c42069456a8ca1183234ac67a85b58706016a2d7c4c10642370a2d5c5ab1a5916b62d68c0e8b57429c56b41a586121b8436a81a48b1f049472141a589b20694504858d8a9248e48b186a3064238a20d2c4db09b218840d2868d0b1e16342948dc3024a16ac2d6cbdd030a269a2d5c6211c2e210c3d985ab1f8e) (q (ReplayFast.packedGroup 6 0x39c0bf89c481cf04a40a7912b0f3a051c99440e1823a0bc40708acf19a205fc50340e18d820a2c0708a9918e6144c150906901da276a070c4e30306039c542823f14dd026e5658a6b26e628a202ec3e700ba0094184809b01c20692073ca8514ba039c53740e18dc20094184800d0272124c27e85290626092c91780e107d64642125c6830685038636086ed0cae092c60a8acf01c2281a125c183237906966688a990302276a07cc0f918e5026e0d2809b00ba0c24006824a857f1b0444a424b8dc248bc74983eb230106961848ccf0137026c609809b001a09140c18a4881371b8402e922f01360694289851104960fac53b41a58dc2124c02e84fd0a52178c64d409b801a408a02ec3e7034a026c294800d0d8204942b484f900ba1a348e2405d8d1a0c2408e800d0dc21b7c02e85130a3210ac15f8c6f05424bb44ea442b861204742ea8da110cd0afe249842b276a31fc25b8e8706fa0afc487805f0c661cfc64c405d80ba295453e8a91085745ac8bd8fc680bb124c288842b1516017425b8e8706fa2a4c487805f0c661cfc54a442b8a22124c12593b514ee12dc743837d14fe243c02f86330e7e2a021f3c309023a28220d2c025061204740d282f195be352c0c18cdc834b04940128309001a04e40d28cd115322f8c28982a105e106960d28343982a060c52e41a586261b0434193090f6a1ee484a86cd2256053c8de8ace827332746398183150903e6734912b17c5032e56f8c25195634d436280ca813704e424986e109f60c8426b86db034a03e404d431798fe144c53b40f9804a03e2178c6c10d06214c89d82f115323f1c54242f18d061b04429913b20d203b44ed8fc713950b763628e8a812f025c509420f8a22146456641a5804a04e436d84930642135c37088fb0af6273445d816b041e38ac14e812506120474006927b058e175c9c78205034a34546ab842b0f720c1c5e88ca326f62c820d2c321024a0b7407481a51232284c70b8e9310864ebc3d9830685bb1b0416e868d1d263f8c8a342dda32241a460a828b94ba060c5f1417d8db60b7204dc37308a20c8404d90710bb60b8a09cc4930dc20c8426b83090db605f405b80a502720a2c47d857b139a0aac00e8fd120ce023c852423f8ab208fa15fcc97199a07d46a14269a13240ea11ec30f268108ce74985131492091452541ad8a263a2a0bec4930dc213ec19084d70db622ec0be867a83433d0c610417d8af60ea206dc313061e29c2012c4dd023a036c0068309004a2f3c184800d01b6009426d817d0342136c1848c6b0306321a0d0c02518e2136c012817d034203cc9da88790cc61a0c70f41a18d82060c64f417d950e29f453c86c10422258a012c6df09b600948a382330d8a16d45ea8bdb17ae2f4c340838308ce3b340a687ee804b136c271802481d7050c41f402585421b140128879035a05f2012c1a105421a0c36290110f42214c3669069047a44ec3e680eb037203c477d869312ca0c4c376917d02b6009211ec2a10f4241a40d5933911ea06d4464423392be29540c28a4a83c3143c52a41ad835a06860d08a8c835b03b44e8818313e105f6150906900ba05f40d0cab5030a25aa0bec51302fe27c206dc4dd09b60f8c34e84930db638ac99a854b117604ec33d801b0aea166c45e908f011211f2065c51701e63c5202eccbf0a2e143c548400d8196036c02e85470a7a0034249817c8197036c00680cb0342345a0bec6e107ce0fac0e7801b074a423c8f488bc82e316ac60e40db80ba14f400684e10dc216bc00680cb09261b7c07f80db006215dc1f381cf02e222da06dc05d0a7a14a444486e101b6124c97186db02fa15d4964417d837a15d402e853d001a03fc29488890dc216bc06d80cb09264b8c36f81e10b4205c635e891913d1017606d86ab09261b8497186df1b8613ec1908e7500ba0dcc0be817111f6339c119933882e305f40b884930dc213ec06d8dc3064239d41b9805d0d56003406592e306120864107809b05da19dc0f08d1d17ee340c0d68c82841f124c37084fb1b860c8473a837300ba4b8c36f820f19ce16c4119c1bd254d083e24986e109f6370c19083a91ce907d679c8fc682fb1b8400680cb061205f20d4c6db0ba20bb20bec49309f605f426e83eb034206a20bec3eb02f906861048bf71a06320c02d8aac82fb1b2c4f48bf70146340c7838d1c82e3036c3708dc306421aac36d816b117624b42bd88fa823b124c37086db0daa152491c81610bbd036e18486e10daa036c2a481a11101036e00686cb061208cc15f82f101b60c3c1898a71115a03cc783817109ba282206dc2190612032c006823305e20a8415f83350dc216bc36a811d0aae4494107853d09ba15ac09282f501fe4c2411e8f011d4e1ed4733815711aa21147198e1701b6104c624411d8612282417882bf06120034119849309c61b8408e8183030a05f40fa9309024a13f429480e712c107d610c8309001a08cc17882a1057e258406dc7b30f921ee443487b50f5a42543f892b921163c8415883431c6e09a40fa80da823b0a84271831701ce14a40ad8dc3024a4c443da87b9212a1eb443482b125723c8408e844707bd0c5e535817f136d0bc615f8309001a08cc19a82f11782291c189831703062ee218bca47176a137407f82f5062e265a178c2bf0612003411982f10ace) (ReplayFast.packedGroup 6 0x302436281d703720e8c00d804f027e07940f18a4f02fe267a0f1cc090d8a078c2d641e58d5a0c2452682fb161106e6184817b0d8a05dc00a800d18121b84074814702fa06e40ebcbd317aa078c5ee41b9802a05dc0dc895f030a29520dcc6df01d21b8424584b706da0dc430d823b001a00c409f86db0d56446418480150d5a051c0bd817702fa06e40eb41e38bea18841d841d781d22c241628e11062626bc0c08c1683731b7c1b683710c3608ec30a8031027e19042ff85ed029a050c70d417d91e6122c25b8c29073a069487b817c834b2ee45238183176105f624592a7125e339c6e88129027a02e40b683c3252505de184817d02ed066e34785f10d5d042e36a86411d9e042c9c741958bf628a20bec17d030a066c457817b0542051c074800d0dc21b6c4b6896112ce06944b7819512d6075c0dc857312b640f42fd88431dfe1ff40d58d6f06fa00da0ebc5ef21563bfc42181ab0ffa48f415e41958d5621cc24584b7185206520d2c9670bea2c8c77f419b830605f20cac39d254e15d433d417d802a281400a80ed159905ee5e789c901da2a0a0a3c309028e05ec00a817d032729f40c2896282fb0c240a3817b002a1194184814702f600540768183138905ee5398bc301da26f20a3c309028e05de54b8be101da27620a3c2a30d220864187903b203e210c4208e230f661ea43aa90370582443c1308195041504e622a83f080bb04ac02e41298cee3bca08ecc830c42328207cc12b248a44aa07ad09b2681039e5d78a6101e630aa06dc0552121032e909809d81b6027454d409fa112040204ec31914c5017604f89ef01e6268a012c5bd20a900562ab800d0432137426c802500ba1b9404e8a5b01ce1a3484f80cb108625b44b5896310e2259c09c87b30ffa026c6b780f505420c4c114812f06fe0052073cac701c22af404d8a8481971a3484f88430f3e078c06593b104fa29e2065c68d213e21343e688430f661e7c1508313225607d42f1917d0602495404f812d0a62097c0c982de813b017401284dd09b2003410c809d02fe268c4d08999135a1424189812b03ae14cc298868d0626427c92a88430f664b3418282a504ca0b7a04ec17f013a0384079819b03ea04ac4f7409d813a27e498989c0813b145c7838a01139621ac150812b0ff644ec966405d804a136426e800d0dc21b5402e809d0196145c0798f0701ce1a8c2a086fd061a05fc50089cb10d604ac10340e782fe2852065c17f13ed02766018517013a228c07088e501de21f435185410df21bf44d18999133a09fc186812b01ce032c198899704d24d02073c4830946200c42590ab0c8206e2065c383133e11c42b5409d84ea12fc35185410dfa0c3404e817f1359027604e817f13450276435812b0ff6200c89d884b1b8e0c0a02eca5b09ba1364006805d157e29e455e809d014625aa04ec3f91ca101762ab805d158e25b453d80b5013a394202ec50900ba09f4542405d81360174070409ba29621aa02ec5091e0e03c44b9401586060c0409681930029009626c84dd001a0c24012805d151e2a3454c8a4b12ca1424857405d89b21b5404d805d214e32f44e88cc518d603b435185410dfa0a84095912b061a428204dc4d909ba2f645f28bd717c6266c5e986a30a821be429c8803109642ac3208bde80bb136426e86d51992330c0708cdd18e621ac35185410dfa04ac3fd830d277100961848025043201745ec8bd717c6266c0778ef680bb00943608ec500ba332466180e118e6276c284812b090614e470f87fb100a05dc403913b0ed61e9c27784eb2612134c169843f0135017601286e50d823b14346805d13a627444de85090256120c07984a51c3e1fec402903f100e44ec3b587a709de13ac278930909a60b4c299809b86360ff478e405d81da032c72886cb1e0e31aa012ca8f151a2a645258f2312c90036184800d004a047402e84d90136039c54d8a9914e6292c4b282a103ca4772073c4d9023a032e06580e70a2e27445eb8c6b198603b498940e78d823b1438d90951d2603e2065ccc5019627745f285170815026e02e84d9224a04942ab811d001a138c04d8129028e05fc0738e6703ea066a0a3c13902f6066c07881f5157d04a604d805d224a04942ab811d001a138c0948139028e05ee52f8a49114a385c18985e3109a4954223817b0f9a1d1c12f917c828f047402e9125024a026c00683210dc21364094853d0db63b2c0a38abf0a2a392455841479c2e47740fa88430cc60a7414f8a7914ea1ff42538a61070e1aac4968e9914fd04e64bb895f03ea258a094c4d9224a04940bf80e71d96145c4fd81f51381039e4d789a10a2e3a4a04dc0250dc2017426c9125064214f4184811d001a124c065809b0d5639d447d82fb01cd0386070939501de03b460240e781fe0c840be88bb02d60b8c2eb8eb11232038204dc0ff066a0bd494a8ea7013603864fc897501e626b204dcea7064207ca02ec309004a003402e868b0d4e1aac07083e70d82026c0738233057e09145308a81062a3ed413b85ef14e9039e04d83e706120034012805d0d56038434582330d82039c6138a730a263ed2073c56714c6144c094409b87ce0c24006802500ba1aac07086a70d16039c04d8cce81cf0f9c184800d004a017435580e10d4e30445e58bb926e62c1204dc0e7013629f2073d28d11b2)))) (q (q (ReplayFast.packedGroup 6 0x94a31fc24d04d2094231ecb3b0a2a42ba31dc3cb096d078628b81e08c73241422d8e0081f3143407c46378a2e142456145bb862649522bec6ad0b75125624a857c8c3b097c826412986324ba4296812b0252219214bc483052d184e1f786148adb0c6481f913b106a14a49a081250d71068618281a101fa31e461e8cfb0632184c8d088430a521ecc9a081250d722a840958cec8343068467c4263840a098a0d0cce918f2187467a8c3d034231e430e8c3d05461a345508be9058703cc8dd41a183423e542fb831905461a3484f8fe30586210c42080f10f661ea42b6921c8c3b03f467d46138d5e45843488c3e8adf190c32280bc85d70bac838431f8ade1a3c33e831e81fb03f426d8612829f053c4634613860a33d463c8cf90d6a210c3cf8be9119e2cb2307c60f0a32144c670460f953e144454e42098a920822306c6a10c821bfa305c60b0c1a0fdc1fa8e348c1b3fec2018e388c1738ec80683fb1ff90aee9d982ba8517249c145427d924e09f215fc927057d05f6493817c8797249c1e542fd924e0bf2257c927095d15f6493857c8017249c00545ff924e4a42066c927019917e649392988bd7249c6e845e3924e36ba2efc92725e9176649392c888e3249c23845d5924e4a9a05ec927017900d649380348923249c248457f8b02492a108c53f1c55082635185d881fb03f414682090a6633a4671857f09ba33c44f0821117d116de318907a841303f41468208849f08f481b8125040a093a104cce919ea14cc2db8cdf19c633e4104857f0ba33fac32a91c48b6f14cc6718cf907f215fc28a91c48b6b152448243b58c623cca067c51507120ed432986551052033a2d6c34f1d7916ae18693088b4f13249ab459b8af64b9a2c3c2050c2d03f66748c7919da2fa407e89e0852f0a5c2c38d6e85f34dfc250856505f1163e184835c8b1b15ec320861c8aff188467a4579873a203425b45698a3e0fac9a984fe8acf19ec1c0c9270701156629f8f288a9f15042a3c641126d14e628e858c8a671b1463c45318c561b8a27ac57b0c82185c368893689e318b482e44efa1c23c921b0c361071513b60788e5089d7146435844bf8a3a3a72253c4370765126e29e88fa89331b0c9794195853e0652232c63104a91156381924e876b18841da445182b60622215c4b502010ff63208f0887cf1cbc813902e87631a3c3488b0e8743185430d827926ad0dfe43581ab1d490de61878f7b0e4e066a1b8d19d23910cf619e889e868705140a18002867b05340a18e0886433704182c305063749dc67a85fb169d0c1667c85f916ad0bd610d8e1c85e30e941d0862d0b610b8e1998f1b06790b7e33d82d389ea114c1bc42c1850e2eaa15fd24725bd0a2e33d827d8936126401a427799aa49cc66d42759ec204042d24269809a0712132c51122bd09869788d2a8497121496c803a848b18ac2c182150c2d083e1078aad0a263442065c0a5017211f204ec0cb013a2a1a11fd08f246a38aa11dc689167908ce81d90411e41081e0d981b516d107d6051897301e626aa031c43b23a500ee01d812300c507ce038825922510796061847c83c7188c3108b8e83af17ac2b793668353181c6b94193a1c221aa0bdc6c30d8a2f22072c13f027a0504072803101720f0c26b41298f66202418186631065042e0b6813c801b0c2400b800d0252336a00ac57b0a6900360c9817b0216003400a8309025206a407992588353333c04d818109b62742094c10b002a060c0bf8a04801b00341848cc7021605fc00a800d0216060c4fe410b802a2b34184860d152d005e00b810b02f6064c09481a9118d06e6879903c835317ec1848b24832b1a448dd40b59cde44aa00bc17b03260a840948015001a1b5436f912b0f3a201c89d80170306065478591bb0caa1a2c34780b50a1a04ac1818da509d613bc18682050a520f6437e88471a8906560858017030600542fd8b4a802f05ec094819322561e9c426810b002a003400b8d21207a3c1c512401782f604a40c9912b0f4e21340858015002e065435a4017891605ec094819322561e9c426810b002e06e481e86b5215606a40c28970835300842f3857f0db61b7c96d85b10ae606f494c8a1a8217042c0d48183030a259a0dcd12b0f4e213481d41a9861232c2085c015061232b40bd8193054204a4006810b035204ac05a8fe28353005454f410b802a06a40858a9e835300540068d38821705ec094819322561e7489d82a106060c347e38da5100e042c00a86d50a1a081467986a30dfa14a4276815187b204d2085c01519de00541848ccf03521884365817b032604a400a800d043244ac3d287a70ed221347dd810b159634dc095817f1fde0542085c17b0252064c895879d227600540068acd021604ac69c410b85424c447e38c59021635220d4c17b03260a843628129002a00348348a9f0a1a33aa0d2c67d1139064e00a8c9b061231c400a8183032505ee52d8015061205ec4d28183133505ee00a8c130302296a0bbc6410e7d04a6094801502d71ab427041478cc216da094c01502ee051c18481a50dc2003400a80e902ee23cc24584b70dbe05ec1c881290d56153c09e8141017205b4949816b03520f0a094c48b022a12dc1c8901d254e05f4094892e82fb4a9c01a8583125d05ee3708309001a0054074814702f605dc0be848b096e) (ReplayFast.packedGroup 6 0xef41704895912a353a099c13310e922563108d1c911f4eb4126488d813a145c444c8ad252e0c4c18a8c2a910f18a42b882790c2922164f48621141521f62898d0690f719fc7c741cf806214741f781ce8aa31a8c323855090f31b0c3628c9290ef1b0c3628c8e90eb0fa42b8446187da1182439c1e31746189468b47298e522192214c07500f60284057842890e318a480e838090db47b40f247878d221e1a434c20f0d6112be35384af0bc9219e2de89cc90cb15ec24a4863939a1782430ce150792000e7098e710005125646284950069217e09181211cb60f2472e485b80620e9242acb4b08ce2ce2429c44b08f9214622c8f1a8e8f2c9c5978a211d7e2cc219ec33d03ee1d1a423c8471409077e99b81df262d211e23389e8907b1494217483b8a4224aa41ccfa9079a3eb2004c0090c2d09e613c8216906b185c30c807b070120ce83e8f4b06b120c62ce88aa9037206c06590b908f920a695f8b4287cf112c0f2406b80d60f9a387c70f10510ede1db8ff922f108ee316823a9053405c1e6900a904b17f4453481d88ce347240dc0bb2271205e95d82e88bd717ac35d48158a22142c28c8ac08f7f28e428c8b868eef1efc28c8776900f201c28c850b1475201e51b850d1711201640285190a1629ea402cc7d0a1a29da3e1c7c3196a143454547fb8ff6294c2848a508ff7145c2868bfa8fdf297c28b8c068fd71a942ac46378c6e348c2868ab68fd314342858aa68fc703f45f547df9f8e050c89547b18f620642383c70714ca142c534474f8e9e313a0c8c843108a208c0c842978ffa0a5a3eec6c50595197e32f84a88fb703a43d847d98306296a3e9cc0310d630323e4c07900ea094a3e2d39b01790b0e14f82c28f8714642858a8e8f83144435847bf949e142c52947bd94b6143460647bb828608f23d8c37d097d1ebe35084ad0cf51eae28c82ca821318b408493688f4306d43f847998ae614d23cbc17f0ef51e4e80d8b968eeb19c43ba4791a24a13820fac1f5014627da3c7c6250a2a0e0c2e8478b8a220b2a39fc73f15491dee54b818515991c463bd8f5913ae333216dc67305b50de63478378821b194408644ad8ce61c42198c7030661123e24784ac8d071a0c8b3416f82de185a0c8c67f0321016628c80588f0f143c358406384be018a1c6c5fd071907261f981c8821b1b1c08640698d2201a203ec28100f9049e0ad81268f070f549cb47818d8a1e823bfc62725611dee549896f030a2b223bbc50d17dd1dae1df928e8e2319e43889332885311f4214476796de39cc51946f9994a17a465046f78df2146437b4765802e40ec5df476381d212fa3b0c7610a1e145c56547619a4e144c55c473f8a0e2a9a35bc73f110e1ada3afc75f14a21454527475f8a2e14645f6475d9456146459b475b8eb62aec2898d288eb7143c28b8acc8eaf0a7c337474fa14e29b23a6c29f18611d26348868f18b51d1e7058e0e8e8b445c67f850b1a451c96644851519011a5639286948e831a445de46958d2a2ada39fc88715711cf65c8851117411bce37985130a32310a397c72f157e1454558472f8a2e146468247279fb2145c28a8a8a8b7716ec625851314cd09961328b350a26288a392c5170a2a2aa20b3c44702cd1bce532851114d51bc637985170de1058628d81608cdf145c079907e82c319bc0b041a18d5a068238ecce30a322a8238dc63104751c6638c935b15591c6628c850d1a151c4629f87108e2b0fe493f431d863a32a2388c5db0ee91c3e1ea83cf200d1c1e28c850d18811c06245851d09f61404335854b11751be6561850b15511bde2868d088caf325c2888c8086cf1a1c31683668ba3195c2e846f58356005c7c58c3c8caf196c25145f18a36073a2ddc51720c9168e35685f50341058633a853f02c21562265d317026a191c1f841ed9fba07b2203cb410be234ba1a2c5df06120d620f0c1e114a2144c5fe4229a3f22c1a010d06709960bb200bd2050dd608a4352831b0d0e00842b992a1002e122c2038345072a195a1a2c5730bce168c2cf9379068913b61cb93b6802f08a418d86f50b7603c498a8f07245a145411283f909da005c64146f5968217ec67445bb930e17ec4f040178d0e18b41b3801706150c962a483248b632f3c61185bb17c11666317892a8453166426c82290be216c46978d550d1a17c460f8a0f09da32922d8c31b0c4e08a42fd8be90636179c2b982290bf633a44f08cfb01e21a348df85a084531bac2d881ab04511bce599851914491bc628a8a228b630c6c2f385b10c5a187c9028b3916b22d0428a90228ddf179c235463b8bce35ca2ccc63b0dd508a65838b5904522c7a137c599057d07b60f6826f04991bb63478d548dd71bac59685f119ed1bae2fd85ef16a918ee31d831b02d61a1c2f3857326ea06f4010862f25b6122c2fc463b863615cc354868700421bac6c090ad02d6122c1a280550bf10d1634380210bce167c36e863a83170d140c546eb863615cc01085e70b4605ac373c3950a6a0a9c32bc573073a195a372c6870aea4a82049cfdd01251b561ce86bb8baa24ba198c6a50662151437e46b78a2a2aaa34bc51b0dc5070e019801f03851a5628c8cfe8d2712fc99e86b88d03124c2a592928aab029405485548cd71a24246867a8caf1a2424885f88cab012c12a42db8cf20b6c26b464b801a)) (q (ReplayFast.packedGroup 6 0x1a4435788430ffa0df44a08c028373011c31d86af10861ff45f48bf716ca1e3c6014047808e311c023820f0c5e027418486ad1e5e0e74447933709b2077c1738ce3155a18ec35a88430f3e1fc4498862f0d5a3cbc1ce84751296211c0a681fd03ee389c9d58fa0808f18ec35a88430f66083c317809d06121ab4797839d111e077c1738047040a29b461e8c310542118c0dc40478c761ad442187b30f3e083c317809d06121ab4797839d111e4cdc10284d908ea077c1738219067e24c43f885c108164eac0238d730c0e31e49b58d6705aa33ea023c0470d6a212c40f846703de056c03081f70846389a205d337081517061028d730c0e326c9b58d671a920b56186864105a9077e5df8bf70d5a083c2e0863b0d221abc42487e110861ecc04e83090c5e2fa42ba82bd1ae6077c2338eb506fa181c44783d7179e08141d5936b07fa308a2e0c4d91825102e17b914085cf2c441078b070c5e136404e840b052218ec34886af10861e7c49884750d0e28b45968855057a05346b282e71c75102e31d86910d5e2c1c107862f013a0c24126820510861e7c205893088c7050c183440b90861ecc5168143123e2c7a173c4b10ef9083e26c84750c1e18ec35a88430f3e01fc17384630816083c5c28b8f08ce1ab474582f71b7d102e26c8a3d17161464205899088c706c480d86f308c50b9e46c901b124101fe33e863b0d6a210c17391470fda170415e837d1826296c5b28bf708ce01fa173c6c71826296c5b282e717ed183e31d84d90d5a0bdc3d4847504ca3a2c2e088551b7d0d8e4c38b11129628b219dd1bb1daa0a84618433591be24ec49c431da6d60c7448f43199d1e25ca180c97714be459455f42f38d8a29ea0e6c12b181902763568363039a0c6404e800d0d0e39243868f1e813b1ab41b181cd05e60c6415e8d730c4e00340ef85751db20e5c1be90f70c761a1c0b788ed066a08144938865053a1ad4421809d0f661ff44798301120d0c6615e800d072e0d9c270409d857a189c1b18841207e210c3fe81cd072e0df4444809d1ade0cec4888319176d0e8642790ca839b0af46b985750d0e1ab41d08493039a408484482ab1d750e8635682f3057a0d8c0e69089027e15d4313800d11da0aac04f816f040a0df46b990f70c761a1c30386b5092a1a9c421804f0cf61ecc3fe84810ef2128c74787c2839b0af41b1800d039a1ab4343862709b21c3425886e2839b0e840e682bd0aea1a1c81090890556232a0e6c3630742183c24685751d6a189c34388e90c82073447382150c26038c8b1460f915a0e822e0c5330c1e3a2a1d0cd730d5a181c313857511a10d8e3138d730aea1a1c49383630e320fac0ae85c109260e8238cc2bd1ae6249c3a381df06c61c6414a86ad05e60df431d91410d6a210c3fe87a912851d1e6b981df0d5a0bcc14a9141124e0d8c38c86ad0c761ea43a382f312aa11d413288551b7e3a2a4aac2bd073a0e5414d47198d0e1a84249860d8a9218321b1cd73124e077c35682f3052a18ec15e837d0e320d8c8a086b510861ff44a9895516811c6635689270aea35cc0ef891907fa0a54179863b0d6a21148a0867d0f52256438c92be92b32cec24c8b4692ab35bc19d8b0292a7289c6b78a24929f06c48cd49438de217444144941895635bc0ba8ac500b630323bcc7790e0d24ee3128aad214e2fda49ccb650676290a49bc4a311be4afc69949279ae61ab4303492196ca290c5bb894b1329247e6d2830705462efa48cc5c30aca38c2488c84d0f9a210c3d98c55192a3f6c665490fa6564c5a484c519143d22363858696863335bc4468319062a128c63684811c9d241e58c8d6f16352406310862316d923ee5bd85191469078e0f188fa90ff1a3436091610d62210c47d887f0c422ba247dcaf10c4a2cda479d2d31ef90f7e0b283de862f4ebc18b48f1a62e38c410b80bb1de1237646e8b7e91db08540b742c185822d5a2c6c57b0c824a0227ac07900ea028405690a485a713d4169858c91d3190498b42c18582336a473c57b0c8212848378f0891cb179c250936482130e4c084460d89ea4d3430648df9a0618945cb48dd8c4a320a468c6a10c8207340bb85650bc919364688b4e86571c14195864c91b7346c3108d4c839b190499b938f039905461838d9d040a054246ccb770c4a311a43dc6530d1e1d2443d81b316e91156350862b0c8211540bb47af891a05843d7445588aa41ea46ac621188d23463108b388f532bd43128b388cb3048477544f38f520eb208dc6af0d62210c36186590d8a21dc4118c85023631f222ac4f31e3510462088f9a86671c0c320938f0a8e1154109833285bf1a84315857b0a8e0b7c0bb48cd88e24182465c4931e7923161cd85a4918719d42c083a3096d22fe30d86150c923e6a45dc4cb06da04d2199c5450665228e69f86211a2120d642389e0816700f405947c394ce29e438f8a8c8ef3201481b87c287033b244514133870204cc01a4613906a01e41c08613006915a62b485170a1a2e4a0e6c57b0c821a843bc84f50c2e07348f148b39942188c5bf48afa2c615242ed860c915b147410448ab989a145462247759906145464545699472142451d42118a7e08442b48774913b1a8444e48a39a3218945d343e387c60fac170489f8d5e210c43f8bac913b15ec7aa87790bb9226e7af842e9133) (q (ReplayFast.packedGroup 6 0x301a0ebc1d7184501fe344807e83af003c3568f0d17ee07bc0f191611096207c42487e110861fb44118c1303ae2fa20f7c1e317ee136434685ad1805078e0078c1880ff18ac41d4037801e00dc03f81e303de0e0400b938126f62be20f7cc2303c701fc01b81e303de003c26c801723aa0b6c27b8b7b002e18840dc41ef80fe00dc5fb8b0716ca005c8b08843104649bc5f441d78c42075c0f741e3806e005c8b088430d8201fc007822b23aa0a640f1853c8533005c8ea8873084508ae11580170ab24584421882309e908ae00b868d16be16b45b0407f801e354401b8017001e1b04346916110861e7c5d1887318321ac403f8299256e195a03fc00f09b2005c8b088430f3e128c43992bf0e4a4adc5f9851517fd00de007831b006d01769418ba2806f0174007867d00fe00dc0f182df0d82458442182e70d822bbc574878b15c500de007805d00fe00dc1c0820704564e04611422b821a1cf41368b68806f003c02e807f045647545fb868d00fe4584421879f006e208c8ea86c124de1f045f3422b801e017403f916110861e7c01b86c104560aec5af422b801e017403f916110861e7c01b868d0d821f0411541ef8a2207bc23383850a5a10147e583d684570dc44708b6280ff01fc14c82de80ff0ff48b088430f3e08ac03f8b8c84574584421879f0d1a1b0411586250f820dc460787f118ad08ae5ce851107290176115800f09b215645a18af916a62cec5898b0b0712017410fc7a3043d15660f186c122c2210c251853d23aa2c1a29ecae915c22bac28a913289472cdc59f851510fd08ae26c822a87fb307462f894f174d08ae1fe800f1aa22eb4251822b0a7a0e249c08bf88a7b4e0460344a3904e212435793811d110ff626c800f22c2210c41183fd0946475427ac22b18060e245fb44a3a2c2210c3cf807f0c4a4afc03f85151156406c5ff43fda2c2210c3cf83fd006e108e9bd92bf16c214545af43fd972a2e3428a839590e64afa193d3b30ebd0b9e8ea83fd16090b7e57c8b5327022c2a16dc26510fd0a665a48b370a2221fa0dcd2bf26f6451a03fcbf32036311202ecaf916a6216458540378c46240431087a116bd009e13f8358801f009c007892700ba01fc2b98eb5006e0e5427a85d50f3101fe31d807f0d6a210c3fe82de80ff249c2b9805d006e18bc84486ad001e01fc9638299014a04ec3c8407f8926003431786ad04aa3b742f884e080bb249c013805d0ae643dc37382bc80bb017435689270c4e0af403f84e080bb249c15e8d73001e009c31d84a3001e249c15e837d0d5a18ec35a88430f3e1ff40138d7300ba06e434382fb05ce108c3d982950ae624b429e829d05b645045838b17064e262431e8d3285b7172c16d42e78eea2c9417392b71705128e1be805d19fa06e635a88430ffa06e449b405d86fa1aa434386ad0d96237c10787a90d6a210c3cf87b30ffa128c240866323b6108c46e8b83064e183402e8b90893706c47b94495822e0b3a231c63326190e7687b82bd0dca0a4219ecc8317ee1f7c5564327a5360c4c102890e85bf18ec15e837d05aa07d446382de81a31aac28d85af01a10c660f382ec860f210c149c6af22c21bb2148c39d072a17aa13ac0d904e905be24a80350cf20efc26b40d18a36126a007c02721ee0af42ba800f072a1b5204fc67d0525003e007816a80bb18945d6400f857a003c0138575073a43dc1ca86ba801f009c87b846302e61ab402e8627057a1c2c343858f05220c242ba888d02de034487b81731ae6027c30390890d52246409f8307064e15bc2f28e61001e0c62183c70b06ad05ce38583290c720cc41a2405d804e189c343846306120af42ba888d02de0814495850506fa35cc31d86ad0c0e1aa42ac80d106920a440b986b510861ecc3fe8b07120e254c15088c700ba0c1a0b9c2bd211204fc6b986ad0c0e24641be857521ee009c31d86b510861ff40b982c719ce1204251830199d201844fb41738d5203fc2f2833d0ade0c040b9852925111566184870b04aa013c1ac82c5020512ae19481d888c71c2c15e8d730d5a118c3708423057a422489285cf0b91118e3138687111a1ab46b982bd084715d43138607204223c432186451de2085c30d440ba57e2c2a1fed30f15fd0cd662781d118a50c762ba891907f90b9e1078bf7180614542e842df992235bc64542d5a44a300a161ce8b041f2d943128bf683bb03cc4858e970d5d06e632d8e8a81d71a44161409d81e60692023d031178d009e01380470e9e009c5df407f83ba190435081770ab23bc2013c6910d5a35cc30382bd008e4224810837d0c4e15d404e863b0d0e1abc42187b30ffa06e467e807f0556009c19d817505aa11541078abb01d634ca16ac30919fa0df4293816f128241ec102936b1a65083e92484a2804f011c0dc8cfd0c761a4435788490fc2210c3fe87ed0d5a35cc30385a9057a0df46098be914b62fdc6018467095635bc0a683d71f96009a03fc047037233f431d86910d5e210c3fe879f057a0df403f81df066a17443c941b98c761a4435788430f661ab46b98607057a011c84490210c4e15d404e86870e1606e41078309111a0aac0b782df040a0cec18e8174841f06e431d86910d5e210c3cf804703be406c5cb930b1485077e5a0930b145906e63488627013a1a1c0dc8309111a0af4023875f0c76) (ReplayFast.packedGroup 6 0x4dec04f81e30a32142c37882650d4a0c5451341e38c4202749bd805d002e0aec1c481e305ba005c15d837d034a03a425f937b1d161b0c58d41e380ba005c16e8b18813f027402e80170c4208ac47081af26f6081c10c809f0a3214540f1820b04ee0a62152c57b0bf10a66310937b04161464315805d002e003c35a88431082208c81f858b145e098e788831304c509de1be84d91a2a20543b18f0a8417146450e41e38e5e29e445a868d1e220c4c39182590416468441b910f088e056c871409f8c424dec00b82bb034a0df4074809f097e4344745409f8c42005c15d83891051027610382190456017400b800f013e078c13b809d064d09de02e80170456081c10c809f03c6188400782bb070a03f20f1c62104ee078c16e85050a321ddc4528a5f091a45841898843109a468441b87b30f9a14a4223815b22fa13f4142812521c64b3474a910f054a082a04fc2070456017400b800f05320b2c04f809da28e1ddc198853f0139027e02e801715fa1b1404f42998432188400b8277053214644528a5f22c20c4c42691a1106e1f34223815b0c3a45f214cc621002e102a103c62100ba005c169937b040e1a9414c82df228e1ddc18ac161095a19aa16fc62126f60b7a14cc621064e3f9415d81b307122d82103c62126f60a6452f82070a323f92169c62100ba005c0078b072702238416983150d120c6c362831f013e144428c8807147a1ebc390431b80ba005c9c08621146a23ec0d280ed13190c5602e8017270218840e782bb07122baa169c0170c424e0416986c51d16146450b42d3946a3afc5c042cb8c421d7c15d838916010a663108ebf14b5078e310875f257e078c15d427794923afc5e8422b80ba00dc1158621002e4dec5258bc30a320b72115c03700ba2c5436280171212027e3108e8a80bb017404f93b3064e13648a3409f813e01742fb822b0d221abc421879f0f42003c33e8245072908ae5d988d526f5027e02e862126f6027c1158327228e1ddc34487af053108ae04f85190c4201749bd85f7064e1ddc5238a5f22c221042b68a48813f188402e85f705760e1495f937b001e1f8a02ecb39006e003c31082cb0bd208ac1698277145a2c445aa809f24c61904472805d266e4e3a13bc6ad04ed0b4e0078f04813f2d64471809e85970b2c37884d904c90b2e31092bf05760e14169853305950b4e00780fd187d027e33e86c1062a41440bc809f208a097c22388ee857719f41b486530ca239aa14cc621001e06841c2805f09b21ada023ccfd0cfa210c14c8046848b0e0460c41ef8f3e09c449041cf8f7e145428b8a36834b0694328865d2375059e24681ce823b205439f411b8a0e1fa2086c58110e90416050834481bf09ac0b3409d8d7204143494037801e00dc04e87050d5a005c2f688e50d4219042bd93370df60b4c30b86d7270d0276007809d0c9a046c132810c813b00dc04e8e01001e037c08e937b0236076e6098a5b030226aa08ec381023a19040da82a103b6236a08dc037044a027206fc037013a003c11291570236037c35886c51941046e4518ad50302221204ec00f02360274132864d021b3a2c3628b1e813b00dc04e811b03de09140da810d27660aec46a826c857700dc04e811b03de09140da919a848b00dc04e811b03de0c2438286ad001e0ec415d82451e960c6c2c68740863718ac18d43b18c560c6c3458ed10e810c6e1c091470cfa1abc4218299008e391c0bd86b0853319f48a38843072a033c8a3926717e107be0078309183207bc8ab87050cfa18ac72388770532328435886cd05421d243dc86410af60ab214cc00f18322b5462e8691053e4bb4442411b813a00dc00782990c9a0c24382862b00fe1bc408d854f0761046e356811b063614fc2a38600872b40c45e243818c422fda18dc6b10236356434b42998532003c01b809d0d5a0bfc15dc32d0c82191c04886012662177c458429986b600da04ec00f013a0a6443982bb26f60b9e9c08af48577451c583887305bd0a6601b8225013a003c15d887305ce4dec132938115de2b8c57486911daa033c357829901d21ec457542e7960e451c16fcb6503663f9215dc09d006e003c43982bb05ce0b7c1c086890f5e4e04403831a87031bc49c0831b95ca1f7457142e7801e21cc1738afd15f62bfc50c86c50f550b9e0078873013a2d940d984d90ebe3f9215dc00f10e6027415d82e727022b945798ae9142e1b1428c868285cf0aec16fc00f10e64dec04e42bb801e21cc15d83b115fa2bfc50c86c509d50aee04e84d9001e21cc3af82bb0ca21a4443d42bb8d623f9436281b316b90a669c086b10d862bb204ec00f013a2d3c007887322ae3064650878103af06c45d1409d801e21cc60c81d7163a1d7451586c5013a136459f41d7801e00dc112894705fe0c343a48ca118ba353482783ac806f00dc007831a806f0a6401b81d705764dec5ac42bb8c42347a14cc037001e35420dcc515053100de0eb800f006e0b7c0dc86210576193216fd157257e2214346811d25de2b520dcd2bf0372099216dccfd0c422ab40ee8d0283df2b548538d2a806f00dc03f81ee8457146451641ef83ae003c0f7822a85331884899422b801e0a620f7c22b03de0aee27b8c8285334584421879f0d2a4afc08e826184c22b520f7c64d03dd08ae31081efa6f61bc495f41e38712))))) (q (q (q (ReplayFast.packedGroup 6 0x4a2c63c426584ca335218cc6790ce20c6218dc56125a10c5e3398679076e0b2426b4315837a06ec01a43138cf6419c07185fe861f01cc21e912882ff089c913817f05110bf63bd81810f2e333a17bcb9521022ffa179c07500f610b216fc00d03ca095216ec22f03810b6e4218841101240fc09442d381b23d82165c43507ea47ba15dc01b10b50a66227864e852f1b4c7f4428b9f52110c7d742778bfa1afa132cb4f050e2e8a131c975251625da001c0031c2a0f141a18e191ced093e35585d5092a00d2123c6751d6a12420b0c161095a0a2a120c2a91ddd08fe02a80348127065c049422b891a147431385750cd6059c2bc85d4824b0e4c1cd85d4818b04942d5408981120312108c3090955082e1438b64836706cc8808af4836706cc0db8b06840f226c23a411d823a25e40da898a83df1b4436f835c83c715ec1df83e907220dea0f0cd47103a33e208dc815023504760db897a8237047408d887c83bf15bc7aa41cf8c620904023402d803200b41d292e4839b091c01a410d8a4a04341c883e9046e10ba0d7c3e9006906b6249823e834b437c1ab41a18c520f8a0c8c09d079505ee17b8dc0813b00cc770407fa7164cdc250405f80fe05ec34886af10861ecc0c8809d032a03b402f89d90f7627220c8c09d00be4e040bd919b036a06bc34886af10861ecc3488a97150640dc18792070e45027602f817b013a296c34886af10861ecc5f08bcf049e073411e417b977e29b402f8c3902f61c540c18c5882f729b405a91bb01da26e2075c2052715027e320889c80bf017c03fc5f50b0a068202fc07f013e017c344809d0c62149483d8c2318ca466c0da8b5880bf027c07581a503be017c32886910b763a2a02fc1df034a05ec04e867f0d5e210c02f8d21105e1b0c36281ad214e321202fc63107d6073c0bb837d00be1d840c841df83be1a443a741df813a05ec14686af0676210c0ba879f209606d42c481df066906b636182f2834b1c540fa833a82f701fc69990a715b903ae04f81a501d6078404e81ad05760df40e7817b1d15073e38283090c62147c1f58f1f117a420c33386690112186c10982fc835b19fc6018bbf179e1a443578843052e0a3460641a580fe308a075c09d00fe078c611409f813e4e045bb925f2335027e04f807f03de308c04e828d02f63024745409f89b203ac0d29381013e081a0d2cb6501d6188c0f0809d034a0aec0d6837d0d221abc358884b0d8a05ec40f8bcb07d6423c45e823f22fe19d400e888681d701fc04e81cf270203ac1088569040f2e5c0ee8a4281d72de45cc80eb1489073e03f809d039e078e10881e283df188c5b241e38ff61ad46018c0d1086120c3fe81f50949073e3f78e8917a21b1444f41ad96b62ebc5dc86230d8a06b20d2ca311492291c5288a550c461b143c34129a2e6118c454409f973e144c521407f834a027c03f916110861e7c09487a106c504a652d8c0d182604a45e741a580fe29b40a7cc59030226e20a5ca5b181a300c609886b0286102204fc09d0c52458442187b30f3e0fac04f848d08f64cd42948125084a18cc30c8205123e30c45e787a1163d027e03f809f013a124c8b088430f664cd4092883f15062f3c8538c8a813f16ec5368bbf03ba313a03fc09d013e148c314892b00fe1ab417b80ff03ea35b204fc6c122c2210c33f814f105e02743cf809f0af60694286851703c6052c0e79381129626320e7cbc7039e2f220f1d16110861b0404e81e327021d9c0e78b7083c72edc5da81cf891a05720d2c09d14da052c541415d82ba38ac319929e8297458442187b3066e4dac31982051ea9027e3609161108619fc0a7882f0f661e7c04f8517034a073c49893811296052c41f898c839f1b048b088430cfe20bc4208c03179e15b43de41a5a2c2210c3608bbf27022dd43b3831f16d5027e2c28a5b2702027a0a7c62322c2210c0f78b64813f28cc518822d233502762c2809f0bee027459c409f813e011c0d5919b008e06ac46a88e0813f2fdc04ec0470356027431085a311c102767828621008e06ac7f28519228e1d7c04e809f14bd02d6150874c813f1a2402381ab20523f9452c87af0eed027602381ab0c42458442188230b260e144708a4c808f02d404e809f008e003c7ac40b589b2011c00786950af9027e023800f15a9027601b800f008e335202ec3890951011e04e809f008e01740a78017039e4dec05a86c504ca3a2a05ac317016a0aec3ed81a4839f005c5e2914705b9053e04e809f155a027401b800f1972060c45140b5900a3a2c3618c7c813f1364023c09f19fa027402e8017029e078c05a80470d69053e04f805d002e003c16d8244816b4dec0d280f31665027e04e805d002e00dc04f875f0e4e4e040e7862b016a1cbc1038517029e31ea103c6cb002e29dc55187370fd619045558323118d02d68b088430f661e7c05a85170fbe31ea05ad161108240fc34686c90cfa29dc55182a11e16098c24f8664813f027402e800f013e005c05a81e3040e06940798d0518f61b1434189471a01081e33e8bf9072a210c7dd894717e9078e16e8a76816b005c55682451a06320c68f83f901e602d204fc05d002e458442187b30f3e4afc311809d006e027c19e8cb317aa3c5c634409fa2c221343e688430f3e2a2c53b8a4f22fa3c4427b918320950276310805d013a) (ReplayFast.packedGroup 6 0x40338fa909820d447764067897a00060188fad1f5e156c0004025898612e417540019f5e00047d480671c42056c0188fad0872009405480850fee204c23483f307ee100c7d58fa703a63bc2042c02500623eb4893913f268a0b340918e9101aa12ec2158fa680cf00047d48faf00ce3eac0188fad1f5e02640428fa681330b2c3fa87e5098d02167d5836502b602fc7ce80311f5a10e401280851f3243a40f94085809e3eac05f80311f5a021404c82370dd216743bf4099a28202cc7b2408586ca00c47d68439004a2492033c0311f5a10e4012846f00623eb421c80250fee1fcc89380991aee049a000cfaf0002019c7d580851c42026605f8098810b3ebc042800081333e7412f825902aa3eca042c0671f5602640188fad08720094042872b0e6a20443fc820c810b0094050406780623eb421c8025010a1fdc3fa913f0fca019c7ce80bf1c420286121934480cf00940188fad04ba097c12c8fa51f66028471080d91f4e0ae403340d987b6138c27283411e6d019e268806681433e640188fad01423ec41a68f65046e0f02050cfb300623eb415c84c71f4d00060188fad1f5e10e404280311f5a009412187f70fe644fc093800100c90216012803108de3eb2012c0311f5a00941ea8fb0804b021401880a9004a170c1d84025810a00c47d680a91b2a044c7d781491f4e41541b580250b52219c2e384c51dda05940508f9d017e3884166855b01be3a4425a80d90201037e0a68d991c4502867d78fb3014a029c050828102ae388402785d505c60d4c7d28d9b123a037a0abc0311f5a3ecc12f8faf087601b47c38950829300c41e88fac822712f4042c8390063365406180c11f3a38840368039008a02149a3806521963d9411f84d100623ea445c81490b3a066439c86091f320d1412c8fab087a438a018c0311f66030c7ce80c11c42011404290cb09a208fc9a38f651b2a12f415c85c304723ebc7d384c509860ea4303835f06ee3bb47d584db07f610fc16983dd1d221dbc3f34085808a00c47d980c11c42030c7ce845f01423654395872d227e1f3c39c80eb047e044c74881571f5e02140bc8fa707a63ec42e1823907520d7c7d583fb087e0f720bcc4b520ae0dac15c80530ba6173417884b90385021601c806d1f5222e414583cf096a014c9ed81f31f623e947cc80851eca224491383f3028a42247dc8f36810b0d0c2ce83f30dd2086404241578072158c25e8fa911720f3c0298fb108ea0fcc44880851eca086410e859d0dd23e620aac6111f31044e39887730e5a1ce43958d931b2e05343c68ad326da06240c383c70a220a0c7cc8611211a044c7d5404581d60b340918e91098a035421588b8806303047108039006201147d781791172055403284c1059905560bc8fa9088a01147d780c31f3a097c0608e2100da1cac0ab882102aa3cda0bcc045018f12f47d740458062030c7ce825f0c660304710803900da111c0ad8d2521c62084893913f0e721db40bc88b9048643f40228e91029a1e341438186808b056c0608e2100da111c0618f9d04be00c47d38d25227e18cc89381791172090c0bf80a11b2a01442628eed0972130c3899067018e00d41b98fab008a08648564243898a0b320bcd345059a13141918fa882af1cac0618f9d04be0304710806d02f24f6c4108fa502ae3bb406e8fb882f3030c0608e2100623e9c0bc872d0e7202a405280a70142365422284411f523eac1b9894509f20fcc2388ad30aaa0ea483b8e91099212842de81c381b20f2a0bcc7330f361cb439c913f1f3a097c8a08f650486224491382271d220fec0a282891f563cdc0bc80d71a4a1f1c2238fae8293015401c84d10b3a05240e18219010a1e341f98e91096a0d0a0bfc06d10421e54871873900723e748a08f6502fe43f2018c031047f056c0ab8faf09823bb2018c23f1f5211140618f9d04be18cc0608e21007201b40528d2521c644fc39c803121fa00ec16683971d22045c2154031818238840618f9d014213448a0859d00aa052401884af0c0505261d1814907e62b4c748423f81863e7412f80c11c4200e403680a9014236541b59077097a131425c8faf1dda0b34223815b21fa1c4c8a080c720ce08fa1d8cfad10720f4482a8fa6872f0b3409190d51d210e566ba86e284fb004c2ba8023042a393c1cd827c87230cb42a943819d1a07dc74d42fd85fa16fa1bdc0e305550da6159882b0f4a16441b1c8030cbd0d16206847509be0e7a1a1c59d073d0cee27c932c866b318c193c05f18b90c8e3a983b9200616cc7d3431f828a38f2123c1c11b1a07760ee8af684570edc07541dd83ba306c8e38b6683bb2d4460d8ba482131ab4084800e81d72a845f48323064e33e40ee804703561c7433e853301d61b3485986b081d70c9c67c81dd008e06ac191919b187a0cd43448ce31252187c310862519ea2e140dd81bd0aea091c18f86a518f208ac33d8ced0baa04ac96d8edb01d6181a18fc32719f20c7c67d4323864e33e40ee86f5008d07761938cf9064633a428b81dd064e33e41918017067630f2191c32319ea0e5c377832719f20c8c67a8397057a06ac8eb91cc867b145c0ee4335864e0cd467c433b99d203cc193889719f10cd68538ce886470c9c2c280fd19f20c8c67d42778d3609da193c9e1154213740c08cf0864731e427b8b2c863f)) (q (ReplayFast.packedGroup 6 0x1ed42a387ad075a307a063c05905fe076a059c38301d50166611868d0152300c0098c0d14b63b9c4d540238d0e1662009c0a300261a1c3138059061222340ed40138152300c0098bf70a2a008c0598c2280b3008c61180a91806004c5fb851500b202ce1078e9280b323fc0518013001e06f40118c230aea1a1c2d886332546176405940238146189c009800f0d0e23fc011851b0e0614fc2a38c1f00b224ac0dd8b07037a2f845e7837902c21a945df405980461c0c29f854707f202a4601801317ee14541078bcf0d8a08a43584023814615d4009800f0d0e23fc5e780230da6124c351854911961bf42a3830d0bb6307c281868f07b20fbc02c8b07037a066c2ec884109e62efa02cca5b179e1b145fb80a30cfa083c5b2886900b20df4377402381462f3c36280230dde02a42ba8c0300262fdc28a800f0d0e23fc440832511960fbc07183150585008e05185750026003c34384930d462204189832480270a341f580a30aea008c28f868711fe004c1cd8393092617640d0922f0d4e19ec7e8837a814730640518c131e0a03ac0548c03070e1ad442187fd069e0b547248bf68147031c06b8c190152300c93e80cf17ee017c60f8fbb1096207c42188090ffa036461185b51356028c3e940d98152300c06c837d03ea486206cc0a91806143c2ab81ad0295031e06380d78fb22f82063c0a91806306402f8017019e1ad45fb80c706fa212c40f80a91806143c31493770af6308c06481ad1819032624182da818f02a46018c1900be005c35a88430ffa033c5fb82d5092616d42bd815d184502ce5df8be10466189c2ba86330c2e081438f8bce815313640ed40998eca1ad204ac04b01ae03ea041c1d50001019631388e90b4e166a020c02b00f2006403d81c70c56186a01fc48726720e3402a8f928073264c4d381b1130900c60e080311746306417d803e80630c1401c81b3008200c45b288e10d6a210c3cf88cf116500c601c8305008206cc0e0829500ca2f84105803080cb00e41829380808b148c023404185ce2c1a01fc29504ca126c5a74039852a0b040e081dd00630bec7b940119d0207f474f4001800201940208e21007e3e9c00883f31ac9004601c8eed006213140328fa9107200447d58365224e01942538fac806301940188fad0ab600447d587f720bd00e601c8e91006201947d6855b00223eac21f846d19ca1fda01fc06500623eb42ad80111f56011401f4065813201947d488b90129019603280111f5600c421f815b00e64444041409580ca00c40ad80111f564efc187406580723a4404c8fa7009200447d5804500ca3bb42628fa911720252032c0391d22388c839873122261dc412b80391d2202647d380490062056c022800100ca00ec45c844b08fa155c059818c813300c40ad80391d22011404c80c71dda388c88990730ee21cc40648257030e0cfc054803a819300c40638eed00723a4406480111f5610fc0ad8073008a4362063c0c71e6e0364271814081b313147d480c71e6e03640088fab013200c421f815b00e6011493290e30aae1f9426783f308e9036606e816900ee000412b80bd089e3ecc1358fb91f49031e01c8e91013200447d58031087e056c039804509ca092c24290f92452486c3b68257030e02ce19f80a9850a12247ce409980723a440a682351c4100c67d784bd006220e47d780010ab900c60188fae808300e4748814d008100c625e8fa900223eac01c8e9109824c740598eec8023004404c80c6802300c471080391d22053402080111f4e012402280d907e622e429b409982b600c471080391d2205340208449008a000426280831dda1d5406f87390aae02a423b40318132104c01840b3a0ea388a04cc0d900633eb40088fa7008a00c439592fa806300447d387d5220612ec04c8fa8802300c40088e20812b483403240419f5a00e47488041008a02547d583f71ece14dc39d88392226026625e80831f5d02560088fad1f4e01143a1408380723a4402284c5010500c620b804f06da011414d93a10165004601c8e91008a004404a84bd098a3ebc77681651c6e41cc3989344802300447d6840d01b1004604c8fa9086e00e4748804106da0114032872b0e6a1f543fc83b30022043c77684c11f5e00e4748814d0ab600c2087c045210e41cc21b92371c5e3cdc7d791e50675026622f8838812b12f47d7800101321594271810f012a3eb2087c0391d2201140008439098a3bb41ef8467021e3594710409987e6103420b8e21021e0264776410f80723a4402281651c6e1d5439c8ad281b311240008478815300e474883f308262b4c7104083a6423bb201fd2fb23720b2a01cc0a9007d00c6022934500621cc47d7877308a100c60228039268a1cb439887390ee6020c7b3854307e600c201fc03f01fd03561e880ea816720d47d6403f81663eb401f84db01a900fe0598fad096a3e9c1e8849d008a277c01f92fb0e561cb488187d106c20e2c1c78fa90022161407e84bd13ca13147d7852f021e3bb206ac4b51f4e03a402283ff08020f444ce8ecb13c502ce0598474817f089c1d040b387e6127425a8fa7000202cc42988b8816700fc02280650e561cb488187d106c20e2c7d48011098a215c77640a989b203fa050d063032102662628838810b0354215406780c203aa018cf3726aa3eaa000c0311f5a) (q (ReplayFast.packedGroup 6 0xa600d862b002a19dc2458003022a159430a845909b2046c75a801f053a136c11c83c305f211d4868802903c20c1404b8ed28053005c0238e8b0d6a06ac48182448037005400186771d6a122c08a84d9003601540758475076e0924035401b8c56005433b8003003e122c08a801b006e136c26c800d008e00a4043804f096e1b4c07582310082185495483b7058a0d6423f4041a65a067c18b40378c2e04e430d4029800600a425880568053122c0018115002a136c33b8eb509b2003434480eb005218ac12a877d08ea182438740298006122c26c8115008e136c23f401b802a136c001801909b20aa415386770c561aac006851d0e021a0425f8e4708c216bc8a2800b260209542ef870c8007005415382a9001a18ac00d87c9006a000c1b5848f073a136426d804701d611d41828609012e4d42001c015054e0aa4006862b00361f2401a848f073a136433b86ab09161a2425f84b70da6136c023888f000600a423f803709ae05541b98898806f0b641648356805324142a3821c800703ac006888f055204fc15387c9006a19dc25e84c1251e184402386ab0006380437d937d0439000e94784530636155442f808f000625d200dc0150cee006c87b80408037005433b82a70552006c0d584d90c56122c01a810d0052059c01b84b70da6136c25e84c100ee167c05085551fce179c075885f10c226ac13189c881431aac303814d0c820b5a03bc2a7038900de00a82a7055200da014c015054e0aa4014803785220712014c01500520b2415382a9006a043426c84c508ea08aa014c01b002a0a9c1548035021a06ac33b862b0d56122c34484d702aa136c1d5836b06e60dd41de86150c361b4c11b82e10c66136435586fd08ea0b14747860b149e2aac55780e7028d006e00a82a9054e19dc355848b0d1201dc01a801b02da0464949815506d612fc072401b802a0aa409d40158052136c00d80a109b224bc2ba80150d5600dc292851d096203946d8804d05f618142f680cf1d664004091871101d60e144b440378052136c00d80a109b224bc00a86ab001a122c34484b70a620154085803701ca0904438402989b6006c00a862b0d56003424586890f9200a407b8566806f0a34386402989b6006c05084d909160454023847e8037136c49785810aea160c00a862b0d5600342458689006e00a400d81171bfa07b43028187049d00de26d80a109b224bc2ba8583091600dc0d581c5022a451408d85750422019c0a5403789b6028426c8015125e18ac355800d09161a243e48567022a15d42c1862b03da18142f6803703c211d47cb8fc503ee0522050c92f0aea160c00a862b0d5600342458689043e02c426c84db0966089c3be8347014207b417242278aea18ac07d80510096192c10ec605043902c6006848b0d1202c210fc01509b61a24245892f096603dc08b85750b0618ac355800d043e0bb452081ec843f062c167421d85f63f7448688c8816318ac70680b10796195407d4211939226ac4428780830f0bb41a4818681ef045c154802f0d5603dc4c1420d8d0e049413741478d1e1abc42188490f3e20b40a382ae830b0614609420b802e1ad2102c29d03e107ce157815683e30abc00941e3832e09a20eec3710072060411641d3a66e37fc12641c7843e21620e1c39f074a013c23241ad8c423172024c9b50092299c0788a46833314540da862107120da20c6c18d0105064620d8474831b07c46ff8354831344ac64d4187916205220c2d04b193505fe0a88034820f06d415a810706c61e920bcc309047505ce8a0814882df15d427641698072412a0b0c193126105260a48b4b130e0604516415d8916078a02ec51500b90436318810c814b1c2c052415780263082002c64300090556353816e82a318ac476410b8aea230a072c10b01c9053618e84a0820b015441840a5814a041207cc0f3090604ac07c92311e6105260a486ad0297261c5168b57160e03b40a58017118e2c7a0a5ca2d00d22c420a4c4dd16ad05061778210825f0ca4835412d8d0e248a093c6bd1d5d047607884ef22c9044e29f87030a8e146c104410f9b9e0f246e640f785f6205a07ac0e100be23d2073c5ef01d5038e725800e81bf115c4284095917a123425f809526690376963922281b3039c15a40d7a58a1682067c31f1e9d031e06390ad01a5031e069905706ee1692054c5770b49028e5b98afb15c606dc5864039823a00e204cc57b0b0d016645d86ee809303bc0768bb4802723f40548c03002630342418509179e031c5f080d718260264421884b0ffa202440f82d50fa6060c02c80a3009214ac27484350abd0126097812d009244a43a8818501ed028e05180130152031c04c88430ffa0b541be86ef17c22f3c188885d050a2c1a02cc0a3002602a4063809910861ff416a837d057a20243d9884517c215d43138059179e30343438c0311fe033c11e8d9d053a2efc1ec857f0dca0c5445f40d7935601641fc80a91806004c6068ee714b5033e40587b502a1031e0518059018e033c032c7050d0e190419585470d420192067c0c7014608a44938bcf0026303452d812b014615d431380590152300c45f83d91b3a202c42286b4818f01643828bcf0026303447f81db02e6296c5df8b070256033c18680c6819f2f3c15180590152300c0098c0d0a12120c07a83030a52) (ReplayFast.packedGroup 6 0x10cc14c84591bae373c1b281170d5e1f5c42187e50ffa0f842638d6f1a55045e6e793a7263903d6334868900b21b5c963800901ea1a243428fbb108617a40ab8271022e2e5a07ac5e90d1e16b42f4868900b20c1c2f486d70cd21a2402c92c7001203d408bc22f1b1a1a140ab8113836a052207ac5e90cd21a3c34480590d0a055c1388b8f03422e6c359899480f319a436b807900f6186a077c5a9031903a60ea80830d7a3a6a048c57501f6082c420903f10861e7c87b8687001a1b9407481ab03760242074c57501f643dc15e800f021209f40bf40d9867a29b202cc05900160bf2052c07900f615c204fcb97009634aa048c2af053a0afa037c20b10861e7c00b800f03560242035c5690ff64e0431b4059801601ac356805906160d9c01840598026011c0d5811300b201bc3d3884d0416027a02cc047035601ac08982ff06b609fc7cd8947014a016443987810df10296035804703563d4c048c13923ed01ae03583310e060bfc2a0832f0122148c27384710ad5024603580470416210c3cf86ad02ae06ac03fd04b02ea0ad2037d0e520962012035c06b00161ab4199806f0bda1ab40ab86ad01ea0652037c32700d701bc035801280df01bc0058333124e06ac8cd801280df002c19986ea80d7002c1998927035601943d3884d18c21ab40cd814a80cb412c06c40458c0640d2011c8a10b8a3802010c22300de0bd4716400b801600840968065008a06ec01187050612045c035807f1066053203fc22500c901ae010800b025a019429080230c5e045c356860700d60ca41b786870aea11ac45b88bb01de046a035c2ff00cb002c010862f00ca01fc035809080ff179c03f86ea81230084005857501f60c243178687022e249c15e815101d21ca2032c0650016008409681170006149a032c705001600840bc816a80430294700864900160194356809103523f34482832921ee15d431686a30d0e181c9db80d711ae008410640a5801602940328926821b0cf46b78ac481fb2e5c19e8a42814b002c03286eb00d706ac7a9806a813f1ddc7c5870680db15cc0368f930b3d024608b800b001e104485684ca8113461401b406b8d5a01aa038c6fd08b61bea01cc04703561e7c33e882f048a412c650402786e20612005c039004e1c14184871b0016380402f809f0d5a17b4015cad500260cf46954027822e002c700805f10ee1c1401c830900e2027c35685ed008e06ac09f4019a17e070a005c0a50072191c00580470032418c2ef4019813e1ab42f680390612045c38283590652017c038810c8017191c01c862b014a02443828309004e002c2ef80890179002e184802b0032002c17940a58e0a0e42048c70500720c24013844f012203f42a2832d268604dc37e402784e6009a048c44f0072027c07e80a501221c1408b8039061203f4052805f00e2027c35685ed08e2043602381ab10ee04fa07ec0390c56027c35685ed0612045c38281e508fa0d640608167061a095402f81ab0e92055435787cb028d00e6009809f021a03f40af8327021a017c04f919b053e1d2411692ed007101a602f86ad00260cd456a8069141504369a5801704162414421879f044a070408684c103ba19620b3c3290e0a0d62052c30906520cc405280bd005600640058e0d039e420a038c0710ded027e9a59377013e18ac03f409f822e4d2c04f82f8827f04fc74541559776302c52b8bcd054604ac98386ae828f412c7c58c2e827f09147c581ad188904e6107904b11b901ae03580128237334c7184117822e1ab408984e0822f1c1429c40878eb606dc0434115918a003a086c9ab02d22722011c5230045042e1058843002e19f441792bf1de903ee0de8ed9001d03de343827481df422481082aa81d319b483d870502ee11542a884151de1014e029819c80c7014c03140e780a61d2a072c0532435033e02990e2819b014c88340b180a6430a050c00309c101761c481b50c42066433086630b223c3c02e40979b96074a04ac0f303260aca047c2770da24ce2043c62304d901f606685e280ef27fc0758061168901ce26e875a80e31c6c31b406f844601f41108f7280db1a9c878406b816a07ca02bcb5700ce284a029c05700a61ab44a688fd00d606d40a5405780ae014c036863b0d6901b60d5806b80de01c447e8edb1229015e48a88430f663814009805380a6015c4a440539182060c029891a80af13744ab405380a6255c02b806b09b624f2035ce2500d626ac07788a480d701cc0378d9d101e1ee440587ff24663814441405791f2224c26d893501e2244c7228e0480a7255c48a88fd1c0a0a843da909500a624f428e818f11d6476c471405380de01b447e8e050f6e23043b484d2809f1714952404b8d5a017c00b938102ad010685d8352805306246094015a31a0952005c6dd038a1f22001c00b002a0aa407d8002803701ec0d7400b800618ac0298051009613640058525107a10c41f282de8017136c00a800300a601443158677101a012c005804710f2136408d829d01d222548348c20801718ac006825509b21a2428e8e47012a118426d82df008e010445782088007005415482a70cee18ac355800d09161a2426c8003022a3ad400d80290a3a1c0426d84bf1c8e11848a2800b097a011c12a864b05be1ae47dc86110dfe0106315870d03c20c143be8609202d)))) (q (q (ReplayFast.packedGroup 6 0x1340d584f1040a001c00285230d52189c87b857b010200d40128089009e0eec01e93908113189c2cd406d8af619140f48f18806b11cc3548119099a15bc2cd401b8d5a01c400f80070a46189c87b86e50af6044c00d82bd0212049407880510069006e00386e521ee15ec2ce806d054e175400d876a80db189c87b8523000e1b9408986a90af60204072805181ce0eec18c803d81c60bea003c6a90c4e43dc2bd8d7308d6035c003401f8c4e43dc03886e50d5215ec00f8d7308d6035c148803d000f083409281e7000d00f6354805101720b1c036401f80e200f40078089037a007c8a280590eb6082c421879f001e06ac09c801700de042a00fc03d001e02240de801f003a189c03886a90af6246401b82790b35022601e800f0c4e01c42bd80a101ba027404441138b8a079c0e6403d80e200f40b540dda15a042201ec62702ba00f204ec597219a42b404e40998c56093406e825280bf026482e404b8226012c001805e81431ab4050411383ea004c02f820b1086044c469406b89b23924035404b8096017c10588430f3e06cc5bf904b0025044627d8076821f007400f8217006d042e33e882f257e3dba035c01700d6042a086c05900ee082c422867d0932042c3a290e50a124ecc59940858c62148c042403b841600ea081cfff1ff613947a340fd96ca03cc5cb4007800e218a012c007004903d6003853a81e3001c15240e7800e4ab2072c00710c9038e003818a81b3001c2db40cf800e0afa066c007139902fe00392a0817b001c92340b9800e040a058c0071259027600385d88133001c38b4085800e24aa040c0070cf501e681282f680e300ec35680530356138435681570e2a3e2c7ab8c4f01e226e2029c4d901d600ec02981ab0d6a210c3cf81db1f16412c618403b80d218ec2ba80e30d5a055c038805924fe1abc420903f10861ff43cf857501c6016415e837d21ee003c31d803b15762b74086827d01fa406c0a4403b8c7615d40718059001e18b419e8d33124e00ec645407181b2313a031c51f00ed01860958f3080ab03ac029c5fb029100263c4800880a303ac23a8f930e1d00ee8b088430f660cdc01d936a80870e1c075403da1ee1b942ba848b0a4a15e40be403b8c66026200ac0eb00c20522003c6850296005400386870075001e0038687002a1a146c881fb0c1236da01dc685040207e43048d9e802b001c34386db0d0a1b5c00a86010bda3f746db803b007a363412681fd15e900f600386870db61b5c0cb808480771a1c10c81c1000e36dc6c6821b1b4d00b60d981d6802b1a14343803b005a00543048042807700f401680150d0e172c2eb8dd71bb605240fe8dc11b1a1e0c01d81e321f602746e68d6b1b9235e4201816300c5010e9d380ea807b001c00a802d1b6e172c6d680071b6a00ce1e680ea805b005400386d90d0e1b6c36b802d1b6a00f40cb803b03c607046d584311ac200cc31f403d800e00b43428d8503fe052a01dc055191900b6100802c80674cdc2018017008500b6342814a802b02040758051002a001c36c86870db61b3c34286890dae18246db8d8d03fa00f403880791b9a06fc0e48033005a014c9a3803b02420e546e0918b1af1014e2d4844b000e36dc395872d21de1ce49cf88911b3e35ac13d85d701824e846ed80bd1baa097c0a98d888067112c0038db7097a0f0c1d484c51bb200cc6ea8d7902b64aec21f812100a6367a038c0071b6e07f43438689073e107403883f3017e35aa028d3a31b82001c36d86cf0d0a462200ac01500a1027600386870db61b5c0cb82d1266e021631f81c080a303ac9d18079010a4e8c00386870db61b5c22580811b6e070404e8219078616a425e84c51bb235e40b280510bae367c0fc80b1087e37549d0861104a102c612d80cd1afa02c2028c165000e36dc36c86690cce1b6c36786d71bb6177412f844700a203941ca9073023e38da00ac055000e1a1c36d86890dae070404e8759074e107400a40858d0e1a1404286091b8102160038da90402052203cc10f079e21ba028c051191901c636c86db0d9e1b5c0918121072a02146bc40438d0a3472003c0790cce010c0038669274613142f0404380f201c402180070cce19b41748349272101e69d1807103960adc021833f05021a1c342868900f20d2416880811b9235e40ac8121142626ac0a481110416444c42487710f0a080c0da84d5214e27ca040c6850d0e0c1203cc6870d0a0c82038c6870d0a1824182817a800307dc00040438d0a1a1c30483050235001e34386850c021a1c34285ed025a37041a48dc902b21a1407a8d530cd21b3c36b813704320a3c03880b90aa6416400482e11bb63f7400381171b3e35ac6c685b30086373c1b980790c6a355a03cc26b0172455407383f310320fc4271854b1cca3762038c12d01ea04dc14782191b820d246e4815900f21b6433486670d9e1b5c2ef843300e200242308fdd000e045c6cf8d6b1b1a099c021813d019e360c39c8145010104de3438685048d04b634386850bda046e17d8dc081eb03d49c9811b1ab219a434480590d0a0a4c42187fd02ae34bc0dc8d1b01d6068492d8d3a823703d43438d4c81eb1a1c34285ed0cd21a2402c86d7258e002407a86111bb63f746cf85b30752373a08bc68705b903d6343868900b203d434786690dae4b1c1708dd50c2a) (ReplayFast.packedGroup 6 0xaec4458101269e3a3c0108a428013000c23a800910da0f9c1848631001a3b7a004c009001600c407f81f5005d002e00188250e12163c0e088a70b9605ca004c00908960f9c1d4829703de013a004c0030016032c0028709001a002434f81a50dbe081c06180408013000c006800b08ea001438486bf0c0618b410380a701860d742ba8009057900360658475081e018c14b8029011a00f2005c0cb08ea107c21084970182013c82d844b026200f40124005806203fc0018019000a20940e0800b003640d4006812700263e12006c0030032137443680030032001441281c102920cac00d9035006200448a080130046172c0268f81006a3dfa002c003206a00340a4800b0032137401880ff03ea3abc23a886d000a00440698105005d004e00a803101e6447c07e400d808a000a005c45f0026002c0068017003600c40c089f6802f000c00a801b206a179c01884dd0eb603cc48580170cc2198c14e82a1016a1294700812f100218cc0e58023105a16e465240178006005400d80f3003219bc158837d00861e743d2913b100621ac0318017104a001431692e10455005e0018699002a1c2400b8ca0801b005400d80311a0603cc64180130136003407f8eb68033004c00c800b003d006600e801b0062005400c807500f602ac05680af127e24cc48b803b00960a8401c40198006007418486990e1205040ec832d006e011c623858f0292177c077921501be006422e8d1a806f000c18481d9061a00dc00a8141016a0144873403780a2006c01880151916340c0308046803f007c0018699061200c400a801b01e624fc0ec832d0282313c00e87090b1e05242ef80ef242a037c697845d028600640148f4c803f000c00e8031206a03fc093401d8006137423a83b5083210a4001830903b20cb4384807d0b1d006e0a4806712e5004e00184dd159a000c01884dd0eb634a400a80f30026326c97887a510061294240805b06fa1c2434c80f9003602cc00e8825057a05043138575003e024c62180831a1d007600184dd006234a43ad801501e6326c97887a510061294240879d2276016c1be87090d3203e4150903500360af43138575003e42b423a82ad047208aa00dc00309ba00c46948699002a1c2407c805b06fa010c0598d0d0c5200dc00e80630036013a009c00309ba00c464d80151a521a643848a2901f2016c00980b31669015e623805d18b9015626e8002806700cc7554015802a26aa029c381001f07fc0074051806207d2027d1f308e900f601e8102809b000c70181eb011e222a01ec0350079012e18486310f92177c3e24017801a012c00b401f80c618b42ba801d057a007c21782370269012e06286fc808f018c06c403da0123d242729004805f00bc754403b8c62018c21640398356025201bc063003a109a018c4db000500168568004805f00d4755400789b2137400340278062052200fc01d00c6221c00f8111005e4cfa00dc647003600641d74017802e00340134035879203aa018c5f301d500ae1e980ea8053138c09e402789fa01da012c4ff00ed007e2808076803b0fac03b401b87da01da00cc54d00ed005e249807680270a3403b400f83f639f2006c54900ed002e23380ea8007000c02b400780060382002c62d072602a2001c00500a6000c003400580e2052407585fb00160014356860702d611ac068837d00ee0744002800d008e06ac009840700b20a4c42188f71915003600286ad0c0e052407585fb001615d40098007000a11ac6b9816f06fa06ac02c81a1052601dc42181d10f3e4a740488016801701a400380030015001e0098007038200ec421879f0292012c5d192b71941001e00281490d5a15d400781b1000e0034029820b10861e7c8258c831506146403740078292003c0d8807f0f4e213402c8005000d005e3f88064801f15d400281490d5a003c4938ba9148600340d5819b01fa3be2007c047035600140a48ba91486066c421879f056a03b44ca400d8c0e13b2003c055052500160028069000a001c005c0170031001e26c800705520a9c14e820b108240fc42188090f3e00142bd81490d5a003405286290142009c443803102660fac0058077001e04a40648013013e14941cc8f2a8033012c015400f80962e9c8ed8c1c801b00341058843000a012c65086c500710036002804b22ad001e003800f003218a42bd80b100ee14d435480810902082c002800d00b2210481f884310121e7c0258171025234a46098ac901e600a200cc57b014a029c05b821303bd0036003800f001a15ec35480850c52029429a8059017e001435680192596079c067808b0c12006c23888cd20ba17fc04c857b019a41e200dc6ad0232260a00cc57b010a148c0068629014a02f429a8339232e006c10a80cf0116006402f401b801a15ec3548081013218fc8db81e300a1003e003857b000a14d405886a901021204007801b00b2082c421879f000a012c035801304c222ca00dc20b10861e7c013400f8c5215ec03b80590416001402582db1aa1001e2bd80b10a6a082c421879f000a012c02381ab021a091447a82b4800b15ec87b862700e21aa43728005001e001c29a80bd010202c418a836f006e24648c2806d021d001e0388005053a082c421879f001e06ac0f8400580e2007c313820b10861e7c2bd86ad003600741cd80fb022a)) (q (ReplayFast.packedGroup 4 0x1cc08e400d8006052400082ef002a19bc0d1829f03622dda003c03102920c04001837d0062000400381f501fe052435e80b300ce035401a802b13d23b1c769862d090e031a003c149002a00b4006802b000600040e0803101fe1af400a8d8f1d1a001c47a808712b900360018001038200c407f82ef0d7a005400680111116003c746804911ea071c4ae400f8006000401880ff02920bbc0fa800f040241f473f4011806203fc0fa8e82801b000c00082ef002a028c00687570459003600a803100f1002600180010d7a35ca002c00300020bbc018803e8003000c384869d0d7e014401880ff0292000400281268003000c01880ff00121c2434e86bf01aa00cc75484b920aa036c05d8e8101ea0002004c0030012209400684dd1a7d0036001800b006207d407f8149104a00540da80431d02361c754400b80620c040a440098006052445385e7104a00c402883010062155c3ad80150012019c50540098086041a002c00309ba000c0028709019600240d2881b061221b41a94009800611d400481910832103420e80cb000a22841da800d03ca002c412859505c1002e1a980310576222c09d9047001500360018475001210641da88a10d3e103420e8191019602ec226844f034e04c44368031001616742ca802101ee3a3c521400b8062) (q (ReplayFast.packedGroup 2 0xc40fa830901fe05241778015000a025c02981ab034602cc6238d1b004e03a2006c01b002a0034007829f0cde02cc0218d16801f000c018800103ea05241778057002900360018015003600c400081f5000e0bbc04283b500c605840a740078006052400082ef002a00c4003800b001a290c53681b112e6) (ReplayFast.packedGroup 1 0x15417e800b0006001c184801500621c240fa800d06960004004837f00c500060018001001a1af4003862f0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34652 : (runProg 6 (evenMask 217) (s34652,get4 s34652 0) p34652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h4 h16 h28 h30 h56 h64 h76 h78 h84 h90 h93 h100 h107 h108 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u16 (R u7 (R u4 Z339 4) 7) 16)
  have u80 := (R u16 Z758 16)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34652 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,(R Z7746 u28 28),(R u1 Z4 1)⟩,⟨(R u4 Z989 4),(R Z4881 u76 76),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1936,(R Z5377 u90 90),Z1936,Z1936⟩,⟨(R (R Z2714 u84 84) u120 120),Z6911,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z3994 u76 76) u93 93),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1182,(R (R Z4974 u78 78) u93 93),Z1182,Z1182⟩,⟨Z2083,(R Z5536 u93 93),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7085 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4316 u93 93),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1469 u30 30),(R (R Z5078 u84 84) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2346 u125 125),Z5712,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 Z3291 126),(R Z7248 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u16 Z771 16),(R (R Z4757 u76 76) u84 84),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1720,(R Z5234 u93 93),Z1720,Z1720⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6271,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3505,(R Z7524 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3763,Z7785,(R u65 Z24 65)⟩,⟨Z1082,(R (R (R Z4909 u78 78) u84 84) u100 100),Z1082,Z1082⟩,⟨Z1966,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1966,Z1966⟩,⟨(R u62 Z2789 62),(R Z6961 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4052 u78 78) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z4999 u56 56) u78 78) u100 100) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2154,(R (R (R Z5574 u56 56) u93 93) u120 120),Z2154,Z2154⟩,⟨(R u121 Z3055 121),Z7121,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4486 u100 100),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1577,(R (R Z5114 u84 84) u93 93),Z1577,Z1577⟩,⟨(R u126 Z2386 126),Z5761,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3328,Z7275,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4789 u76 76) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u100 100),Z5297,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2608,Z6469,Z2608,Z2608⟩,⟨Z3566,Z7583,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1115,(R Z4932 u78 78),Z1115,Z1115⟩,⟨(R u7 Z1993 7),Z5456,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2862 117),Z7009,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4111 u56 56) u78 78) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1363 u28 28),(R Z5029 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R (R Z5614 u56 56) u120 120),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7152,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z651 u93 93),Z4588,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u16 Z1614 16),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u107 Z2433 107),Z5841,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3382,Z7337,Z3382,Z3382⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4816 u76 76) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u107 Z1808 107),(R Z5326 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2644,(R Z6562 u28 28),Z2644,Z2644⟩,⟨Z3610,Z7621,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3880,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u7 Z1141 7),(R (R Z4952 u78 78) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2031,(R (R Z5500 u56 56) u120 120),Z2031,Z2031⟩,⟨(R u57 Z2946 57),Z7048,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1386,(R (R Z5057 u84 84) u90 90),Z1386,Z1386⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z5656 u100 100),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u126 Z3209 126),Z7202,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4736 u76 76) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R Z5198 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,Z6058,Z2482,Z2482⟩,⟨Z3443,Z7387,Z3443,Z3443⟩⟩,⟨⟨(R Z942 u3 3),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R Z1897 u53 53),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2663,Z6887,Z2663,Z2663⟩,⟨Z3656,Z7699,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R Z7751 u28 28),(R u1 Z12 1)⟩,⟨Z1044,(R Z4888 u76 76),Z1044,Z1044⟩,⟨Z1949,(R Z5390 u90 90),Z1949,Z1949⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6918,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z289,(R (R Z4002 u76 76) u100 100),Z289,Z289⟩,⟨(R Z1203 u8 8),(R (R Z4979 u78 78) u100 100),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u57 Z2100 57),(R Z5545 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7090,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z496,Z4344,Z496,Z496⟩,⟨(R u126 Z1541 126),(R (R Z5086 u84 84) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2354 62),Z5726,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3303 126),(R Z7254 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u16 (R Z780 u8 8) 16),(R (R Z4767 u76 76) u84 84),(R u16 (R Z780 u8 8) 16),(R u16 (R Z780 u8 8) 16)⟩,⟨Z1729,Z5260,Z1729,Z1729⟩,⟨Z2579,Z6378,Z2579,Z2579⟩,⟨Z3519,Z7533,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3782,Z7818,(R u65 Z28 65)⟩,⟨Z1092,(R (R Z4914 u78 78) u84 84),Z1092,Z1092⟩,⟨Z1972,(R Z5420 u93 93),Z1972,Z1972⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6972 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4064 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R Z5006 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2161,(R (R (R Z5585 u56 56) u93 93) u120 120),Z2161,Z2161⟩,⟨(R u121 Z3059 121),(R Z7129 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z606,(R (R (R Z4504 u56 56) u100 100) u120 120),Z606,Z606⟩,⟨Z1586,(R (R Z5128 u84 84) u100 100),Z1586,Z1586⟩,⟨Z2401,(R (R Z5771 u56 56) u120 120),Z2401,Z2401⟩,⟨Z3341,Z7282,Z3341,Z3341⟩⟩,⟨⟨Z859,(R (R Z4794 u76 76) u90 90),Z859,Z859⟩,⟨(R Z1764 u100 100),(R (R Z5304 u56 56) u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2613,(R Z6494 u28 28),Z2613,Z2613⟩,⟨Z3572,(R Z7590 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1121,(R (R (R Z4938 u78 78) u90 90) u93 93),Z1121,Z1121⟩,⟨(R u71 Z2007 71),Z5462,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2866 117),Z7022,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4128 u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1370,(R Z5036 u78 78),Z1370,Z1370⟩,⟨(R u107 Z2226 107),Z5630,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z3182 62),Z7158,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z657,(R (R Z4663 u56 56) u120 120),Z657,Z657⟩,⟨Z1637,(R Z5172 u84 84),Z1637,Z1637⟩,⟨(R u107 Z2439 107),(R (R Z5851 u56 56) u120 120),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3388,(R Z7355 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u4 Z1822 4),(R (R Z5332 u90 90) u93 93),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2648,Z6594,Z2648,Z2648⟩,⟨Z3615,Z7637,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u8 8),Z3886,(R (R u4 (R Z166 u3 3) 4) u8 8),(R (R u4 (R Z166 u3 3) 4) u8 8)⟩,⟨(R u7 Z1148 7),(R Z4958 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2052 u8 8),(R Z5510 u93 93),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u121 Z2951 121),Z7055,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z440,(R Z4208 u100 100),Z440,Z440⟩,⟨Z1391,(R Z5062 u84 84),Z1391,Z1391⟩,⟨Z2316,(R (R (R Z5669 u56 56) u100 100) u120 120),Z2316,Z2316⟩,⟨(R Z3232 u64 64),Z7212,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4740 u76 76) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1675 1),(R Z5207 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u108 Z2497 108),Z6079,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3456,Z7496,Z3456,Z3456⟩⟩,⟨⟨Z961,(R (R (R Z4856 u56 56) u76 76) u120 120),Z961,Z961⟩,⟨(R u117 Z1903 117),(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2668,(R Z6891 u28 28),Z2668,Z2668⟩,⟨Z3668,Z7718,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3750,(R Z7757 u28 28),(R u1 Z16 1)⟩,⟨(R Z1049 u53 53),(R Z4896 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1953,(R Z5398 u90 90),Z1953,Z1953⟩,⟨(R u117 Z2761 117),Z6923,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z296,(R Z4018 u76 76),Z296,Z296⟩,⟨Z1222,(R Z4984 u78 78),Z1222,Z1222⟩,⟨(R u121 Z2119 121),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),(R Z7097 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R Z4378 u93 93),(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨Z1555,(R (R (R Z5099 u56 56) u84 84) u120 120),Z1555,Z1555⟩,⟨(R u62 Z2362 62),(R (R Z5735 u56 56) u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3318,Z7262,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z814 1),(R Z4777 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z5267,Z1743,Z1743⟩,⟨Z2585,Z6406,Z2585,Z2585⟩,⟨Z3525,Z7552,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3821,Z7834,(R u65 Z32 65)⟩,⟨Z1105,(R (R Z4921 u78 78) u90 90),Z1105,Z1105⟩,⟨Z1976,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1976,Z1976⟩,⟨(R u126 Z2818 126),Z6986,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4076 u78 78) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5011 u78 78),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 Z2173 108),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7134 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z620,Z4532,Z620,Z620⟩,⟨Z1598,(R (R Z5137 u84 84) u100 100),Z1598,Z1598⟩,⟨Z2415,(R (R Z5786 u56 56) u120 120),Z2415,Z2415⟩,⟨Z3355,Z7309,Z3355,Z3355⟩⟩,⟨⟨Z875,(R (R Z4799 u76 76) u93 93),Z875,Z875⟩,⟨Z1771,(R Z5314 u90 90),Z1771,Z1771⟩,⟨Z2629,Z6510,Z2629,Z2629⟩,⟨Z3589,(R Z7595 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1126,(R (R Z4942 u78 78) u90 90),Z1126,Z1126⟩,⟨(R u71 Z2016 71),Z5472,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2938 57),Z7037,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4144 u84 84) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1375,(R Z5041 u78 78),Z1375,Z1375⟩,⟨(R u107 Z2233 107),Z5636,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3201 126),Z7164,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4698 u56 56) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1650,(R Z5181 u84 84),Z1650,Z1650⟩,⟨(R u107 Z2444 107),(R (R Z5861 u56 56) u120 120),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3415,Z7364,Z3415,Z3415⟩⟩,⟨⟨Z922,(R Z4828 u76 76),Z922,Z922⟩,⟨(R u4 Z1831 4),(R (R Z5339 u90 90) u93 93),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2655,Z6653,Z2655,Z2655⟩,⟨Z3633,Z7667,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3975 u76 76) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R Z4965 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2058,(R (R (R Z5518 u56 56) u93 93) u120 120),Z2058,Z2058⟩,⟨(R u121 Z2956 121),Z7060,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z456,(R Z4264 u90 90),Z456,Z456⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5067 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2321,(R (R (R Z5690 u56 56) u100 100) u120 120),Z2321,Z2321⟩,⟨Z3247,Z7221,Z3247,Z3247⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4746 u76 76) u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),Z5214,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2521 57),Z6149,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3471,Z7506,Z3471,Z3471⟩⟩,⟨⟨(R Z968 u84 84),(R Z4861 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1919,(R Z5366 u90 90),Z1919,Z1919⟩,⟨Z2675,Z6895,Z2675,Z2675⟩,⟨Z3677,(R Z7734 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3757,Z7770,(R u65 Z20 65)⟩,⟨Z1076,(R (R (R Z4905 u78 78) u84 84) u90 90),Z1076,Z1076⟩,⟨Z1961,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1961,Z1961⟩,⟨(R (R u117 Z2769 117) u125 125),Z6927,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4038 u56 56) u76 76) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4989 u78 78),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),(R Z5567 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3045 121),Z7104,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4422 u100 100),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1566,(R (R Z5105 u84 84) u93 93),Z1566,Z1566⟩,⟨(R u62 Z2368 62),Z5742,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3322,Z7269,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4785 u76 76) u90 90) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,Z5276,Z1756,Z1756⟩,⟨Z2596,Z6425,Z2596,Z2596⟩,⟨Z3547,(R Z7568 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3830,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1109,(R Z4927 u78 78),Z1109,Z1109⟩,⟨(R u7 Z1986 7),(R (R Z5440 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6995 u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4092 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1352,(R Z5016 u78 78),Z1352,Z1352⟩,⟨(R u108 (R u107 Z2217 107) 108),(R (R Z5605 u56 56) u120 120),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u108 Z3114 108),Z7139,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z638,Z4564,Z638,Z638⟩,⟨(R Z1603 u93 93),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2426 u43 43),(R (R Z5820 u56 56) u120 120),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3373,Z7325,Z3373,Z3373⟩⟩,⟨⟨Z887,(R (R (R Z4810 u56 56) u76 76) u120 120),Z887,Z887⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z5320 u90 90),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2635,(R Z6538 u28 28),Z2635,Z2635⟩,⟨Z3596,Z7612,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3876,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z4947 u78 78) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R (R Z5491 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2942 57),(R Z7043 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4160 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1379,(R (R (R Z5048 u56 56) u78 78) u120 120),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R Z5644 u56 56) u120 120),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3205 126),Z7180,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z4724 u56 56) u120 120),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R Z1656 u80 80),(R (R (R Z5191 u56 56) u84 84) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u16 Z2458 16),Z5947,(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3427,Z7378,Z3427,Z3427⟩⟩,⟨⟨Z935,(R (R (R Z4835 u56 56) u76 76) u120 120),Z935,Z935⟩,⟨Z1871,(R Z5344 u90 90),Z1871,Z1871⟩,⟨Z2659,Z6702,Z2659,Z2659⟩,⟨Z3645,(R Z7689 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3984 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z4969 u78 78) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u121 Z2963 121),Z7065,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z462,(R Z4283 u90 90),Z462,Z462⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5072 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2336,(R (R (R Z5705 u56 56) u100 100) u120 120),Z2336,Z2336⟩,⟨(R Z3258 u125 125),Z7240,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u16 Z761 16),(R (R Z4751 u76 76) u84 84),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨(R u65 Z1703 65),Z5221,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z6226,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3498,Z7516,Z3498,Z3498⟩⟩,⟨⟨(R u4 Z976 4),(R Z4866 u76 76),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1930,(R Z5372 u90 90),Z1930,Z1930⟩,⟨Z2682,Z6900,Z2682,Z2682⟩,⟨Z3696,(R Z7741 u28 28),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R Z7747 u28 28),(R u1 Z5 1)⟩,⟨(R Z992 u28 28),(R Z4883 u76 76),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1937,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1937,Z1937⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6912,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z3995 u76 76) u93 93),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1184,(R (R (R (R Z4976 u56 56) u78 78) u93 93) u120 120),Z1184,Z1184⟩,⟨(R u57 Z2089 57),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7087,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4322 u100 100),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1470 u30 30),(R (R Z5080 u84 84) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2347 u125 125),(R (R Z5714 u56 56) u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u126 Z3293 126),(R Z7249 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u16 Z774 16),(R (R Z4761 u76 76) u84 84),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1723,(R (R Z5244 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6286,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3506,(R Z7525 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3776,Z7798,(R u65 Z25 65)⟩,⟨Z1083,(R (R Z4910 u78 78) u84 84),Z1083,Z1083⟩,⟨Z1968,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1968,Z1968⟩,⟨(R u62 Z2790 62),Z6964,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4058 u78 78) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),(R Z5002 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2157 u44 44),(R Z5576 u93 93),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7122,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4490 u100 100),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1578,(R Z5120 u84 84),Z1578,Z1578⟩,⟨(R u126 Z2388 126),Z5762,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3333,Z7276,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4791 u76 76) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1761 u100 100),(R (R Z5300 u56 56) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2610,Z6470,Z2610,Z2610⟩,⟨Z3568,Z7586,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1116,(R (R (R Z4934 u56 56) u78 78) u120 120),Z1116,Z1116⟩,⟨(R u7 Z1995 7),Z5457,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2863 117),Z7010,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4112 u56 56) u78 78) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1364 u28 28),(R Z5030 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5615,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7153,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u16 Z653 16),Z4624,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5156 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2435,Z5842,Z2435,Z2435⟩,⟨Z3384,Z7346,Z3384,Z3384⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4818 u76 76) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1814 u100 100),(R (R Z5327 u90 90) u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2645,Z6577,Z2645,Z2645⟩,⟨Z3611,Z7622,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u8 8),Z3881,(R (R u4 (R Z162 u3 3) 4) u8 8),(R (R u4 (R Z162 u3 3) 4) u8 8)⟩,⟨(R u7 Z1143 7),(R Z4953 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2032,(R (R Z5506 u56 56) u120 120),Z2032,Z2032⟩,⟨(R u57 Z2947 57),Z7050,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,(R Z5058 u84 84),Z1388,Z1388⟩,⟨Z2295,(R (R (R Z5660 u56 56) u100 100) u120 120),Z2295,Z2295⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7204,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4737 u76 76) u78 78) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R Z5201 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2485 108),Z6074,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3445,Z7490,Z3445,Z3445⟩⟩,⟨⟨(R Z943 u3 3),(R (R Z4847 u76 76) u100 100),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1899,(R Z5350 u90 90),Z1899,Z1899⟩,⟨Z2664,Z6888,Z2664,Z2664⟩,⟨Z3661,Z7706,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,(R Z7752 u28 28),(R u1 Z13 1)⟩,⟨(R Z1046 u53 53),(R (R (R Z4891 u56 56) u76 76) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1950,(R Z5391 u90 90),Z1950,Z1950⟩,⟨(R u117 Z2748 117),Z6919,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z292,(R (R Z4004 u76 76) u100 100),Z292,Z292⟩,⟨(R (R Z1205 u8 8) u56 56),(R Z4980 u78 78),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3018,Z7092,Z3018,Z3018⟩⟩,⟨⟨Z499,(R (R Z4360 u56 56) u120 120),Z499,Z499⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R Z5087 u84 84) u90 90),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u62 Z2356 62),(R (R Z5729 u56 56) u120 120),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3306 126),(R Z7255 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u16 (R Z782 u8 8) 16),(R (R Z4768 u76 76) u90 90),(R u16 (R Z782 u8 8) 16),(R u16 (R Z782 u8 8) 16)⟩,⟨Z1734,Z5261,Z1734,Z1734⟩,⟨Z2581,Z6379,Z2581,Z2581⟩,⟨Z3521,Z7540,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3783,Z7820,(R u65 Z29 65)⟩,⟨Z1095,(R (R Z4915 u78 78) u84 84),Z1095,Z1095⟩,⟨Z1973,(R Z5421 u93 93),Z1973,Z1973⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6976,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4068 u78 78) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5007 u78 78),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2162 u44 44),(R Z5586 u93 93),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7130 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z609,Z4516,Z609,Z609⟩,⟨Z1588,(R (R Z5132 u84 84) u100 100),Z1588,Z1588⟩,⟨Z2403,(R (R Z5776 u56 56) u120 120),Z2403,Z2403⟩,⟨Z3351,Z7284,Z3351,Z3351⟩⟩,⟨⟨Z864,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z864,Z864⟩,⟨Z1765,(R (R Z5310 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2619,Z6502,Z2619,Z2619⟩,⟨Z3574,(R Z7591 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1123,(R (R Z4939 u78 78) u90 90),Z1123,Z1123⟩,⟨(R u71 Z2010 71),Z5466,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2868,Z7024,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z392 1),(R Z4131 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,(R Z5037 u78 78),Z1372,Z1372⟩,⟨(R u107 Z2228 107),Z5631,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z3191 62),Z7160,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z659,Z4672,Z659,Z659⟩,⟨Z1639,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1639,Z1639⟩,⟨(R u107 Z2440 107),Z5852,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3390,(R Z7356 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z917,(R (R Z4824 u76 76) u93 93),Z917,Z917⟩,⟨Z1824,(R (R Z5333 u90 90) u93 93),Z1824,Z1824⟩,⟨Z2649,Z6602,Z2649,Z2649⟩,⟨Z3616,(R Z7646 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z194,(R Z3895 u76 76),Z194,Z194⟩,⟨(R u7 Z1149 7),(R Z4959 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5511 u93 93),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u121 Z2952 121),Z7056,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z450,(R (R Z4243 u56 56) u120 120),Z450,Z450⟩,⟨Z1392,(R Z5063 u84 84),Z1392,Z1392⟩,⟨Z2318,(R Z5680 u100 100),Z2318,Z2318⟩,⟨(R Z3233 u64 64),Z7213,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4741 u76 76) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),(R Z5208 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2504 u80 80),Z6094,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3458,Z7499,Z3458,Z3458⟩⟩,⟨⟨(R Z964 u84 84),(R Z4857 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u117 Z1905 117),(R (R Z5362 u90 90) u100 100),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2669,Z6892,Z2669,Z2669⟩,⟨Z3670,Z7720,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3753,(R Z7758 u28 28),(R u1 Z17 1)⟩,⟨(R u117 Z1053 117),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1954,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1954,Z1954⟩,⟨(R u117 Z2764 117),Z6924,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4019 u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1229 u84 84),(R Z4985 u78 78),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5564 u93 93),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3029 57),Z7100,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z4391 u93 93),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1557,(R Z5101 u84 84),Z1557,Z1557⟩,⟨(R u62 Z2364 62),Z5736,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3319,Z7265,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z817 1),(R Z4778 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,Z5269,Z1744,Z1744⟩,⟨Z2586,(R Z6409 u28 28),Z2586,Z2586⟩,⟨Z3531,Z7554,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,Z7841,(R u65 Z33 65)⟩,⟨Z1106,(R Z4922 u78 78),Z1106,Z1106⟩,⟨Z1977,(R Z5429 u93 93),Z1977,Z1977⟩,⟨Z2825,(R Z6992 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),(R Z4082 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1312 u28 28),(R Z5013 u78 78),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 Z2175 108),Z5598,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7135 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z621,(R (R Z4544 u56 56) u120 120),Z621,Z621⟩,⟨(R Z1600 u93 93),(R Z5138 u84 84),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2417,(R (R Z5787 u56 56) u120 120),Z2417,Z2417⟩,⟨Z3357,Z7313,Z3357,Z3357⟩⟩,⟨⟨Z877,(R Z4800 u76 76),Z877,Z877⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z5316 u90 90),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨Z2632,Z6511,Z2632,Z2632⟩,⟨Z3591,(R Z7596 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1127,(R (R Z4944 u78 78) u90 90),Z1127,Z1127⟩,⟨(R u71 Z2018 71),(R (R Z5485 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),Z7039,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4146 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1376,(R Z5042 u78 78),Z1376,Z1376⟩,⟨(R u107 Z2234 107),Z5637,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3202 126),Z7165,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z705,(R (R Z4699 u56 56) u120 120),Z705,Z705⟩,⟨(R Z1653 u80 80),(R Z5182 u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u107 Z2446 107),(R (R Z5866 u56 56) u120 120),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3422,Z7370,Z3422,Z3422⟩⟩,⟨⟨Z924,(R Z4830 u76 76),Z924,Z924⟩,⟨(R u4 Z1834 4),(R (R Z5340 u90 90) u100 100),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2656,Z6655,Z2656,Z2656⟩,⟨Z3635,Z7673,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3976 u76 76) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z4966 u78 78) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,(R Z5519 u93 93),Z2071,Z2071⟩,⟨(R u121 Z2957 121),Z7061,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z459,(R (R Z4266 u90 90) u100 100),Z459,Z459⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5068 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2323,(R Z5692 u100 100),Z2323,Z2323⟩,⟨Z3254,Z7222,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z4748 u56 56) u76 76) u78 78) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),Z5216,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),Z6151,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3472,(R Z7512 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z969,(R Z4862 u76 76),Z969,Z969⟩,⟨Z1924,(R Z5367 u90 90),Z1924,Z1924⟩,⟨Z2676,Z6896,Z2676,Z2676⟩,⟨Z3689,(R Z7735 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,Z7776,(R u65 Z21 65)⟩,⟨Z1077,(R (R Z4906 u78 78) u84 84),Z1077,Z1077⟩,⟨Z1962,(R Z5406 u90 90),Z1962,Z1962⟩,⟨(R (R u117 Z2770 117) u125 125),Z6930,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4042 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4990 u78 78),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3046 121),Z7105,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4459 u56 56) u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1568,(R (R Z5107 u84 84) u93 93),Z1568,Z1568⟩,⟨(R u126 Z2377 126),(R (R Z5744 u56 56) u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3323,Z7270,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4786 u76 76) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,(R (R Z5289 u56 56) u120 120),Z1757,Z1757⟩,⟨Z2599,Z6426,Z2599,Z2599⟩,⟨Z3550,Z7572,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3833,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1110,(R Z4929 u78 78),Z1110,Z1110⟩,⟨(R u7 Z1987 7),Z5441,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6996 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4096 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R (R (R Z5018 u56 56) u78 78) u120 120),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5606,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3115,Z7145,Z3115,Z3115⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4568,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1604,(R Z5147 u84 84),Z1604,Z1604⟩,⟨(R Z2427 u43 43),(R (R Z5829 u56 56) u120 120),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3375,Z7326,Z3375,Z3375⟩⟩,⟨⟨Z897,(R Z4812 u76 76),Z897,Z897⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z5321 u90 90),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2640,(R Z6545 u28 28),Z2640,Z2640⟩,⟨Z3606,Z7616,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3877,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z4949 u56 56) u78 78) u90 90) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z5494,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2943 57),Z7045,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4162 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1381,(R (R (R Z5054 u56 56) u78 78) u120 120),Z1381,Z1381⟩,⟨(R u108 (R u107 Z2271 107) 108),(R (R Z5650 u56 56) u120 120),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3206 126),Z7181,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R (R Z4733 u76 76) u78 78) u84 84),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R Z1657 u80 80),(R Z5193 u90 90),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u16 Z2463 16),Z6029,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3428,Z7383,Z3428,Z3428⟩⟩,⟨⟨(R Z938 u3 3),(R Z4836 u76 76),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1893,(R Z5345 u90 90),Z1893,Z1893⟩,⟨Z2660,Z6710,Z2660,Z2660⟩,⟨Z3647,(R Z7690 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3986 u76 76) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z4971 u78 78) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2080 u120 120),(R Z5532 u93 93),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7066,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4288 u90 90),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5073 u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2342 u125 125),(R (R (R Z5706 u56 56) u100 100) u120 120),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R Z3259 u125 125),Z7242,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u16 Z764 16),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u16 Z764 16),(R u16 Z764 16)⟩,⟨Z1706,(R Z5224 u93 93),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6266,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3500,Z7520,Z3500,Z3500⟩⟩,⟨⟨(R u4 Z980 4),(R Z4867 u76 76),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1931,(R Z5374 u90 90),Z1931,Z1931⟩,⟨Z2686,Z6904,Z2686,Z2686⟩,⟨Z3707,(R Z7742 u28 28),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,(R Z7748 u28 28),(R u1 Z6 1)⟩,⟨Z1023,(R (R (R Z4886 u56 56) u76 76) u120 120),Z1023,Z1023⟩,⟨Z1945,(R Z5380 u90 90),Z1945,Z1945⟩,⟨(R (R Z2716 u84 84) u100 100),Z6914,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z3996 u76 76) u93 93),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1187,(R (R Z4977 u78 78) u93 93),Z1187,Z1187⟩,⟨(R u57 Z2091 57),(R Z5543 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7088,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z4332,(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R Z1471 u30 30),(R (R Z5081 u84 84) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2348,Z5716,Z2348,Z2348⟩,⟨(R u126 Z3294 126),(R Z7251 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u16 Z777 16),(R (R Z4762 u76 76) u84 84),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1724,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1724,Z1724⟩,⟨Z2560,Z6358,Z2560,Z2560⟩,⟨Z3512,(R Z7526 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3778,Z7801,(R u65 Z26 65)⟩,⟨Z1086,(R (R Z4911 u78 78) u84 84),Z1086,Z1086⟩,⟨Z1969,(R Z5417 u90 90),Z1969,Z1969⟩,⟨(R u62 Z2792 62),Z6965,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4059 u78 78) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1253 57),(R Z5004 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2159 u44 44),(R (R (R Z5578 u56 56) u93 93) u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 Z3057 121),Z7123,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z599,(R Z4494 u100 100),Z599,Z599⟩,⟨Z1579,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1579,Z1579⟩,⟨(R u126 Z2391 126),(R (R Z5765 u56 56) u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3337,Z7278,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4792 u76 76) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u100 100),Z5301,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2611,Z6471,Z2611,Z2611⟩,⟨Z3569,(R Z7588 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1118,(R Z4936 u78 78),Z1118,Z1118⟩,⟨(R u7 Z1996 7),Z5458,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2864 117),Z7016,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z4124 u84 84),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1368,(R (R (R Z5033 u56 56) u78 78) u120 120),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5616,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7155,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u16 Z654 16),(R (R Z4640 u56 56) u120 120),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1633,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1633,Z1633⟩,⟨Z2437,Z5846,Z2437,Z2437⟩,⟨Z3385,Z7347,Z3385,Z3385⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4819 u76 76) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1819,(R (R Z5329 u90 90) u93 93),Z1819,Z1819⟩,⟨Z2646,Z6578,Z2646,Z2646⟩,⟨Z3613,Z7625,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u8 8),Z3882,(R (R u4 (R Z163 u3 3) 4) u8 8),(R (R u4 (R Z163 u3 3) 4) u8 8)⟩,⟨(R u7 Z1145 7),(R Z4955 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2035,(R (R Z5507 u56 56) u120 120),Z2035,Z2035⟩,⟨(R u57 Z2948 57),Z7051,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,(R (R Z5059 u84 84) u93 93),Z1389,Z1389⟩,⟨Z2310,(R Z5662 u100 100),Z2310,Z2310⟩,⟨Z3211,Z7209,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4738 u76 76) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2488,Z6077,Z2488,Z2488⟩,⟨Z3446,(R Z7491 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z956,(R (R Z4848 u76 76) u100 100),Z956,Z956⟩,⟨(R u117 Z1900 117),(R Z5351 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2665,Z6889,Z2665,Z2665⟩,⟨Z3663,Z7712,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R Z7754 u28 28),(R u1 Z14 1)⟩,⟨(R Z1047 u53 53),(R Z4892 u76 76),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1951,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1951,Z1951⟩,⟨(R u117 Z2757 117),Z6920,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4010 u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1207 u8 8) u56 56),(R Z4981 u78 78),(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,⟨(R u121 Z2115 121),(R Z5550 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3019 57),Z7093,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z514 u3 3),(R Z4372 u93 93),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1553,(R Z5096 u84 84),Z1553,Z1553⟩,⟨(R u62 Z2358 62),Z5732,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R Z3315 u120 120),Z7259,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u16 (R Z783 u8 8) 16),(R (R Z4770 u76 76) u93 93),(R u16 (R Z783 u8 8) 16),(R u16 (R Z783 u8 8) 16)⟩,⟨Z1735,Z5262,Z1735,Z1735⟩,⟨Z2582,Z6394,Z2582,Z2582⟩,⟨Z3522,Z7546,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,Z7822,(R u65 Z30 65)⟩,⟨(R Z1098 u30 30),(R (R (R (R Z4918 u56 56) u78 78) u84 84) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1974,(R Z5424 u93 93),Z1974,Z1974⟩,⟨(R u126 Z2815 126),(R Z6982 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4072 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1296,(R (R (R Z5009 u56 56) u78 78) u120 120),Z1296,Z1296⟩,⟨(R u108 Z2164 108),(R Z5591 u100 100),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3071,(R Z7131 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z615,Z4524,Z615,Z615⟩,⟨Z1589,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),Z1589,Z1589⟩,⟨Z2404,Z5778,Z2404,Z2404⟩,⟨Z3352,Z7285,Z3352,Z3352⟩⟩,⟨⟨Z866,(R (R Z4797 u76 76) u90 90),Z866,Z866⟩,⟨Z1766,(R (R Z5311 u56 56) u120 120),Z1766,Z1766⟩,⟨Z2620,Z6506,Z2620,Z2620⟩,⟨Z3575,(R Z7592 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1124,(R (R (R Z4940 u78 78) u90 90) u100 100),Z1124,Z1124⟩,⟨(R u71 Z2012 71),Z5467,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2869,Z7025,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4136 u84 84) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,(R (R (R Z5039 u56 56) u78 78) u120 120),Z1373,Z1373⟩,⟨(R u107 Z2230 107),Z5632,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7161,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z4683 u56 56) u120 120),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1641,(R Z5178 u84 84),Z1641,Z1641⟩,⟨Z2441,(R (R Z5854 u56 56) u120 120),Z2441,Z2441⟩,⟨Z3412,(R Z7357 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z918,(R (R Z4825 u76 76) u93 93),Z918,Z918⟩,⟨(R u4 Z1825 4),(R (R Z5334 u90 90) u93 93),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2651,Z6622,Z2651,Z2651⟩,⟨Z3619,Z7654,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3903 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z5513 u93 93),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u121 Z2953 121),(R Z7058 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z452,(R (R Z4244 u56 56) u120 120),Z452,Z452⟩,⟨Z1393,(R Z5065 u84 84),Z1393,Z1393⟩,⟨Z2319,(R (R (R Z5684 u56 56) u100 100) u120 120),Z2319,Z2319⟩,⟨(R Z3234 u64 64),(R Z7217 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4743 u76 76) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),Z5211,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,(R Z6130 u28 28),Z2507,Z2507⟩,⟨Z3469,Z7501,Z3469,Z3469⟩⟩,⟨⟨(R Z966 u84 84),(R Z4858 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1911 117),(R Z5363 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2670,Z6893,Z2670,Z2670⟩,⟨Z3672,Z7721,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3754,(R Z7760 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨(R u117 Z1056 117),(R Z4903 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1955,(R Z5401 u90 90),Z1955,Z1955⟩,⟨(R (R u117 Z2766 117) u125 125),Z6925,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4020 u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4986 u78 78),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5565 u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3031 57),Z7101,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z531,(R (R (R Z4411 u56 56) u93 93) u120 120),Z531,Z531⟩,⟨Z1560,(R (R Z5102 u84 84) u93 93),Z1560,Z1560⟩,⟨(R u62 Z2365 62),Z5737,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3320,Z7266,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,Z5271,Z1746,Z1746⟩,⟨Z2589,(R Z6410 u28 28),Z2589,Z2589⟩,⟨Z3545,Z7556,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1107,(R (R Z4923 u78 78) u93 93),Z1107,Z1107⟩,⟨(R u7 Z1981 7),Z5433,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2842,(R Z6993 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z329 71),(R Z4083 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5014 u78 78),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 Z2177 108),Z5600,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7136 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z623,Z4559,Z623,Z623⟩,⟨(R Z1601 u93 93),(R Z5141 u84 84),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2423 u43 43),Z5788,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3359,Z7314,Z3359,Z3359⟩⟩,⟨⟨Z879,(R Z4803 u76 76),Z879,Z879⟩,⟨(R Z1788 u3 3),(R Z5317 u90 90),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2633,Z6514,Z2633,Z2633⟩,⟨Z3593,Z7599,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1128,(R (R Z4945 u78 78) u90 90),Z1128,Z1128⟩,⟨(R u71 Z2019 71),Z5487,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),Z7040,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4150 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1377,(R (R (R Z5044 u56 56) u78 78) u120 120),Z1377,Z1377⟩,⟨(R u107 Z2235 107),(R (R Z5640 u56 56) u120 120),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3203 126),Z7170,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z4700 u56 56) u120 120),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1654,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1654,Z1654⟩,⟨Z2451,(R (R Z5867 u56 56) u120 120),Z2451,Z2451⟩,⟨Z3424,Z7371,Z3424,Z3424⟩⟩,⟨⟨Z926,(R Z4831 u76 76),Z926,Z926⟩,⟨(R u4 Z1837 4),(R Z5341 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2657,Z6666,Z2657,Z2657⟩,⟨Z3642,Z7675,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3978 u76 76) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z4967 u78 78) u93 93) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5520 u93 93),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u121 Z2961 121),Z7062,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z460,(R Z4274 u90 90),Z460,Z460⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2332,(R (R (R Z5695 u56 56) u100 100) u120 120),Z2332,Z2332⟩,⟨Z3255,Z7224,Z3255,Z3255⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4749 u76 76) u78 78),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1700 65),Z5217,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6162,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3489,Z7513,Z3489,Z3489⟩⟩,⟨⟨Z971,(R Z4863 u76 76),Z971,Z971⟩,⟨Z1925,(R Z5368 u90 90),Z1925,Z1925⟩,⟨Z2680,Z6898,Z2680,Z2680⟩,⟨Z3690,(R Z7736 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,Z7782,(R u65 Z22 65)⟩,⟨Z1079,(R (R (R Z4907 u78 78) u84 84) u93 93),Z1079,Z1079⟩,⟨Z1963,(R Z5407 u90 90),Z1963,Z1963⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6949 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4046 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,(R (R Z4991 u78 78) u100 100),Z1235,Z1235⟩,⟨Z2136,(R Z5570 u93 93),Z2136,Z2136⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7112,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u16 Z547 16),Z4467,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1569,(R (R Z5109 u84 84) u93 93),Z1569,Z1569⟩,⟨(R u126 Z2380 126),(R (R Z5750 u56 56) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3325,Z7272,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,Z5292,Z1758,Z1758⟩,⟨Z2602,Z6427,Z2602,Z2602⟩,⟨Z3563,(R Z7578 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3835,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1113,(R Z4930 u78 78),Z1113,Z1113⟩,⟨(R u7 Z1990 7),(R (R (R Z5451 u56 56) u100 100) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2850 u56 56),(R Z6999 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4100 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1359,(R Z5019 u78 78),Z1359,Z1359⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5609,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u108 Z3117 108),Z7147,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4579 u56 56) u120 120),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1605 u93 93),(R Z5149 u84 84),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u107 Z2428 107),(R (R Z5836 u56 56) u120 120),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3376,(R Z7333 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z909,(R (R Z4813 u76 76) u93 93),Z909,Z909⟩,⟨(R u107 Z1802 107),(R Z5322 u90 90),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2642,(R Z6547 u28 28),Z2642,Z2642⟩,⟨Z3608,Z7618,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3878,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z4950 u78 78) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2024,(R (R Z5496 u56 56) u120 120),Z2024,Z2024⟩,⟨(R u57 Z2944 57),Z7046,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4170 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,(R (R (R Z5055 u56 56) u78 78) u120 120),Z1384,Z1384⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5652,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3207 126),Z7182,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4734 u76 76) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1658 u80 80),(R (R Z5194 u90 90) u93 93),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u16 Z2469 16),Z6030,(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3430,Z7385,Z3430,Z3430⟩⟩,⟨⟨(R Z940 u3 3),(R Z4837 u76 76),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z1894 u53 53),(R Z5346 u90 90),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2661,Z6884,Z2661,Z2661⟩,⟨Z3649,(R Z7691 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z247,(R (R Z3988 u76 76) u90 90),Z247,Z247⟩,⟨(R u71 Z1174 71),(R (R Z4972 u78 78) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5534 u93 93),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7082,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R (R Z4303 u56 56) u90 90) u120 120),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1461,(R (R (R Z5074 u84 84) u90 90) u93 93),Z1461,Z1461⟩,⟨(R Z2344 u125 125),Z5710,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R Z3260 u125 125),Z7243,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u16 Z768 16),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1712,(R Z5229 u93 93),Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z6269,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3501,(R Z7522 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u4 Z982 4),(R Z4876 u76 76),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1934,(R Z5375 u90 90),Z1934,Z1934⟩,⟨Z2694,Z6906,Z2694,Z2694⟩,⟨Z3708,(R Z7743 u28 28),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R Z7749 u28 28),(R u1 Z7 1)⟩,⟨Z1025,(R Z4887 u76 76),Z1025,Z1025⟩,⟨Z1946,(R Z5381 u90 90),Z1946,Z1946⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6915,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z285,(R Z4000 u76 76),Z285,Z285⟩,⟨Z1193,(R (R Z4978 u78 78) u93 93),Z1193,Z1193⟩,⟨(R u57 Z2093 57),(R Z5544 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7089,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z493,Z4340,Z493,Z493⟩,⟨(R Z1472 u30 30),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2351 62),Z5725,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3302 126),(R Z7252 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u16 (R Z779 u8 8) 16),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u16 (R Z779 u8 8) 16),(R u16 (R Z779 u8 8) 16)⟩,⟨Z1726,Z5258,Z1726,Z1726⟩,⟨Z2566,Z6377,Z2566,Z2566⟩,⟨Z3517,(R Z7529 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3780,Z7810,(R u65 Z27 65)⟩,⟨Z1088,(R (R Z4913 u78 78) u84 84),Z1088,Z1088⟩,⟨Z1971,(R Z5418 u93 93),Z1971,Z1971⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6966,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4060 u78 78) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R Z5005 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2160 u44 44),(R (R (R Z5584 u56 56) u93 93) u120 120),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7128 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z605,(R (R (R Z4502 u56 56) u100 100) u120 120),Z605,Z605⟩,⟨Z1585,(R (R Z5127 u84 84) u100 100),Z1585,Z1585⟩,⟨(R Z2396 u78 78),Z5769,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3339,Z7280,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4793 u76 76) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,Z5302,Z1763,Z1763⟩,⟨Z2612,Z6486,Z2612,Z2612⟩,⟨Z3570,(R Z7589 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1119,(R (R Z4937 u78 78) u90 90),Z1119,Z1119⟩,⟨(R u7 Z1997 7),(R (R Z5461 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2865 117),Z7020,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z387,(R (R Z4126 u84 84) u90 90),Z387,Z387⟩,⟨Z1369,(R Z5034 u78 78),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2225 107) 108),(R (R Z5629 u56 56) u120 120),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u62 Z3181 62),Z7156,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u16 Z656 16),Z4652,(R u16 Z656 16),(R u16 Z656 16)⟩,⟨Z1634,(R Z5171 u84 84),Z1634,Z1634⟩,⟨(R u107 Z2438 107),(R (R Z5850 u56 56) u120 120),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3386,(R Z7354 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4820 u76 76) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1821,(R (R Z5330 u90 90) u93 93),Z1821,Z1821⟩,⟨Z2647,Z6579,Z2647,Z2647⟩,⟨Z3614,(R Z7633 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u8 8),Z3883,(R (R u4 (R Z164 u3 3) 4) u8 8),(R (R u4 (R Z164 u3 3) 4) u8 8)⟩,⟨(R u7 Z1146 7),(R Z4956 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,Z5508,Z2041,Z2041⟩,⟨(R u121 Z2949 121),Z7054,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z436,(R Z4182 u84 84),Z436,Z436⟩,⟨Z1390,(R (R Z5061 u84 84) u100 100),Z1390,Z1390⟩,⟨Z2313,(R Z5665 u100 100),Z2313,Z2313⟩,⟨Z3231,Z7210,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4739 u76 76) u78 78) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1674 1),(R Z5206 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u108 Z2491 108),Z6078,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3447,Z7495,Z3447,Z3447⟩⟩,⟨⟨Z958,(R Z4853 u76 76),Z958,Z958⟩,⟨Z1902,(R (R Z5356 u90 90) u100 100),Z1902,Z1902⟩,⟨Z2666,Z6890,Z2666,Z2666⟩,⟨Z3665,Z7716,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,(R Z7756 u28 28),(R u1 Z15 1)⟩,⟨(R Z1048 u53 53),(R (R (R Z4895 u56 56) u76 76) u120 120),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1952,(R Z5397 u90 90),Z1952,Z1952⟩,⟨(R u117 Z2758 117),(R Z6922 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4012 u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1210,(R Z4983 u78 78),Z1210,Z1210⟩,⟨(R u121 Z2117 121),(R Z5560 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),Z7096,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R (R Z4376 u93 93) u100 100),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1554,(R Z5097 u84 84),Z1554,Z1554⟩,⟨(R u62 Z2360 62),Z5733,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3317,Z7260,Z3317,Z3317⟩⟩,⟨⟨Z811,(R Z4774 u76 76),Z811,Z811⟩,⟨Z1738,(R (R Z5265 u56 56) u120 120),Z1738,Z1738⟩,⟨Z2584,Z6395,Z2584,Z2584⟩,⟨Z3524,Z7550,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3818,Z7825,(R u65 Z31 65)⟩,⟨Z1103,(R (R Z4920 u78 78) u84 84),Z1103,Z1103⟩,⟨Z1975,(R Z5425 u93 93),Z1975,Z1975⟩,⟨(R u126 Z2816 126),Z6985,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4074 u78 78) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5010 u78 78),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 Z2166 108),(R Z5592 u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7132 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z618,Z4528,Z618,Z618⟩,⟨Z1597,(R (R Z5136 u84 84) u100 100),Z1597,Z1597⟩,⟨Z2411,(R (R Z5780 u56 56) u120 120),Z2411,Z2411⟩,⟨Z3353,Z7290,Z3353,Z3353⟩⟩,⟨⟨Z873,(R (R Z4798 u76 76) u90 90),Z873,Z873⟩,⟨Z1768,(R (R Z5313 u90 90) u93 93),Z1768,Z1768⟩,⟨Z2623,Z6509,Z2623,Z2623⟩,⟨Z3579,(R Z7594 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1125,(R (R Z4941 u78 78) u90 90),Z1125,Z1125⟩,⟨(R u71 Z2013 71),(R (R Z5470 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2876 u120 120),Z7026,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4142 u84 84) u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1374,(R Z5040 u78 78),Z1374,Z1374⟩,⟨(R u107 Z2232 107),(R (R Z5635 u56 56) u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3200 126),Z7162,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u16 Z665 16),(R (R Z4684 u56 56) u120 120),(R u16 Z665 16),(R u16 Z665 16)⟩,⟨Z1643,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1643,Z1643⟩,⟨Z2443,(R (R Z5860 u56 56) u120 120),Z2443,Z2443⟩,⟨Z3413,(R Z7360 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z919,(R Z4827 u76 76),Z919,Z919⟩,⟨(R u4 Z1828 4),(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2652,Z6646,Z2652,Z2652⟩,⟨Z3620,Z7661,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3974 u76 76) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R Z4964 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z5514 u93 93),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u121 Z2955 121),Z7059,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z453,(R Z4256 u90 90),Z453,Z453⟩,⟨Z1427,(R Z5066 u84 84),Z1427,Z1427⟩,⟨Z2320,(R Z5687 u100 100),Z2320,Z2320⟩,⟨Z3246,Z7219,Z3246,Z3246⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4745 u76 76) u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),Z5212,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z6142,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3470,(R Z7502 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z967 u84 84),(R Z4860 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1914 117),(R Z5365 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2674,Z6894,Z2674,Z2674⟩,⟨Z3675,Z7722,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R Z7761 u28 28),(R u65 Z19 65)⟩,⟨(R Z1070 u93 93),(R (R Z4904 u78 78) u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1957,(R Z5402 u90 90),Z1957,Z1957⟩,⟨(R (R u117 Z2767 117) u125 125),Z6926,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4022 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z4988 u56 56) u78 78) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5566 u93 93),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3033 57),Z7102,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z535 107),(R (R (R Z4412 u56 56) u93 93) u120 120),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1563,(R (R Z5104 u84 84) u93 93),Z1563,Z1563⟩,⟨(R u62 Z2367 62),(R (R Z5740 u56 56) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3321,Z7267,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4784 u76 76) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,(R (R Z5274 u56 56) u120 120),Z1755,Z1755⟩,⟨Z2590,(R Z6411 u28 28),Z2590,Z2590⟩,⟨Z3546,Z7559,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3825,Z35,Z35⟩,⟨Z1108,(R Z4926 u78 78),Z1108,Z1108⟩,⟨(R u7 Z1984 7),Z5436,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2847 u53 53) u56 56),(R Z6994 u28 28),(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4084 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1341,(R Z5015 u78 78),Z1341,Z1341⟩,⟨Z2187,Z5602,Z2187,Z2187⟩,⟨Z3106,Z7138,Z3106,Z3106⟩⟩,⟨⟨Z625,Z4560,Z625,Z625⟩,⟨(R Z1602 u93 93),(R Z5142 u84 84),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2425,Z5818,Z2425,Z2425⟩,⟨Z3372,(R Z7322 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z882,(R Z4806 u76 76),Z882,Z882⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z5319 u90 90),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2634,Z6526,Z2634,Z2634⟩,⟨Z3595,Z7606,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3875,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1129,(R (R Z4946 u78 78) u90 90),Z1129,Z1129⟩,⟨(R u71 Z2021 71),Z5488,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2941 57),Z7042,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4152 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1378,(R Z5046 u78 78),Z1378,Z1378⟩,⟨(R u107 Z2241 107),Z5641,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3204 126),(R Z7178 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z4723 u56 56) u120 120),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R Z1655 u80 80),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2454,(R (R Z5872 u56 56) u120 120),Z2454,Z2454⟩,⟨Z3425,Z7377,Z3425,Z3425⟩⟩,⟨⟨Z932,(R Z4832 u76 76),Z932,Z932⟩,⟨(R Z1839 u44 44),(R Z5342 u90 90),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2658,Z6682,Z2658,Z2658⟩,⟨Z3644,Z7676,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z3980 u76 76) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z4968 u78 78) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2078 u100 100),(R (R Z5526 u93 93) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2962 121),Z7063,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z461,(R Z4276 u90 90),Z461,Z461⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5071 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2334,(R (R (R Z5699 u56 56) u100 100) u120 120),Z2334,Z2334⟩,⟨Z3257,Z7232,Z3257,Z3257⟩⟩,⟨⟨(R u16 Z759 16),(R (R Z4750 u76 76) u78 78),(R u16 Z759 16),(R u16 Z759 16)⟩,⟨(R u65 Z1701 65),(R (R Z5219 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),Z6202,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3495,Z7515,Z3495,Z3495⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1928,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1928,Z1928⟩,⟨Z2681,Z6899,Z2681,Z2681⟩,⟨Z3691,(R Z7739 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,Z7784,(R u65 Z23 65)⟩,⟨Z1080,(R (R Z4908 u78 78) u84 84),Z1080,Z1080⟩,⟨Z1965,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1965,Z1965⟩,⟨Z2772,Z6953,Z2772,Z2772⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u8 8),(R Z4048 u76 76),(R (R u7 (R Z317 u3 3) 7) u8 8),(R (R u7 (R Z317 u3 3) 7) u8 8)⟩,⟨(R u57 Z1239 57),(R (R Z4995 u78 78) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2143,(R Z5571 u93 93),Z2143,Z2143⟩,⟨(R u121 Z3048 121),(R Z7118 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4474 u100 100),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1574,(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),Z1574,Z1574⟩,⟨(R u126 Z2382 126),(R (R Z5751 u56 56) u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3326,Z7273,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4788 u76 76) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1759 u100 100),(R (R Z5295 u56 56) u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2607,Z6442,Z2607,Z2607⟩,⟨Z3564,Z7582,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3854,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1114,(R Z4931 u78 78),Z1114,Z1114⟩,⟨(R u7 Z1992 7),(R Z5453 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2851 u53 53),Z7003,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4110 u56 56) u78 78) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1360,(R Z5020 u78 78),Z1360,Z1360⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5610,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3119,Z7149,Z3119,Z3119⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4580 u56 56) u120 120),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1606,(R Z5151 u84 84),Z1606,Z1606⟩,⟨Z2430,(R (R Z5840 u56 56) u120 120),Z2430,Z2430⟩,⟨Z3378,Z7336,Z3378,Z3378⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4815 u76 76) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1805 107),(R (R (R Z5324 u56 56) u90 90) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2643,(R Z6551 u28 28),Z2643,Z2643⟩,⟨Z3609,Z7620,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3879,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u7 Z1139 7),(R (R Z4951 u78 78) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z5498,Z2030,Z2030⟩,⟨(R u57 Z2945 57),Z7047,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4172 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1385,(R Z5056 u78 78),Z1385,Z1385⟩,⟨(R u108 Z2280 108),(R Z5653 u100 100),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3208 126),Z7183,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4735 u76 76) u78 78) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,(R Z5197 u90 90),Z1659,Z1659⟩,⟨(R (R Z2475 u44 44) u64 64),Z6031,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3441,Z7386,Z3441,Z3441⟩⟩,⟨⟨(R Z941 u3 3),(R (R Z4842 u76 76) u100 100),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R Z1895 u53 53),(R Z5347 u90 90),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2662,Z6885,Z2662,Z2662⟩,⟨Z3651,(R Z7695 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z267,(R Z3992 u76 76),Z267,Z267⟩,⟨(R u71 Z1175 71),(R (R Z4973 u78 78) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5535 u93 93),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7084,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z4304 u56 56) u90 90) u120 120),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1464,(R (R Z5077 u84 84) u90 90),Z1464,Z1464⟩,⟨(R Z2345 u125 125),Z5711,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R Z3263 u125 125),Z7245,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u16 Z770 16),(R (R Z4755 u76 76) u84 84),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1714,(R (R (R Z5232 u56 56) u93 93) u120 120),Z1714,Z1714⟩,⟨(R u121 Z2548 121),Z6270,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3503,(R Z7523 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1935,(R Z5376 u90 90),Z1935,Z1935⟩,⟨(R (R Z2713 u100 100) u120 120),Z6909,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3710,(R Z7745 u28 28),Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34652 ok34652)
