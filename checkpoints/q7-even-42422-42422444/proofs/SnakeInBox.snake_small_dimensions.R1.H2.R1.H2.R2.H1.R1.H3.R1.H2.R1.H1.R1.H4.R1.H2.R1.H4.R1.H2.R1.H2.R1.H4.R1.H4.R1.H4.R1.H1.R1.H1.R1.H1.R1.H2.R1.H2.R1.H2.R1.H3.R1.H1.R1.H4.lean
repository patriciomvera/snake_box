import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s27085 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94564442800139) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 918828887621337132) (lf 12013838499) (lf 12013838499)) (node (lf 15637979273) (lf 6493920521460625080328) (lf 15637979273) (lf 15637979273)) (lf 8121147495)) (node (node (lf 1138699) (lf 112158239719435) (lf 1138699) (lf 1138699)) (node (lf 8633913990596238000266) (lf 8633995060882726027318) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966989007) (lf 7674755343157132083220) (lf 14966989007) (lf 14966989007)) (lf 3440925)) (node (node (lf 10805715081) (lf 100063611633688) (lf 10805715081) (lf 10805715081)) (node (lf 12282388643) (lf 1053967665184194660) (lf 12282388643) (lf 12282388643)) (lf 12913153249393756454942) (lf 3391821)) (node (node (lf 6862900449933387776138) (lf 918828887084204072) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911309471) (lf 101166076616740) (lf 105015911309471) (lf 105015911309471)) (lf 13355992209000575549514) (lf 3219847))) (node (node (node (lf 1204359) (lf 5637570571) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 837769590141796404) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416455883) (lf 5903624713299868942348) (lf 120410416455883) (lf 120410416455883)) (lf 1810621)) (node (node (lf 112710479126669) (lf 119856096542810) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739125925) (lf 918836584202731578) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107603027) (lf 7674755346455666966554) (lf 6107603027) (lf 6107603027)) (lf 3244331)) (node (node (lf 12013723795) (lf 125352379449368) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 134705744773128) (lf 105015777091751) (lf 105015777091751)) (lf 6913040483) (lf 3440987)) (node (node (lf 121506572230805) (lf 837769590141796392) (lf 121506572230805) (lf 121506572230805)) (node (lf 103366442483872) (lf 1103490771497566246) (lf 103366442483872) (lf 103366442483872)) (lf 15906726093) (lf 9328558104))) (node (node (node (lf 2483134469) (lf 918834388870463542) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 112155823800372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 828752500785184780) (lf 44535388872717) (lf 44535388872717)) (lf 3514795)) (node (node (lf 647215) (lf 1053968765970890854) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 8634103149472806371386) (lf 4228259887) (lf 4228259887)) (node (lf 14967005383) (lf 1044931881713664038) (lf 14967005383) (lf 14967005383)) (lf 3473717)) (node (node (lf 10000416900) (lf 981870486713958428) (lf 10000416900) (lf 10000416900)) (node (lf 11585104749883086422042) (lf 127552745070604) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 13134604253569890156580) (lf 3391845)) (node (node (lf 6375612447) (lf 112158239719464) (lf 6375612447) (lf 6375612447)) (node (lf 11953940561512599404548) (lf 134705745100848) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16040911023) (lf 85765396856843))) (node (node (node (lf 188423) (lf 102263910203450) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 1053962166686400564) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 828750302298767380) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3293455)) (node (node (lf 7600842271574581133446) (lf 128649974317080) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 126450683084884) (lf 16040452263) (lf 16040452263)) (node (lf 122610245066955) (lf 127555698294832) (lf 122610245066955) (lf 122610245066955)) (lf 3547567)) (node (node (lf 18143619768329) (lf 8633995046589074866204) (lf 18143619768329) (lf 18143619768329)) (node (lf 1548445) (lf 765696607303057434) (lf 1548445) (lf 1548445)) (lf 128108608643271) (lf 3408241)) (node (node (lf 14966841503) (lf 128650914381864) (lf 14966841503) (lf 14966841503)) (node (lf 15503843527) (lf 1103512763743715396) (lf 15503843527) (lf 15503843527)) (lf 811091) (lf 9060384808)))) (node (node (node (node (lf 155659) (lf 94567329103916) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 981879282807242796) (lf 15235080355) (lf 15235080355)) (node (lf 1908873) (lf 828752500516749320) (lf 1908873) (lf 1908873)) (lf 206716307161204)) (node (node (lf 614411) (lf 6443139083) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 1053942375477051446) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 828753600967917590) (lf 16040714443) (lf 16040714443)) (lf 3244321)) (node (node (lf 14027071633) (lf 1026922976333217816) (lf 14027071633) (lf 14027071633)) (node (lf 837769598262853778) (lf 1103469878763061256) (lf 837769598262853778) (lf 837769598262853778)) (lf 1827035) (lf 3178833)) (node (node (lf 1286173) (lf 1026915279751708712) (lf 1286173) (lf 1286173)) (node (lf 12819341497) (lf 1103496268921569316) (lf 12819341497) (lf 12819341497)) (lf 131407546245323) (lf 3441021))) (node (node (node (lf 1335435) (lf 9060483124) (lf 1335435) (lf 1335435)) (node (lf 125905692565637) (lf 100062001020980) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416439491) (lf 6493920523659648335884) (lf 120410416439491) (lf 120410416439491)) (lf 1949886)) (node (node (lf 6346382602072256233604) (lf 128651921014880) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 981886979388637242) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 828753601907441700) (lf 14698569923) (lf 14698569923)) (lf 3391789)) (node (node (lf 7748434236364146507923) (lf 85765396955164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 666609718919331852) (lf 100617327796375) (lf 100617327796375)) (lf 15772459235) (lf 3211615)) (node (node (lf 103914654638221) (lf 100063611633704) (lf 103914654638221) (lf 103914654638221)) (node (lf 5033746499) (lf 134705745018918) (lf 5033746499) (lf 5033746499)) (lf 15906480301) (lf 112159246352408))) (node (node (node (lf 9463472261) (lf 981884783653765174) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298467) (lf 1035940071326974004) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920055308) (lf 1044931879968833548) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3260681)) (node (node (lf 1302673) (lf 128652189565034) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 1053954470104957004) (lf 7449468971) (lf 7449468971)) (node (lf 122059885166742) (lf 909828290939273254) (lf 122059885166742) (lf 122059885166742)) (lf 3408183)) (node (node (lf 30238650343447) (lf 85769960456220) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911276699) (lf 747678910258659348) (lf 105015911276699) (lf 105015911276699)) (lf 130307766132901) (lf 3539301)) (node (node (lf 4228112407) (lf 128649974677544) (lf 4228112407) (lf 4228112407)) (node (lf 15369543813) (lf 114361558278224) (lf 15369543813) (lf 15369543813)) (lf 24696963120) (lf 1053928081825431563))) (node (node (node (lf 1237127) (lf 1026922976333217803) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 128649974775860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 828752501322055700) (lf 5436465227) (lf 5436465227)) (lf 3162391)) (node (node (lf 3288473613) (lf 94566053412888) (lf 3288473613) (lf 3288473613)) (node (lf 3288719401) (lf 126451891093588) (lf 3288719401) (lf 3288719401)) (node (lf 999920078253867210) (lf 909834889216999492) (lf 999920078253867210) (lf 999920078253867210)) (lf 3342661)) (node (node (lf 32437539397651) (lf 1053928081825890332) (lf 32437539397651) (lf 32437539397651)) (node (lf 1432179320012849198) (lf 1103472079396962336) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 128108608413863) (lf 3506545)) (node (node (lf 87046200935750735069642768) (lf 94563637559340) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15637995717) (lf 1103496271471706186) (lf 15637995717) (lf 15637995717)) (lf 2007267) (lf 126453166161960)))) (node (node (node (node (lf 548883) (lf 100064886702132) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 8412697176895033917484) (lf 29139809902627) (lf 29139809902627)) (node (lf 58829174317131) (lf 828759097586614280) (lf 58829174317131) (lf 58829174317131)) (lf 1007707)) (node (node (lf 1663115) (lf 9060679764) (lf 1663115) (lf 1663115)) (node (lf 11068262641749675245580) (lf 981884782378696758) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8781650092566125297862) (lf 999900282413105174) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3211559)) (node (node (lf 1543675923) (lf 112158239719448) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461588500) (lf 1103478674856214536) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1827023) (lf 3342673)) (node (node (lf 18143888187405) (lf 102258474123304) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819243169) (lf 1103512761596231716) (lf 12819243169) (lf 12819243169)) (lf 131407411962027) (lf 3383707))) (node (node (node (lf 1597603) (lf 126452897726516) (lf 1597603) (lf 1597603)) (node (lf 125355399856260) (lf 918836583665713204) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634004080183119200394) (lf 7305577262904345001996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3187075)) (node (node (lf 7527046286980775231620) (lf 8053850123) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488486564) (lf 102262635135034) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544308434414017740820) (lf 1044931881579446308) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3522861)) (node (node (lf 46731190542357) (lf 1053928081825529884) (lf 46731190542357) (lf 46731190542357)) (node (lf 828762948696850582) (lf 1103478675124649996) (lf 828762948696850582) (lf 828762948696850582)) (lf 15504007363) (lf 3342687)) (node (node (lf 8117414157133615939732) (lf 102261024309288) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13624729795) (lf 909820591472197674) (lf 13624729795) (lf 13624729795)) (lf 7449960495) (lf 125353386082328))) (node (node (node (lf 10000375941) (lf 1035927979182309430) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981531652230) (lf 6443139124) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713566560397) (lf 1071957875780075532) (lf 112713566560397) (lf 112713566560397)) (lf 3195149)) (node (node (lf 1433739) (lf 1026906483658555416) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 112158239883340) (lf 11879702699) (lf 11879702699)) (node (lf 12765696389844703002698) (lf 1071957877524906022) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3473723)) (node (node (lf 10256632915856673923078) (lf 8486322014807327686684) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 855787295844221082) (lf 134705744871444) (lf 855787295844221082) (lf 855787295844221082)) (lf 9003074085041039229092) (lf 3359083)) (node (node (lf 10805829783) (lf 1053962166686400552) (lf 10805829783) (lf 10805829783)) (node (lf 1468216364241534982) (lf 15570763899) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 958547) (lf 94567328481320))) (node (node (node (lf 22541666164741) (lf 1053944576715079738) (lf 22541666164741) (lf 22541666164741)) (node (lf 102815948431523) (lf 128650914381876) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 828759098391920660) (lf 5302214727) (lf 5302214727)) (lf 3293463)) (node (node (lf 5435957257) (lf 119852807651352) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 8634103167064992415834) (lf 11879702701) (lf 11879702701)) (node (lf 999919527894007962) (lf 936859785516154954) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260743)) (node (node (lf 85232590831888008332066826) (lf 1053928081825988636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325103) (lf 1103489671583268896) (lf 12819325103) (lf 12819325103)) (lf 1071984270166999238) (lf 3375481)) (node (node (lf 10805813393) (lf 94566053478444) (lf 10805813393) (lf 10805813393)) (node (lf 14027382921) (lf 1103512764549021776) (lf 14027382921) (lf 14027382921)) (lf 1859763) (lf 9329115176)))) (node (node (node (node (lf 1138821) (lf 112159246352436) (lf 1138821) (lf 1138821)) (node (lf 29140078370853) (lf 94566053838892) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979639883) (lf 7674755336560062316552) (lf 58829979639883) (lf 58829979639883)) (lf 2007261)) (node (node (lf 81000833945388945089052676) (lf 1053962166686400523) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 8634103147273783115830) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448525) (lf 828753601236353050) (lf 14027448525) (lf 14027448525)) (lf 3326247)) (node (node (lf 10403094675) (lf 1026940568519524376) (lf 10403094675) (lf 10403094675)) (node (lf 65425170161703) (lf 1103490769484300296) (lf 65425170161703) (lf 65425170161703)) (lf 193520556818464) (lf 3490133)) (node (node (lf 88521223397525) (lf 6442876968) (lf 88521223397525) (lf 88521223397525)) (node (lf 12416589985) (lf 134702523793446) (lf 12416589985) (lf 12416589985)) (lf 1071986469458493610) (lf 9060024344))) (node (node (node (lf 1409359877) (lf 9060679732) (lf 1409359877) (lf 1409359877)) (node (lf 30239321546787) (lf 1026922976333217844) (lf 30239321546787) (lf 30239321546787)) (node (lf 1679437) (lf 1044916486805815308) (lf 1679437) (lf 1679437)) (lf 3318163)) (node (node (lf 385035) (lf 1053967666459263076) (lf 385035) (lf 385035)) (node (lf 8707709976289488437388) (lf 8634058113476532584506) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728663) (lf 1044949473765752868) (lf 1728663) (lf 1728663)) (lf 3309873)) (node (node (lf 83417800140907063963435012) (lf 8043555121041219354652) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 909804098797781004) (lf 1531963) (lf 1531963)) (lf 8634112179769926238370) (lf 3473761)) (node (node (lf 1302559) (lf 981896874993221672) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 1103489672657010736) (lf 1613893) (lf 1613893)) (lf 16040943847) (lf 8053260299))) (node (node (node (lf 13221666949) (lf 918836583665713163) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 8053751860) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 6125012668180596998164) (lf 130305886822541) (lf 130305886822541)) (lf 3162383)) (node (node (lf 1695879) (lf 3489988632) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 119853210615892) (lf 11745452199) (lf 11745452199)) (node (lf 122610379350219) (lf 127555698245674) (lf 122610379350219) (lf 122610379350219)) (lf 3244351)) (node (node (lf 12282224791) (lf 8412553052910864777244) (lf 12282224791) (lf 12282224791)) (node (lf 1548475) (lf 101165137092630) (lf 1548475) (lf 1548475)) (lf 1892455) (lf 3506539)) (node (node (lf 12819095707) (lf 128649974775848) (lf 12819095707) (lf 12819095707)) (node (lf 12027736546106338197510) (lf 134705745215550) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 974899) (lf 100059182333963))) (node (node (node (lf 9740061023700435124228) (lf 112159246417996) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129205167022243) (lf 8412553067204515938358) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731143) (lf 999900282278887444) (lf 7449731143) (lf 7449731143)) (lf 3244315)) (node (node (lf 9731940489) (lf 128649974415384) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 125352379449440) (lf 3691421747) (lf 3691421747)) (node (lf 121510666272924) (lf 130857454469230) (lf 121510666272924) (lf 121510666272924)) (lf 3195211)) (node (node (lf 102814874558611) (lf 1035913684256079900) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564855) (lf 134705744969760) (lf 1564855) (lf 1564855)) (lf 15638257893) (lf 3473785)) (node (node (lf 2885984291) (lf 819749698234925100) (lf 2885984291) (lf 2885984291)) (node (lf 1712325) (lf 5682263782215928414216) (lf 1712325) (lf 1712325)) (lf 958565) (lf 837764098019508268))))) (node (node (node (node (node (lf 155653) (lf 1026915279751708683) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 8043699245025388494892) (lf 15235063971) (lf 15235063971)) (node (lf 1908945) (lf 828743704423596040) (lf 1908945) (lf 1908945)) (lf 8121147447)) (node (node (lf 106507) (lf 112159515148364) (lf 106507) (lf 106507)) (node (lf 8633913991695749628042) (lf 918834387595395126) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040730831) (lf 828747003898052630) (lf 16040730831) (lf 16040730831)) (lf 3490077)) (node (node (lf 11879456905) (lf 102260219002904) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 1053968764695822438) (lf 12282388627) (lf 12282388627)) (lf 1576312652513787934) (lf 3457357)) (node (node (lf 8043492070650799079562) (lf 94563637493800) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325111) (lf 1103486373316771876) (lf 12819325111) (lf 12819325111)) (lf 13355992209000575549482) (lf 3375485))) (node (node (node (lf 1335431) (lf 9328820276) (lf 1335431) (lf 1335431)) (node (lf 55528894275589) (lf 918834384642424884) (lf 55528894275589) (lf 55528894275589)) (node (lf 129206509478091) (lf 6051198665889813790732) (lf 129206509478091) (lf 129206509478091)) (lf 134156258083004)) (node (node (lf 112711552868493) (lf 125353386082400) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125901) (lf 8043699252721969889338) (lf 130303739125901) (lf 130303739125901)) (node (lf 1794259) (lf 828753601639006240) (lf 1794259) (lf 1794259)) (lf 3260715)) (node (node (lf 14161207443) (lf 126451891093528) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 1103512759717183496) (lf 105015777091735) (lf 105015777091735)) (lf 7181475939) (lf 3473755)) (node (node (lf 121506572230797) (lf 1026920777309929512) (lf 121506572230797) (lf 121506572230797)) (node (lf 1597507) (lf 1103492970520854566) (lf 1597507) (lf 1597507)) (lf 15906726061) (lf 100064618266648))) (node (node (node (lf 4630618117) (lf 100064618512438) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 981896874993221684) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1495239061920104516) (lf 1044925282898968588) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3178761)) (node (node (lf 81605370723245044590002182) (lf 126451891093511) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1026922977675739194) (lf 7449485359) (lf 7449485359)) (node (lf 14967005335) (lf 855785095410728998) (lf 14967005335) (lf 14967005335)) (lf 3506485)) (node (node (lf 85771907383428) (lf 85768349843484) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124557991190806554) (lf 1103512759985618956) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1603345245796859940) (lf 3424613)) (node (node (lf 2080595991) (lf 119852807913512) (lf 2080595991) (lf 2080595991)) (node (lf 15369543875) (lf 1103512762401538096) (lf 15369543875) (lf 15369543875)) (lf 1076488969238724782) (lf 837755296490422283))) (node (node (node (lf 319495) (lf 981886979388424203) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 119854821228596) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854107422429315212) (lf 6125057704176870785044) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3326223)) (node (node (lf 1187857) (lf 8053391384) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 128649974775892) (lf 16040583343) (lf 16040583343)) (node (lf 122610245066907) (lf 1071957878195994672) (lf 122610245066907) (lf 122610245066907)) (lf 3178821)) (node (node (lf 18143619751945) (lf 918820093944234012) (lf 18143619751945) (lf 18143619751945)) (node (lf 12684992669) (lf 101165405528090) (lf 12684992669) (lf 12684992669)) (lf 128108608643239) (lf 3441009)) (node (node (lf 1318945) (lf 819749693805723692) (lf 1318945) (lf 1318945)) (node (lf 1892551) (lf 1103496271203270726) (lf 1892551) (lf 1892551)) (lf 811059) (lf 9060483112)))) (node (node (node (node (lf 286731) (lf 100059182432263) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 94564443127852) (lf 12013887651) (lf 12013887651)) (node (lf 1044949476048404616) (lf 1044925282630533128) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 206716307161204)) (node (node (lf 1155211) (lf 9328918612) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 100063611879478) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1044926383081701398) (lf 14966972615) (lf 14966972615)) (lf 3277089)) (node (node (lf 14027202705) (lf 1035930175722176536) (lf 14027202705) (lf 14027202705)) (node (lf 1387172460461703204) (lf 1103472077786349576) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 14967070879) (lf 3211601)) (node (node (lf 18143888236565) (lf 1035922479140667432) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819341473) (lf 1103503965503078436) (lf 12819341473) (lf 12819341473)) (lf 131407546245291) (lf 3473789))) (node (node (node (lf 1597579) (lf 6442876939) (lf 1597579) (lf 1597579)) (node (lf 94569074278532) (lf 1026920777309929524) (lf 94569074278532) (lf 94569074278532)) (node (lf 129206509461699) (lf 828743704692031500) (lf 129206509461699) (lf 129206509461699)) (lf 1818814)) (node (node (lf 7526974222789667537028) (lf 128649974775819) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915460010125) (lf 102261024522298) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569875) (lf 1044926384021225508) (lf 14698569875) (lf 14698569875)) (lf 3440941)) (node (node (lf 1220629) (lf 918820090991149084) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 693631316683603980) (lf 105015642742935) (lf 105015642742935)) (lf 15369789635) (lf 3244383)) (node (node (lf 121506840682637) (lf 918836583665713192) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624713411) (lf 1103512761730449446) (lf 13624713411) (lf 13624713411)) (lf 1957999) (lf 9060384792))) (node (node (node (lf 10000343173) (lf 100064618610742) (lf 10000343173) (lf 10000343173)) (node (lf 819750800901554310) (lf 1053954470104891444) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724082885) (lf 882806691430170636) (lf 114912724082885) (lf 114912724082885)) (lf 3293449)) (node (node (lf 1433745) (lf 85764591550488) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 112158239785036) (lf 4228243495) (lf 4228243495)) (node (lf 1794139) (lf 936849888703545382) (lf 1794139) (lf 1794139)) (lf 3424567)) (node (node (lf 84022336846697872777953286) (lf 7527091322972686172188) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911211163) (lf 1103478675661520916) (lf 105015911211163) (lf 105015911211163)) (lf 128108474179749) (lf 3359079)) (node (node (lf 6375596055) (lf 8053751848) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 134704134553680) (lf 125907840311429) (lf 125907840311429)) (lf 202317522141232) (lf 85770967646236))) (node (node (node (lf 1368199) (lf 1026922978950807610) (lf 1368199) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 8053850164) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 6494001592850987663380) (lf 5436465223) (lf 5436465223)) (lf 3211543)) (node (node (lf 5435957261) (lf 102258474123288) (lf 5435957261) (lf 5435957261)) (node (lf 3288703017) (lf 128650914381908) (lf 3288703017) (lf 3288703017)) (node (lf 999920078253867162) (lf 936856486981271620) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162439)) (node (node (lf 50031738724379) (lf 85769960718364) (lf 50031738724379) (lf 50031738724379)) (node (lf 1432179319744348190) (lf 1103473178908606496) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 131407143526567) (lf 3359091)) (node (node (lf 10625756950164884652048) (lf 981879282806980652) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13356277897) (lf 134705745313866) (lf 13356277897) (lf 13356277897)) (lf 2007251) (lf 128649974317067)))) (node (node (node (node (lf 548899) (lf 102263641554996) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 8634058105779951190060) (lf 55528088969251) (lf 55528088969251)) (node (lf 50032947060803) (lf 1044931879700398088) (lf 50032947060803) (lf 50032947060803)) (lf 1007675)) (node (node (lf 1155085) (lf 8053751819) (lf 1155085) (lf 1155085)) (node (lf 1351106279510458380) (lf 1026920777310273590) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1712209) (lf 127555698081814) (lf 1712209) (lf 1712209)) (lf 3227943)) (node (node (lf 1812111379) (lf 125351037141016) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 134702523547656) (lf 1499191) (lf 1499191)) (lf 1826975) (lf 3391829)) (node (node (lf 1279039888305635348) (lf 112155286732840) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685090993) (lf 1103475378334548006) (lf 12685090993) (lf 12685090993)) (lf 131407411765419) (lf 9060024331))) (node (node (node (lf 7158066364012550996100) (lf 126453166161972) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 102260219002932) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634058124478226456714) (lf 7453151215494289850380) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3195139)) (node (node (lf 253969) (lf 9329115232) (lf 253969) (lf 253969)) (node (lf 8707655931444491223180) (lf 981886979791339578) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1531287650685190164) (lf 909828290805055524) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3178801)) (node (node (lf 46732801155093) (lf 85769960357916) (lf 46732801155093) (lf 46732801155093)) (node (lf 855785096552431766) (lf 134702523580428) (lf 855785096552431766) (lf 855785096552431766)) (lf 15504007331) (lf 3375457)) (node (node (lf 8117414157133615939724) (lf 1026922976333217832) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161633475) (lf 134705745051690) (lf 14161633475) (lf 14161633475)) (lf 7449927727) (lf 126452897726488))) (node (node (node (lf 11074117765) (lf 1053942377691824182) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 125351037141044) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849485) (lf 7674737324360576057356) (lf 121509793849485) (lf 121509793849485)) (lf 3244301)) (node (node (lf 1695883) (lf 1053928081825431576) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 1026932873280389196) (lf 11879702695) (lf 11879702695)) (node (lf 12765696389844703002650) (lf 1071984265803972646) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3506491)) (node (node (lf 10256632915856606773254) (lf 8633895967397272535068) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855787295844155546) (lf 1103512760522489876) (lf 855787295844155546) (lf 855787295844155546)) (lf 9003056068993060733092) (lf 3391851)) (node (node (lf 12819112095) (lf 119854821228584) (lf 12819112095) (lf 12819112095)) (node (lf 12027736546106338197510) (lf 1103489673596534846) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1007735) (lf 9060122664))) (node (node (node (lf 22541666230281) (lf 102263642062906) (lf 22541666230281) (lf 22541666230281)) (node (lf 129204227498147) (lf 7527109351664846848054) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989323) (lf 855785094202769428) (lf 6375989323) (lf 6375989323)) (lf 3326231)) (node (node (lf 3288604689) (lf 6442876952) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 1026940569861783642) (lf 11879686289) (lf 11879686289)) (node (lf 14832853197) (lf 127556906319946) (lf 14832853197) (lf 14832853197)) (lf 3293511)) (node (node (lf 85232590957989897410068490) (lf 85769960816668) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325087) (lf 1103490771094913056) (lf 12819325087) (lf 12819325087)) (lf 1044962122311188646) (lf 3408249)) (node (node (lf 88521290514576) (lf 8043600165833586163756) (lf 88521290514576) (lf 88521290514576)) (node (lf 1908935) (lf 134705745477726) (lf 1908935) (lf 1908935)) (lf 1728691) (lf 94561490010123)))) (node (node (node (node (lf 1204357) (lf 112155286732811) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 1026915281094344748) (lf 55528357437477) (lf 55528357437477)) (node (lf 99739700883462732043010058) (lf 1071984263790706696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007229)) (node (node (lf 81000834017446539126980612) (lf 1053962168901124186) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 1026920778652483638) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432081) (lf 1044928582373425178) (lf 14027432081) (lf 14027432081)) (lf 3408169)) (node (node (lf 12013707411) (lf 119854821228568) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 1103492968507588616) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1585320401457250336) (lf 3539285)) (node (node (lf 88521223397517) (lf 125351036878888) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466222612656) (lf 101166210834470) (lf 104466222612656) (lf 104466222612656)) (lf 1062978719843958954) (lf 9328459800))) (node (node (node (lf 2483101701) (lf 8053489675) (lf 2483101701) (lf 2483101701)) (node (lf 30239724216359) (lf 1035930175722176564) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921925) (lf 8781316788803793485836) (lf 44535388921925) (lf 44535388921925)) (lf 3350935)) (node (node (lf 385031) (lf 125353386246244) (lf 385031) (lf 385031)) (node (lf 1433647) (lf 981886981401952314) (lf 1433647) (lf 1433647)) (node (lf 1827015) (lf 1071984265669754916) (lf 1827015) (lf 1827015)) (lf 3375413)) (node (node (lf 85771907383428) (lf 8412490002516081475612) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638576050203) (lf 1103496267310956556) (lf 34638576050203) (lf 34638576050203)) (lf 1876069) (lf 3490145)) (node (node (lf 2214846491) (lf 1026932871938015272) (lf 2214846491) (lf 2214846491)) (node (lf 46734412128323) (lf 1103490772168654896) (lf 46734412128323) (lf 46734412128323)) (lf 16040943823) (lf 9329115160))) (node (node (node (lf 13221798021) (lf 918836587893719098) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 119853210615860) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898132676) (lf 828747003763834900) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3211535)) (node (node (lf 1433759) (lf 102258474024984) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 1053962166686400596) (lf 12819226795) (lf 12819226795)) (node (lf 122610379350171) (lf 7674755355251759988778) (lf 122610379350171) (lf 122610379350171)) (lf 3277119)) (node (node (lf 819742003734659206) (lf 8633913981795782049820) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685107373) (lf 1103496267982045206) (lf 12685107373) (lf 12685107373)) (lf 61029808136231) (lf 3285391)) (node (node (lf 14966579355) (lf 8053850152) (lf 14966579355) (lf 14966579355)) (node (lf 1630403) (lf 1103490773510832196) (lf 1630403) (lf 1630403)) (lf 1007715) (lf 102258474024971))) (node (node (node (lf 9740061028098481635332) (lf 1026932871938015243) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 6862972516324592599178) (lf 8633913996089433210934) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 127555698065428) (lf 7449862223) (lf 7449862223)) (lf 3277083)) (node (node (lf 10805715085) (lf 8053489688) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 126451891093600) (lf 3959857203) (lf 3959857203)) (node (lf 1826911) (lf 7674755366246876266558) (lf 1826911) (lf 1826911)) (lf 3244363)) (node (node (lf 120407060603027) (lf 1053928082765594652) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564847) (lf 1103473179177041956) (lf 1564847) (lf 1564847)) (lf 15638249700) (lf 3506553)) (node (node (lf 2886000675) (lf 8412553061706957799468) (lf 2886000675) (lf 2886000675)) (node (lf 15638077637) (lf 5903624711100845686792) (lf 15638077637) (lf 15638077637)) (lf 958549) (lf 918828887084204043))))) (node (node (node (node (node (lf 286725) (lf 1053936877918584843) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 8412634126500250615852) (lf 11476983971) (lf 11476983971)) (node (lf 1712265) (lf 828744803935240200) (lf 1712265) (lf 1712265)) (lf 7986798647)) (node (node (lf 221195) (lf 119852807913483) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 981884780365381686) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 828750302432985110) (lf 13893198023) (lf 13893198023)) (lf 3522845)) (node (node (lf 14026940553) (lf 981886979388424216) (lf 14026940553) (lf 14026940553)) (node (lf 12550824099) (lf 16443572347) (lf 12550824099) (lf 12550824099)) (lf 1576312102422429726) (lf 3490125)) (node (node (lf 8043618172539944263818) (lf 981879282806915112) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325103) (lf 1103489671851704356) (lf 12819325103) (lf 12819325103)) (lf 13355992209000575352874) (lf 3391869))) (node (node (node (lf 1597575) (lf 119855827861556) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 100061195714612) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129206375243971) (lf 6124985642184786214924) (lf 129206375243971) (lf 129206375243971)) (lf 16040845503)) (node (node (lf 95118293049477) (lf 125351037239307) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 8412634134196832010298) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 7674593220167616217120) (lf 1728707) (lf 1728707)) (lf 3309867)) (node (node (lf 12013756563) (lf 128650914381848) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 666609718516678668) (lf 101717107859607) (lf 101717107859607)) (lf 7181492323) (lf 3490139)) (node (node (lf 88521223348365) (lf 1035927976698888232) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 1103496269055787046) (lf 4765294659) (lf 4765294659)) (lf 15906676941) (lf 102263641554968))) (node (node (node (lf 4630683653) (lf 100064886947894) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 112156629106740) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495239061920104460) (lf 828753600296828940) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3211529)) (node (node (lf 1187979) (lf 126453166309478) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 1035930176930496570) (lf 3154468903) (lf 3154468903)) (node (lf 14161600663) (lf 882806693175001126) (lf 14161600663) (lf 14161600663)) (lf 3522869)) (node (node (lf 10470203524) (lf 1026906483658752028) (lf 10470203524) (lf 10470203524)) (node (lf 105016045559979) (lf 1103472078591655956) (lf 105016045559979) (lf 105016045559979)) (lf 128108474425509) (lf 3457381)) (node (node (lf 4228112411) (lf 6443139112) (lf 4228112411) (lf 4228112411)) (node (lf 15369609413) (lf 134703329247300) (lf 15369609413) (lf 15369609413)) (lf 7449747505) (lf 85770967351324))) (node (node (node (lf 581639) (lf 981886982677020730) (lf 581639) (lf 581639)) (node (lf 58827831894059) (lf 125351037239348) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854109071898083468) (lf 6272631656766815633428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3178773)) (node (node (lf 1140957193) (lf 94561490010136) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 8053850196) (lf 1450033) (lf 1450033)) (node (lf 122610245001371) (lf 1071984266475061296) (lf 122610245001371) (lf 122610245001371)) (lf 3195205)) (node (node (lf 1269787) (lf 85768350105628) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 909811795379175450) (lf 1564735) (lf 1564735)) (lf 131407277777095) (lf 3457393)) (node (node (lf 53328528777241) (lf 837764092583641132) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027382981) (lf 134705745281094) (lf 14027382981) (lf 14027382981)) (lf 679987) (lf 125351036780555)))) (node (node (node (node (lf 548875) (lf 100064618266676) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 94566053740588) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 828753600028393480) (lf 1663051) (lf 1663051)) (lf 25233924212)) (node (node (lf 1269899) (lf 128649974677515) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 8412697182392592056374) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 828759098526138390) (lf 16040714439) (lf 16040714439)) (lf 3309861)) (node (node (lf 7674638256168252833928) (lf 1053944574500093976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1387172460461703188) (lf 1103473177297993736) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 14967070927) (lf 3244369)) (node (node (lf 18143888236557) (lf 94566053412904) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819308721) (lf 134705745002532) (lf 12819308721) (lf 12819308721)) (lf 130307900137643) (lf 3506557))) (node (node (node (lf 1335443) (lf 9328918580) (lf 1335443) (lf 1335443)) (node (lf 125355869642914) (lf 1035927976698888244) (lf 125355869642914) (lf 125355869642914)) (node (lf 129207314768067) (lf 7010429357724455305228) (lf 129207314768067) (lf 129207314768067)) (lf 15973728446)) (node (node (lf 7527046280383705464964) (lf 8053850119) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 1026922976333430842) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531287650685304900) (lf 1044928583044513828) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3457325)) (node (node (lf 46732801122323) (lf 981870486713860124) (lf 46732801122323) (lf 46732801122323)) (node (lf 855785096552530086) (lf 1103472078054785036) (lf 855785096552530086) (lf 855785096552530086)) (lf 15369789603) (lf 3277151)) (node (node (lf 6936696433977169445004) (lf 102260219002920) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161584323) (lf 1103478677137915946) (lf 14161584323) (lf 14161584323)) (lf 7449960551) (lf 119855827861528))) (node (node (node (lf 11074084997) (lf 1026920777309929483) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 112158239719476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301387) (lf 909828289194442764) (lf 121510062301387) (lf 121510062301387)) (lf 3326217)) (node (node (lf 1695889) (lf 85765396856856) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 8634058123372137234508) (lf 7449468967) (lf 7449468967)) (node (lf 52232909840411) (lf 999900283486847014) (lf 52232909840411) (lf 52232909840411)) (lf 3359035)) (node (node (lf 10256524826167014998022) (lf 819740900531290140) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 102816351084699) (lf 1103490770289606676) (lf 102816351084699) (lf 102816351084699)) (lf 130307497435301) (lf 3424615)) (node (node (lf 6375858207) (lf 119853210615848) (lf 6375858207) (lf 6375858207)) (node (lf 1026932878448541828) (lf 134705074077790) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 24696717360) (lf 85769960259595))) (node (node (node (lf 1630343) (lf 1035930178205564986) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 125352379449396) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376005711) (lf 828753600833699860) (lf 6376005711) (lf 6376005711)) (lf 3227927)) (node (node (lf 2214731785) (lf 112155286732824) (lf 2214731785) (lf 2214731785)) (node (lf 3288670225) (lf 1053962166686449754) (lf 3288670225) (lf 3288670225)) (node (lf 999920078253801626) (lf 1071964475802632260) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211591)) (node (node (lf 50031738740763) (lf 8412697168098940895260) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732412989545260630046) (lf 134702523744288) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 127008828350631) (lf 3424627)) (node (node (lf 10625756950164884619280) (lf 94564442865708) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1712327) (lf 1103512764146368586) (lf 1712327) (lf 1712327)) (lf 2007219) (lf 128652189450280)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102258474123275) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338083) (lf 981879284820557868) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829040083011) (lf 909828288926007304) (lf 58829040083011) (lf 58829040083011)) (lf 25502367860)) (node (node (lf 42334217805837) (lf 9329115220) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351104630041640972) (lf 100063611977782) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6510223437) (lf 7674755344256643710998) (lf 6510223437) (lf 6510223437)) (lf 3260711)) (node (node (lf 1812127763) (lf 128649974677528) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680295) (lf 1103486371437723656) (lf 34638307680295) (lf 34638307680295)) (lf 53332689952801) (lf 3424597)) (node (node (lf 1279039888305635340) (lf 5637570600) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685090977) (lf 1103478676869480486) (lf 12685090977) (lf 12685090977)) (lf 1071986469458690250) (lf 102263909990407))) (node (node (node (lf 1089541) (lf 128649974415371) (lf 1089541) (lf 1089541)) (node (lf 125355869642884) (lf 981886979388424244) (lf 125355869642884) (lf 125355869642884)) (node (lf 8634058123378647646346) (lf 7674512144379207122956) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3227907)) (node (node (lf 385041) (lf 1035953267949748324) (lf 385041) (lf 385041)) (node (lf 8707709976289488486540) (lf 8412697184591615311930) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1827027) (lf 127555698196516) (lf 1827027) (lf 1827027)) (lf 3211569)) (node (node (lf 46732801187861) (lf 774704901304713244) (lf 46732801187861) (lf 46732801187861)) (node (lf 855784546461073558) (lf 1103486371706159116) (lf 855784546461073558) (lf 855784546461073558)) (lf 15772442819) (lf 3408225)) (node (node (lf 8117414155484147122316) (lf 1053944574500093992) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235375299) (lf 134702523875376) (lf 15235375299) (lf 15235375299)) (lf 61030076833839) (lf 128649974185995))) (node (node (node (lf 13221601413) (lf 100064618807350) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 126450682986548) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 828744804740546580) (lf 114912724033677) (lf 114912724033677)) (lf 3260685)) (node (node (lf 1302663) (lf 85769960259608) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 1035940072535146572) (lf 12819243183) (lf 12819243183)) (node (lf 12765696389844702937114) (lf 1044931881982099498) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3522875)) (node (node (lf 100615985488019) (lf 819740902141902876) (lf 100615985488019) (lf 100615985488019)) (node (lf 846779546229620890) (lf 1103473178237517846) (lf 846779546229620890) (lf 846779546229620890)) (lf 9003074083391570215076) (lf 3441003)) (node (node (lf 14966595743) (lf 125351037239336) (lf 14966595743) (lf 14966595743)) (node (lf 1468229558381068294) (lf 1103490773108179006) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 974947) (lf 3489988619))) (node (node (node (lf 79790579942186610048679940) (lf 102262634921995) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167038635) (lf 837769591886659638) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731147) (lf 909828289731313684) (lf 7449731147) (lf 7449731147)) (lf 3162395)) (node (node (lf 5436088337) (lf 125351036878872) (lf 5436088337) (lf 5436088337)) (node (lf 97318457409680) (lf 1035947769116541018) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832853149) (lf 127557308973136) (lf 14832853149) (lf 14832853149)) (lf 3342663)) (node (node (lf 102815008792731) (lf 8634103132980131954716) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564859) (lf 1103496268653133856) (lf 1564859) (lf 1564859)) (lf 1071984270166769830) (lf 3424633)) (node (node (lf 1335331) (lf 8412535047308448284716) (lf 1335331) (lf 1335331)) (node (lf 1630345) (lf 134706148212846) (lf 1630345) (lf 1630345)) (lf 134155586912434) (lf 819749693805658123)))) (node (node (node (node (lf 1335429) (lf 112159514787892) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 1035922480349102124) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291179273090748661770) (lf 5534689831825006821388) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1941725)) (node (node (lf 81000834017453136398098442) (lf 119855828107354) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130304007577771) (lf 1035927977907241014) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912791199888) (lf 999900282681540634) (lf 114912791199888) (lf 114912791199888)) (lf 3457321)) (node (node (lf 14161191059) (lf 8053850136) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 1103496267042521096) (lf 101717107957927) (lf 101717107957927)) (lf 193520556703776) (lf 3359067)) (node (node (lf 121506840682651) (lf 126450682724392) (lf 121506840682651) (lf 121506840682651)) (node (lf 104466222612640) (lf 1103486373450989606) (lf 104466222612640) (lf 104466222612640)) (lf 1071985919098699946) (lf 3489857543))) (node (node (node (lf 4630585349) (lf 9329115188) (lf 4630585349) (lf 4630585349)) (node (lf 56628540153895) (lf 1053944574500094004) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921869) (lf 6051225687487578062860) (lf 44535388921869) (lf 44535388921869)) (lf 3416479)) (node (node (lf 385055) (lf 125352379449355) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 1026922976333529146) (lf 3288719403) (lf 3288719403)) (node (lf 1826967) (lf 828755801064947750) (lf 1826967) (lf 1826967)) (lf 3391797)) (node (node (lf 85771907383428) (lf 774704905868115996) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104751532957909034) (lf 936825696562053132) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1603345245797105732) (lf 3514795)) (node (node (lf 2214846487) (lf 1035940071326973992) (lf 2214846487) (lf 2214846487)) (node (lf 55530505150531) (lf 1103492971191943216) (lf 55530505150531) (lf 55530505150531)) (lf 16040943791) (lf 774704900767711243))) (node (node (node (lf 1105927) (lf 102263641767994) (lf 1105927) (lf 1105927)) (node (lf 1333091880732508196) (lf 1026940568519524404) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8117504253868195217548) (lf 6051252713483388846100) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3244303)) (node (node (lf 1695903) (lf 5637472280) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 119854821228628) (lf 16040452267) (lf 16040452267)) (node (lf 121510733439179) (lf 855785096081817648) (lf 121510733439179) (lf 121510733439179)) (lf 3309887)) (node (node (lf 18143619768341) (lf 837755300651417628) (lf 18143619768341) (lf 18143619768341)) (node (lf 12685107357) (lf 134705744887830) (lf 12685107357) (lf 12685107357)) (lf 13208400242012121219110) (lf 3309935)) (node (node (lf 12819095703) (lf 125352379449384) (lf 12819095703) (lf 12819095703)) (node (lf 15503777987) (lf 1103496271069052996) (lf 15503777987) (lf 15503777987)) (lf 1007699) (lf 102263909990440))) (node (node (node (lf 9740061028098951421958) (lf 1053954470104891403) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8633859947400709554314) (lf 837769594302578742) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448523) (lf 7453367392674450538516) (lf 14027448523) (lf 14027448523)) (lf 3293467)) (node (node (lf 11879456909) (lf 837769590141796376) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 128650914381920) (lf 3959873587) (lf 3959873587)) (lf 53332690034719) (lf 3342667)) (node (node (lf 120409073885339) (lf 819749693805658152) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564831) (lf 1103478676735262756) (lf 1564831) (lf 1564831)) (lf 1925227) (lf 3539321)) (node (node (lf 11208532131) (lf 8633913990591875072044) (lf 11208532131) (lf 11208532131)) (node (lf 1908933) (lf 6051198663690790535176) (lf 1908933) (lf 1908933)) (lf 958517) (lf 94563637493771))))) (node (node (node (node (node (lf 548869) (lf 94566053412875) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 918828890037256236) (lf 12013854883) (lf 12013854883)) (node (lf 15638077577) (lf 828750301493461000) (lf 15638077577) (lf 15638077577)) (lf 206716307161204)) (node (node (lf 352267) (lf 9060483156) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 100062001266742) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 828752501456273430) (lf 14966972619) (lf 14966972619)) (lf 3178785)) (node (node (lf 11879587985) (lf 102261024309272) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 1103458883646619656) (lf 12550824083) (lf 12550824083)) (lf 14967070927) (lf 3539277)) (node (node (lf 8043618172539877081226) (lf 94564442800168) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325087) (lf 1103490771363348516) (lf 12819325087) (lf 12819325087)) (lf 13355992207350703931434) (lf 3416479))) (node (node (node (lf 1204363) (lf 119852807651339) (lf 1204363) (lf 1204363)) (node (lf 125905692565667) (lf 981884780365135924) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314784459) (lf 6272559594774731063308) (lf 129207314784459) (lf 129207314784459)) (lf 1949918)) (node (node (lf 112711552966797) (lf 126452897726560) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577765) (lf 918836586618650682) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728659) (lf 909828290536620064) (lf 1728659) (lf 1728659)) (lf 3375405)) (node (node (lf 14161240211) (lf 774704900767809564) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 1103463281961631756) (lf 105015642841239) (lf 105015642841239)) (lf 15504023779) (lf 3162463)) (node (node (lf 121506840682645) (lf 1053942375476805672) (lf 121506840682645) (lf 121506840682645)) (node (lf 5033730115) (lf 1103503965637296166) (lf 5033730115) (lf 5033730115)) (lf 15906676909) (lf 102263909990424))) (node (node (node (lf 4630814725) (lf 981884783385329718) (lf 4630814725) (lf 4630814725)) (node (lf 127005338427555) (lf 1026932871938015284) (lf 127005338427555) (lf 127005338427555)) (node (lf 1495237412451287052) (lf 1044928581433901068) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3227913)) (node (node (lf 1187975) (lf 128650914381835) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 1053944575440011322) (lf 4228243499) (lf 4228243499)) (node (lf 14966907031) (lf 891813892429758502) (lf 14966907031) (lf 14966907031)) (lf 3359031)) (node (node (lf 30238247673875) (lf 1053928081825628188) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015911276715) (lf 1103473178103300116) (lf 105015911276715) (lf 105015911276715)) (lf 125909316706469) (lf 3506533)) (node (node (lf 6375596059) (lf 125351037141032) (lf 6375596059) (lf 6375596059)) (node (lf 13758931077) (lf 134703463465030) (lf 13758931077) (lf 13758931077)) (lf 24696963152) (lf 1026906486007955484))) (node (node (node (lf 1122439) (lf 102263641866298) (lf 1122439) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 126450683084852) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 6493992585651732906004) (lf 1695823) (lf 1695823)) (lf 3195157)) (node (node (lf 2214731789) (lf 1026915279751708696) (lf 2214731789) (lf 2214731789)) (node (lf 26941189365801) (lf 125352379449428) (lf 26941189365801) (lf 26941189365801)) (node (lf 120410684874907) (lf 909831590682116158) (lf 120410684874907) (lf 120410684874907)) (lf 3227973)) (node (node (lf 32437673631771) (lf 1026906483659014172) (lf 32437673631771) (lf 32437673631771)) (node (lf 11732412989545260630046) (lf 936833393143447578) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 131407277777063) (lf 3482023)) (node (node (lf 10625473221738958618640) (lf 918828887084269612) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1630405) (lf 1103512763877933126) (lf 1630405) (lf 1630405)) (lf 111830139851395718072385586) (lf 125353654517800)))) (node (node (node (node (lf 286739) (lf 100059182432267) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 981879283209945132) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 1044926382142177288) (lf 50033081294923) (lf 50033081294923)) (lf 1007723)) (node (node (lf 1400971) (lf 128652189450324) (lf 1400971) (lf 1400971)) (node (lf 1351106279510458404) (lf 8634058111277509328950) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040845519) (lf 909828289865531414) (lf 16040845519) (lf 16040845519)) (lf 3162407)) (node (node (lf 1204243) (lf 102262634922008) (lf 1204243) (lf 1204243)) (node (lf 11363716796102272647188) (lf 1103475376321282056) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 14967070879) (lf 3260753)) (node (node (lf 15944730714125) (lf 100059182432296) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819308705) (lf 127554355683364) (lf 12819308705) (lf 12819308705)) (lf 131407411962059) (lf 3539325))) (node (node (node (lf 1597587) (lf 125351036878859) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 100063611633716) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8043708269824413548682) (lf 7231790286609372577804) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 15973728446)) (node (node (lf 7527046286980976582794) (lf 9060679776) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 6936768500368374268044) (lf 1053944574500307002) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1531287650685304852) (lf 828759099465662500) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3506477)) (node (node (lf 29139004497941) (lf 1026906483658653724) (lf 29139004497941) (lf 29139004497941)) (node (lf 855785096552530070) (lf 1103473177566429196) (lf 855785096552530070) (lf 855785096552530070)) (lf 15772475619) (lf 3318163)) (node (node (lf 8117288054694580748428) (lf 981886979388424232) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235326147) (lf 101166479269930) (lf 15235326147) (lf 15235326147)) (lf 7449960527) (lf 9060483096))) (node (node (node (lf 13221568645) (lf 1026920779927552054) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 119852807913524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082829) (lf 936849886958714892) (lf 114912724082829) (lf 114912724082829)) (lf 3178765)) (node (node (lf 1302667) (lf 837755296490422296) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 981896877006602316) (lf 7449600047) (lf 7449600047)) (node (lf 50033349713947) (lf 127555698212902) (lf 50033349713947) (lf 50033349713947)) (lf 3391803)) (node (node (lf 10256632912558071889926) (lf 8412535038512355262492) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 855787295844221098) (lf 1103496267847827476) (lf 855787295844221098) (lf 855787295844221098)) (lf 9003074085041039229124) (lf 3457383)) (node (node (lf 10805829787) (lf 1026940568519524392) (lf 10805829787) (lf 10805829787)) (node (lf 1630279) (lf 16443572408) (lf 1630279) (lf 1630279)) (lf 958563) (lf 94560953106443))) (node (node (node (lf 1122313) (lf 1053944574500093963) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 126451891093556) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449747535) (lf 6494019607249497178132) (lf 7449747535) (lf 7449747535)) (lf 3277079)) (node (node (lf 3288473609) (lf 5637570584) (lf 3288473609) (lf 3288473609)) (node (lf 11215841098488869093392) (lf 119854821277786) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 990912328639266970) (lf 127556637884486) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227975)) (node (node (lf 85231410240267290920763402) (lf 981870488727535644) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325111) (lf 1103486373048336416) (lf 12819325111) (lf 12819325111)) (lf 131407143297191) (lf 3252619)) (node (node (lf 10805829789) (lf 1026915279751774252) (lf 10805829789) (lf 10805829789)) (node (lf 15638077639) (lf 134705745363024) (lf 15638077639) (lf 15638077639)) (lf 1859795) (lf 9060679720)))) (node (node (node (node (lf 1106053) (lf 102263909990452) (lf 1106053) (lf 1106053)) (node (lf 55528894275619) (lf 1026915279752134700) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979623499) (lf 127555697967112) (lf 58829979623499) (lf 58829979623499)) (lf 2007277)) (node (node (lf 80999653353768227677749252) (lf 1026940568519524363) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510409228) (lf 8486529194683838267446) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12396644407632502292496) (lf 6051252716781923729434) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3309863)) (node (node (lf 10134659219) (lf 8053751832) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 1103489669972656136) (lf 34638307581975) (lf 34638307581975)) (lf 193520556818512) (lf 3473749)) (node (node (lf 1279038238836817932) (lf 119852807651368) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685025441) (lf 101166210785318) (lf 12685025441) (lf 12685025441)) (lf 1071986469458690218) (lf 85770966892568))) (node (node (node (lf 872488965) (lf 128652189450292) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 102261024309300) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 8191020978444014092300) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3252619)) (node (node (lf 647185) (lf 1053967664244621323) (lf 647185) (lf 647185)) (node (lf 8707709974640019669132) (lf 8486484160886587736122) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728711) (lf 1071957877390688292) (lf 1728711) (lf 1728711)) (lf 3244337)) (node (node (lf 46732801122309) (lf 7527046286976412385308) (lf 46732801122309) (lf 46732801122309)) (node (lf 1515702) (lf 1103490769752735756) (lf 1515702) (lf 1515702)) (lf 15772442787) (lf 3440993)) (node (node (lf 8117414157133615890572) (lf 102262634922024) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8338874188302428700867) (lf 1103486374122078256) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 13503516619794991923246) (lf 9060679704))) (node (node (node (lf 11074183301) (lf 100064887242806) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 128649974677556) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323533) (lf 6051225691885624573972) (lf 130306155323533) (lf 130306155323533)) (lf 3326221)) (node (node (lf 1433735) (lf 94560953106456) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 1053954471044661324) (lf 16040468655) (lf 16040468655)) (node (lf 12765696388194831515674) (lf 936849888971980842) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3162431)) (node (node (lf 12282159251) (lf 8043618171436002656284) (lf 12282159251) (lf 12282159251)) (node (lf 855786745484361882) (lf 1103478675795738646) (lf 855786745484361882) (lf 855786745484361882)) (lf 9003074085041038983332) (lf 3457387)) (node (node (lf 10671579287) (lf 126450683084840) (lf 10671579287) (lf 10671579287)) (node (lf 1468229558850871302) (lf 1103496270666399806) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 974931) (lf 9328558120))) (node (node (node (lf 9739988966106397196292) (lf 102263910498362) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129205167055019) (lf 8043618185729653817398) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989319) (lf 936849887495585812) (lf 6375989319) (lf 6375989319)) (lf 3195163)) (node (node (lf 5436219409) (lf 126450682724376) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 1053962167626055770) (lf 1466419) (lf 1466419)) (node (lf 14832738461) (lf 127558248497246) (lf 14832738461) (lf 14832738461)) (lf 3162443)) (node (node (lf 120407194837147) (lf 1026906485001322524) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292335) (lf 1103503965234642976) (lf 12819292335) (lf 12819292335)) (lf 1071983720075411622) (lf 3449251)) (node (node (lf 2617548835) (lf 8633895976193365557292) (lf 2617548835) (lf 2617548835)) (node (lf 15637995657) (lf 5460866824533992112136) (lf 15637995657) (lf 15637995657)) (lf 991349) (lf 837764092583575563)))) (node (node (node (node (lf 1597573) (lf 9060384820) (lf 1597573) (lf 1597573)) (node (lf 55528088969221) (lf 1053936878858616876) (lf 55528088969221) (lf 55528088969221)) (node (lf 99740291233317385788735498) (lf 5682263784414951669772) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1941693)) (node (node (lf 95118293082253) (lf 119854821228555) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 1053942376416755766) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 8191210137324945391642) (lf 1728595) (lf 1728595)) (lf 3195179)) (node (node (lf 10403111059) (lf 1053967664244621336) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 1103503963624030216) (lf 101717107957911) (lf 101717107957911)) (lf 1859683) (lf 3391835)) (node (node (lf 86322065875085) (lf 8053489704) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466222547104) (lf 1103489671985922086) (lf 104466222547104) (lf 104466222547104)) (lf 15906726117) (lf 9060122648))) (node (node (node (lf 1409392645) (lf 837769595577647158) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 102262634922036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 6051252709085342334988) (lf 42336231399437) (lf 42336231399437)) (lf 3482023)) (node (node (lf 647199) (lf 125353654681700) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 102262635233338) (lf 3288719399) (lf 3288719399)) (node (lf 1630359) (lf 828759099599880230) (lf 1630359) (lf 1630359)) (lf 3424565)) (node (node (lf 10470203538) (lf 819740897712701468) (lf 10470203538) (lf 10470203538)) (node (lf 11585104751532957909018) (lf 134705744805900) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1603345245797105700) (lf 3375461)) (node (node (lf 4228128799) (lf 1053954470104891432) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 1103496269726875696) (lf 55531042086981) (lf 55531042086981)) (lf 16040911055) (lf 85770967089180))) (node (node (node (lf 73735) (lf 102260219002891) (lf 73735) (lf 73735)) (node (lf 1333091880732508168) (lf 1035947767908483124) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8707800064226900869260) (lf 6125039689778361270292) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3260687)) (node (node (lf 1695919) (lf 125351036780568) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 125351037239380) (lf 12819226791) (lf 12819226791)) (node (lf 121510733373595) (lf 909828291610361904) (lf 121510733373595) (lf 121510733373595)) (lf 3350935)) (node (node (lf 13745439023113) (lf 8486421093999130017820) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548461) (lf 1103472078994309146) (lf 1548461) (lf 1548461)) (lf 131407277777123) (lf 3375473)) (node (node (lf 14966579351) (lf 126451891093544) (lf 14966579351) (lf 14966579351)) (node (lf 1695943) (lf 134705745264708) (lf 1695943) (lf 1695943)) (lf 1007667) (lf 112155286634507))) (node (node (node (lf 79174032212100) (lf 112159246712908) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913991695816810634) (lf 8412634131997808754742) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448519) (lf 7674728321559367811092) (lf 14027448519) (lf 14027448519)) (lf 3391773)) (node (node (lf 14026940557) (lf 981884780365135896) (lf 14026940557) (lf 14026940557)) (node (lf 12550856883) (lf 1035953266674679908) (lf 12550856883) (lf 12550856883)) (lf 12913153249393756454942) (lf 3375437)) (node (node (lf 120409073868947) (lf 837764092583575592) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309487) (lf 134702523777060) (lf 105015911309487) (lf 105015911309487)) (lf 61030076604459) (lf 3187075)) (node (node (lf 11476967587) (lf 837764096744439852) (lf 11476967587) (lf 11476967587)) (node (lf 1613961) (lf 6124985639985762959368) (lf 1613961) (lf 1613961)) (lf 2007269) (lf 981879282806915083))))))
set_option maxRecDepth 524288 in
private def p27085 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x370e6e180748d671acc1774d8f80d2363a716c535006538ae36086ad8ece1ab20d7c06903a2056a0d6c1af0c4206b2709c2c101e60bba35ac06903a2384a34fc6b50d3d01fe024807e9c53012407c8d2a8cf7021433d436d8dba0db233dc1730cf609aa351c35b06a519ee351867a8dbb1cbc36e4cdf99be096460a4e2799920c5c64746fd8dbe1bf26a3c04d1a8d389632786758efe19d2711c08d03b63862710c21d1a15387e01883cc8cbf07f411840c38186197c3ad872d09fd371e6e3826a9a1f023c68744cf899e344270ec48b0aed386e32f80c29a5b01346964e198216385e24080e09c2b18ec04d4e1382b6006c03f4e118752367a377c0870c6d1976061865d0ede1bbc6fb4e0f8dd6190a31cc05f011218e46fc4e0d875237b26c2c2c51b09382e37686f98f021be2704c08f05a20382219c0910865381e08381f28cb3030c32c865d0efe1dbc32186ef00ee001c1e84437812210da702c06b05a603826ffc1c5010a37fa701c0cd1c03037c17a4697862e1a5a6ffc1151bfb0c5c31b4df59bea10da6fdc037013537e6234805f1b690f4e02f83d29be737cc0614df780be0f5a6fac02501c137ce32e864700f1198e33180c2829b017c0b0814c9be303246f7c0db05e937b62bf841e9bd7191c386494782c2251a6f4c659018509fe13f82409bcf017c12b803b00e91ade32386b69b6705840768259057e1a5a6c6c1b906d51a5e02f8db30e5e1a5c11f800f000a36326d9c05f0c9619c46d94de580be05840a846db8eb61b6a6cac0c31b2a07b26ccc0150186366431946a58e5e1a926f0c1c5010a3782373c76f0dcd378e0ff82b48deb1b7c37a4de186ce05bc36e872f0cf918ee31d80c29bbf014c14f8ddd83fe08aa32dc65b0185366e19d80c31b3605ba0f3c18903cd370e6e181e69bb70e3419a4dd980be039404b80771baf191c32942678676099a6bec06b1af93756043826692d3097434e87788d9f1e1c367494780be03b40de81e7029619b434446a38eb61a8a152c0fd0549245638886df0cad23e646988f914ae04c44a348d391a604bc099896891a7245409a88d2854b0a9417a4dd385a6092a304c6090f0b18543b987870f093746360869d8ece1a72320c6410e3135f61698d7c8e3f1e1c38f47758eee1dd2330c66101851c4e3c387129b9f17f417d830c9b9b0bec1854dcb890603826e4c06903ba0c8c0ad4dc78186366434f4dc583f6156c12246938ede1a4a6e1c6890c8f1dbc3234dc180c205326dbc16103cd18de03086368d9b1e443664d6b8bfa0c2c6b586088ca31e043284d118bce1854688876a9b531e0434f468f80c636da31dc6590efe193a31cc6f5018618ec33146318d1e1a5c31886390c861bcc6d44dbf8cba030a6d4cda900f136f606183d30cba36ee3b786ee9b731a5c39786f29b6f07ec1204db587520f626d9c0750006052a6d8c09705de194435ac7810d6936be048847d01c136b66d680c29b5736ac061466d8ede19b26d6c66d0ede19726d5c65f1a76052a31bc0c30cba18dc33681528d7318e435c4da9800e0f4a334c77f0cd1364e0308d929b4f018401d80ed02c2360603a80c31b02190a6d2c75b0cf536266c4868e9b47070c0a54da18efe1a3a33bc7810ced1bae3bf86ea9b3f030c32e86370dde0f426cec0c31b3719dc6ccc7810cb5365e07981e7018636566c08686830b02340c24d93822a3646061865d0c6e19b40a64d8f822e056a337c66f0eb61a526c6c14b00ea362e3348d898efe190a333c7810ccd08d604782349a6302446984d878c721a5a3a9c7870ea509fe34b80c30c72198211ac2db04fd08b6116801d0469061e04681869b0b07ec11f4187823e061a6c1c2ef01861acc6c0c77f0cb135fe03582df1afb07f412547658b9218fe31f87649af7007c018822a8f071e0c30a4d7982060bd203fc10100fd35de04681869aeb081c10485f49aab0d8427b8d548c8319043bd4d7383ca14626b8c0a108c935be30086069adb05ac0c94d6b8ee61af63c386bc9acb185428d8d650f0935a610180329acf07fc029822e8d8f1e443634d658f0e1cd2699c30d0d7f185469986be8c7b18f43c286148edb1db42f34d638d021c563bb87149ac31c9439e86d28e3b1e4438e4d5f86a20d4c182827c9ab335642fa4d5d8d02356e3bb86be9ab300b401785389aaf083416e827c9aab07c405081b29a3317a468c4d5385b609ea6a8c2d904f9116e2d084f3084e116a6a7c7750eee1cda6a6c20103fe0d526a5c35106aa023c0ff82db04f9352626384c10251351e033810300fd34961d88d249a8b024424283b1086d350e1ad83548daf1dfc36b4d4186be188a69fc0cd01ba07ca69ec6f11a771d6c3374d398ac217d269bc0d301b200ca69ac6150e8634ce3bb87888407080410185f49a63121c21b4d2f891e0382696c1011a57019c03f47278efe1c9a694c1170279349e24b86eb0efe1c22692c091090a10ba691c1d503e5348604883ab089611f42174d1f8b5217ac68ec4f706c6188a68dc5eb1a330d8468bc4f70c453456308841709a2344e30a871d1a231e443c14d0f85ba09fa686c20504f5342e2fb86090a7e34263b987418f0e1d02683c28f1a0b185435687670f15340e308841709ad340609381828c1b17dc306460b8bee180c3054cff840a0b641294cfd847a0972303c5f70c0d) (q (ReplayFast.packedGroup 6 0xca34fc2bd05de1a7c6ea4f11857a07e414382689b5b06f46d681509e1f0d2c6a94f0d855203f40564f0b873a069c3114f0986de0bfc1a74f0789ee029c0db4f058a4214fa0a2c119030104fe0a2801b027d3c0e1e2854e9e0317e43c44eff8bf61daa77ec0ff09393bee34281969df31cf43aa4ee59dca111a77bc76b1deb18fc2e64ef38e321e22778c7130e8214f42f084ac9ddf1e0c3a585849ddb1dac3a885869dd709d46a14ee98a521652773c4f3084e13a2771c4f51dc53b963a586fe9dc705f42754721810a022475a84a10e423b8638a84ae8e6f1cd439b87130eea12bc2eb86069db73b6c1864edf8a5a14ac0194edd8bee18f276dc5d90c0d3b660be8ed7894613aa76ac089010e1612769c135032d06560f181949da31d443b54ecf84ea165a766c6d30e4a1352765c6150ba6181a764c78305f61b341a04ec786ea3b16284862a9d870bec1a04ec183fe09f275fc08901063ae275ec089010e3ada75dc7750ea93ae624a84449d6f148c2c34eb58942135a759c0630de636ec6c38dbf00160902758c08b01f60382757c01b04553ab627984ee9d5701540554ea980ae08c2753c6510dd93a961ec8ea39c1e01e2750c1d50212385a3b6c0610eda34f40a9436785820d9a74fc5ff04613a76297859486db0b041b686609d3700f41ec8e999c1e01da74bc04901553a5608f81ae8a0f141c25184e89d27075c08f81809d2316a42314e8f89c63402746c2d505e93a2e0e4831702953a2607580430882026a72cc59f1cb13a1e01d80789c5b14dc7164e85834a01440a24e83862e38ca713c6f507a1366e04382c71b35371e04382c70676371a673ce2719cd3a060d58e7f872e188a22bc2a908ad39f60fb8de71b1208fa653c391194d39ee23686f69cf301a40ee80e09cef0b5c3144e758726188a739c037088201dc738cdd7013139be2d0859a9cdb16ec3134e6b820637b2734cdc9003634aa733c5290a9d399616b82f486e70dcc0704e6385aa078470c4d2f83c234ba730c52f0b35397e1d283d09cbb168c15b4e3183ba01a47184e5b864e17d2697c2e31a5d3966294859a9caf08bc2a285f49cab0bec19e42ad88820262155c2ad0556188a729c2fd067e1b343c14e518dee198c32186f500f2001c1e84e4f8312050a119c5490465393619c816e9c97080c1194d8580f236246c24e498c8e01e2723c3a507b1115e22b80ac9c8b168c1584e4383ba363a159c1c3022a3702157c2b30c3e0aba720c709092d38fe2d086229c7b34d42a04e3b805a08ca71cc11d0be938de32586b905dd0ebe2d182b4875b0ebc1d685f49c6b014c1568459015938560e386f69c1b01d46c58da29bff0c6c36386ba9bf704046f6c04b1a5537a63c4873b0a2d37661b081b29b8b03a4020828d0f2136e638287888d6736843594db58d2a34ec0a94db382c2368a6d8cdb907b1369e08a81528f23020c6d8478f8106385213fc06304fd18e623886388c630194318478d837a369a133c08704cd1e2e07884968f0f02246f64781811238323bfc47b0a091dde1658dfe8edf01946e2476d88e636d23b3c0831bb105360de814c8ebb06f46d943d388d60f4a3adc0831bf501e602f807880eb017c03a407b80be01ea03bc05f00ed01f602f807c8b0b183c2c245878c1e161a2c1c60f0b051606307858089ab184426a44d18c2213422a0c5f90a8105be042816e847f018c11f409b8106026a134c08704d105c6042817082e702140b943d580ca0f5204bc083012d1076044841c87a301941e843d980ca0f621ebc06507ad090e0318242848b018c122424180c609020a9c06102a5053e030814e82a301840a8414b80c2052a20dc089083502660418098813b020c04e4757892a110a187c5fd061d0c362fe830c862317f418844b38bf612ca258c5fb096112be2fd84ae861717f4185426b810e09aa20fc089083d0cf6309833c89af184426b44d38c22134a1a1c61306850d063098340867f184c19f44ad8bf612b22a1c5f90a8514f62fc853c8a7f17e429f474d8eee1db23a1c7770e991b2e3bb86ca8e7b1ddc3a147018f0e1c02354c7870d5119fe3c3867e802b1dbc00a46f78efe37a2370c77f0ded1b5637086d48d8b1b8436246b18dc21ac2342c6e10d091cee39e873a8e4b1cf439247198e7a1c62382c73d0e091a0e39e86828ea31d9c3ab474f8ece1d3a381c7670e051d163b387448bcf1e442f3474b8f221d42398c7910e951b7e36f87308e231b7c38846e98dbe1ba2397c72f0eb91a36397868c8e5b1d6c396468b8eb61a2a319c7810c651b963c086e48c2b1e3c30a47898f1a18523b5c78b0c2918d63c486148bcf1dac2f340158c6a0052319c6330029370e076805f1b8538ce19d81c5058e0d9a6c2c0631b09368e08a80611b45374e0358dd29b9b17f46e64d57811e355a6a8c08f1aa1354e0478d52885f024421740b1811602c2056c08b015915462ff8550849701ac1254431812210c221ac0910869094e0358252849f01ac127424d80d60932128c06b04a10a0e047828284f7023c13d427d811e09f2686c08f1a190a06047828082b701a40ad40ab811602aa054c08b015102be04580ae8a9f17fc2a745578bfe155a2a9c5ff0aa515562ff85549a0302346804183811a060a0c0c08d030133fe0358cfe9c630b8c6e54e2f8b4a188a03fc06900fd) (ReplayFast.packedGroup 6 0xd42673c0eb038e063c26682ad1c4a339a7cec4f5036d3dde0fb8f03859a0902724c4971c921c32730c52f0b39369e2b48f569a2f0b6414e82f499fb1144679c3ab085d339e089818f02e1337e16180e91b7d138e2718d7699bb35d41254cd786ba345a659c4cd02e5329e0e18da6992701840e58660991f12941da85f4991b13946924c87858a09120a2c19f028931060e48152982b13cc2108506975f04646bb4b638912163c1da843094a71d44391496786b23c22468ca5316c62344099896696c704bc09a891294a723d44a2813114a52d663cb87ab026a1e7a3e2cb590f7e04cc3e24b59826204bc40f48b580d6093401480e090db1dcc3a0853c90d70d6431148618a4614f242bc5d70bb23e72429c3790c55214630f861d036606c402880ac88c7109c231483f8a4e3f6a419c095102f1dac3818448902336e43ab47f98b5a14942c047f186c616a405382b48fcf0f0c1e480328faf015405847958122023c73045998bfa3eaa208c0d1082219ec1af833701a60244045808f0b3215ec72c85a70b860ad415b82e5041e1e523d3ccbd199215fc668479581a200a41258795118a215c3f888c9047a16b4668479590a2181c3b987790d7a1a746e68811106633f43eb45998cf60d7c19b80910116023c3fc87950f4e39642d1859b0fce0ad415b85990a3e0b9410785ab0b92205c29f47a78fd2034c06887ed0b8616b467c479590a219ec1af833701a60344048808f0f2a336467986070ee61d043d385c3118215fc67c47a78122022c0478e590b46166c45a82b70a3e083c29f479581a200a4125867b06be0cdc06987a70f2a20fc2e1479581a200a412587a70f2a33e241fc7950122022c0478e590b46213c15a82b705ca083c2e48f05102f1cf43b147958122023c2d585ad0f2a214a3fcc0d10052092c19b88c510ae1fc43d3c23d199d1e562d185988833149c20ac3e30ae51046208820f0f4e20fc33d835f050a0cdc7bb80d1018a024404580270032023c014824b0fba3a7c69584150612205c11882f91cb2169c43882b505ca1fe411d823d10da149c20c85791925106640b87a70f2a022c0138019029217d42518861028221940998c2b082e106460180e5006e1e3a3fccc8904ba30340af869b0d7a0c3a20acc8f199230546738cdf02c2329a208c7a70f2a20fc33d835f066e3ddc06880c50122022c0408019011e00a415b85a90b46169c12587dd1a56216c438886b0822087440b4411996632a46208c8718121054208823b047205240a380e5006e366233dccd710ee0cdc41f86031eee1fe41b286070c0617dc047808d0ee61dc4363863d0c22177c3078baf16b22d8c18d82c503f6070c08a867a8ff3335c19b883f0ff23ddc06880c500521f74175824b05ea323465f831719b93ab627d851a99af3f244048fd305fa184c44a85fb19ae3ab43b587511fb223241318f5b06ca344446286290b56160c28f8523117e16947814fdb8af2153a688c6050a4a34427ecc091011e16842cd851f0a5e344430288c49d5b0244046849f09423ab44504cd781a6031424e83371f9220244598883112a02440158019011e125466b88c91cb222fc1e683bf19d5335e1318cd69faf14842fc8d109fab00a41254fd39f92215a7e8cf210a313f3e38c84ac9f9b022c0138019011a05040da4f699ed2373a7e5c4f708c13f263098fc78bee3f1631e8fc38ee618327aec6071eba1dca7e0c3650c513efe30987889f7b110421d8c4c9f773da41864fb98b5618a27dbc6031f6b184c7d44fb38116023c15a82af0b4e3e1a7d8c7450d813ebe17c812f06193eb617c830c9ad7086417c8d6a882731740c68c22881f103c2098d989df73bec30a48518c0618044284fab8d7e37327d4c5f70c113e9e30986349f4b1c6c7cf4fa382663e7a7d0c41709a13e7e25084ae9f3b12bc7cdc30d0e371b1438d4f998116009c00c808d028206b22afc55f0be93e5e3b5863f0b8d3e561af808b0032023c0148d411f273a7c15b4f9184c60d042c187510da11d963b2876a9f1f12f43154f8d8ed61d1429e4f8b8ea2160a7c4c5270be93e1e00c802904613c0e2bc8f029f0b3b442c14f83812202347b34f818c2618f27bfc5230a7d3d6e3098f5a9ed31b147b44f7d85f634ca7bdc091011a3de625184ee9eef009c067815a8c8319042574f7585ca172a7b9c0d1018a0bd27b8c63f0ed53b8677086349de73bcc2564f6f8c2218f27b6c62107413dae2fb86070ee61d0431e85db0a7d3da63be86069ecf128c28484f09ecb0b64102824c9ec7362c0a54f6185a63d5a7afc05501593d762fe863c9eb7098c3c186cd06793d66105820d0be93d5e0fe824c9c1711c41d483d91c16107a7aac4751ea70ea42ad83d89ea3156c1eb4f4f886210dc7a6c4f31dad3d2e04484730ded3d2616581cd1b7d3d1e0ec834b03013d1608381d301c13d0e0838f4183aa038279fc1ff04f53cf625084d29e7734243034f39887a10ec6174f378bee3cd63c2860a9d773aec2c14f338b923cc631f87789d333a641e84f2f8b3a16842174f2d891a189a795c10901f630d2751c46b1d460f5a794c037087a0262793c4cd08353c9602b81409e47375c04b4f218e761e2278fc5a10b2d3c7616f824a9e3704941a485091aed3c660888115183d3c5e0928d769b2301846c84f1580b6152c1184f1380b6))) (q (q (ReplayFast.packedGroup 6 0x132251ec6130c1e28f2724c0f11c91366e0e28d9a9b8f07146e3479181d21e42734c489207536e630b8f929aaf03c47e94cdf8106337a686c0631e9132ce0788ea28edb072c3b6463981e218e25d8c5a320690106020901096cf018c80b4b65838e32ca231c4f308c52d8623c8f50855b03ac1564b3985aa3d12595c0eb1ce5099e16382668f0f11d43c3478188e21e023bfc1cd0efd1dbe164876e8ecf00dc3b348a580b6410220dc4690835225e16990389113076c81240e7807e039a442c4f71fed214627a8ed888af03fc22b482b820639a23adc0e50eb51f3e2cf8ee889c7076c27147b58ac640ca39cc1db1d1d1c1e2c88d568d5f0b64686458d8ab63eaa223c5e109ad0d0e04280871d850a4624782dd01c1065e1488889088e3b4438187070d0a1f3c042808909f6163426a8899032e1f24357873909f61f3c1a184390bfa021404184950a361dac0f18b61114a2cac42880ff16cd065e3e780850106065c09787b48e47125428b458d8f9e0d0c5b28722888f0a441a180890106021c2d1859f1b7218442c687ff112e221411083bf052a3d6c223458d852222246dc858d0b461f3c1a184390c3e0224041808709ca22945d88b391dde02bc41580fb01fa0d2c1cf4f5b8d621c1a452c7cf068605f441588a49b730a442fe8db91ddf0a44768c3430f9e22925b2c70311492d862d180850106021c3088613113221bc0be8b6105462caa452cebf0d5d16360428089010e2d942c68b6090571c1c38186b11055222614887cf06861abc75f87070e061ac441a882b90f620ac2d1886e90f717f4309876a905717f43b5861310de167c415483586ea18aa415c083010e21a440087f6903718b41cf85ab1ee9200611082948fbf1f7c401859f10091f7e2d385a3116d1abe1a180890106021c45585a30b3e20044528221052a1abc3828447077e22223e7c3430f9e17f43ef8ebd1036183c3b587031d7e229240dc60f0b4e1dac3818ebf10011fee0fe824a8fbf183c2fe8ed08f9f183c2fe8089010e3bbc0448083010e341414985c50ed61c0c22243438bfa022404387cf0b3e169c2d2887d0ff6183c76885850b0e16ac2f1862906ca3d6c1a147cf8f9e17f443d85a1116e183c768860f010a022404385850b0e16ac2f187830d9a18a41a0837510d11f3e40d87cf0b4616a443e8ebd0a461d5439e86ff0fbd206e043808304420a543558d5b0d6217f418585df0c291f3e3fd85a1100a3af429187550e7a1f3c37fc21d0a7d0d0e1ba885885230a4437f881b0b520d0a37fc82b20c220bc14880890106111437f874b1d7a20d42d18342905741844179067103612544155067852217142fc8089010e168441a860f1ddd418614885a706871fcc17587d4852320ec3ea80850112021c83382910b56418c40786030c0e1dcc35486cf20c220d42c385e30c520d941ba834310294186041808720d50a460448083010e41842e485850fe61d8441a86a90b3e0a42835c5a30b3e1fcc148c82f04360a42833c7550eea419c3038603101d41a61ba8628a0cf1d4c3b085c920cb16ac831c3790c5141862d385a3105e20d475e87530ec2172282fc2d304a14176016801b0461196632c8001001a3a6282dc1fd049d416637b9057801a0f4282ac5290b3e1542797cf2f0b2d3cc62e68f310c19414e0778faaa0a317cc19843d5874a0f52827c2871c25413624482dd0b26170a7d5cea51f55321e0fd8c86a097142476b504980ae050a823c5270ae141161aa82991a95410e57483bf15a9138e09384e29d2f03e474b50418532152c81fc1ff045d40f6299803288370e9c21d841aa077164c7a74d51840a354281cc56704a140de08f8dc8928b168429a84250b29249e4938945126a087449d49458432086c4a24927924e24bc1108928a06b09d415850338bd217bc818cd75205f0b4c126502d874a11ac7448653205736ec1e84f038ab63c0a814c4f7036d409e0cd80aa895b12842564f219e421472812c4e50305408e2f584c8a03f06f480f50218bfe350280fc0f31b2140760de901b8222370280cc1cb1b811e163098784835306a431141ed81da07b2073c19101cd405e04381fb0c65039e073809899cf0114673501580da01ac2b95013862e1d72808c28d0135403e3bc860ca01b1a2c0f6500b83ee08fa804c35d0305401e3628310a00b1bdc6c88643000601d2801c1fb04fd1a3e162868e9cfb095c73e50018b7218a27ffc7730d7a3eb22f3c6070bce1dc27fec6f11b7634ec6df80091b81304e2938550981f304c607469785961a5a7fdc66902953fe621385949fef16a405384649b27070c6c94ff58ee61af41854ff3843a37325fcc18d17f13a9600980051d493f9603480671fc93fc632186eb07a13a9e75380989fdf08c47f6c5a70c453a6e1d28e9a9fd73c147f4cfb106153f9e42588a7047a1f8a3d9c7990f661e8a7f2cc851fca300c0348067180b05746024fe580d232140338c06990b32140b0816318a93216630815f190936d66da8244982709546094f0786c63c1a3d9c23d0f652d661ba8359073d1f163e28b589fc713d4311471b8e36373a7f0c06b00d20e0c17f8334995f096412b8cae9fbf004c1ec4fdd8b4e155a7edc06d00d6149c2b94fd980d601a41bc83329f27186c7c94fd38c921bc41e8800700ed0d9e0df83669f5718c41204e2586b6) (ReplayFast.packedGroup 6 0x12942fa48ff8c22183c56648c3a1fe01540da48ad8fce153a41bc321069d208e1e485528ebf1574398875e903b04cc699481b86ea436a304c4a30be9175e2438430825b214409643bb8c1e18f2096d0c106ba04b41dd8a4314b6298c1ba8f89144e182c3bc877b092a18fc39d85170a3a13ec0f1881a89fb1de43a7855c877704b41dd8a59094229c48608a4d082e29846d68d1321ad0eee860812d1b5a0eec7c484fd0bae1284304841721ae1c7c39a849521e118261ae881d1446357c30181650c0e1dcc38f90e11e79175e1ae88231482357c20b8165092a438487444fd86ba295c41b8a4b0942357c0b28495106a13ec28b873309a5111e24984fb0a2d1116293910487770d7452884a114c21e243928a6902ca421c79a8a28825b43042eb812d0bfa435450a86351ab63e24548908d0432274a10ac57102df0b84125413785f234ca096c445094217f486a87890e323bcc257812b026604b409b8609088e41d447485fd21aa1e2439284a1077222b431a8d5b06ba062419c89011a2223fc68183bb1a2a059404284fb09fa05bc33c82150af23f6c41f861d0c4e18ac0d881b50b7e17041c38eb0842b230c10a48ff95aa149c2bc90c4915b0bdc17c8d4b218e2a0a223c3b9094217f486a86351ab61e24392818906722b4445888ad143244041dd8d1502ca071c6a5816f05ee0c2c22386788c1311142fe90d50c6a356c50f9075153d11168618ae5141a2b2c24a84448baf41b42fe8a851f12182430785d70bfa1e2438c8f5d095e04cc47f46098bfa2a3c50982f91d961b14185821913a1175e2eb8608950b17f456d8a090c6a356c7c48a8505f20c2c10c89c2a20f149c2a950758c220d7484381650f121c9479e84fb20e9352e1ae8d4a9f130d747c4510587c615c2881c4fb0c55105629385790829435e87084d0842b005410a908c888f085400a444595ba17f456d878915962bac20b8705088a024c54582f90c2a1b1479081e3211a435c145812b088e05940d650f1a1c2145a6a5d0f11a9642a42aa801d0c3a43fa880cad121de2bbc6818afca1ff06c40da80fb0159430e86a835d15ba2bac5658417210e430c78450ab8942340a7c4c96705fe42ac42990630a22130c16e8f890b852bb6308860f15d93e262ff8f88a1fb3b2c362830b0bbe176430450fb8bbe0c2a428c50910a143e65308fc49d773aec3034adb8c22183c56d50f785d63bda87ac2eb051d43ce17c8603063543c62f8852d215143be57784a115c943b686e834e9deb181c77a8778a1d714942d6858294c318443078a60a1d3145c39984d4a1cf12542e350e585d62662534ca5b148a340c53450e386a20d4c04790dca1c313ec41a50df811a023c1a950dd860a0c1c01950db86a6023c6af4d338bfa34ca86bc5fd061a435c6ad85d30c6943661ba839ca1af17f41868fbb0d7e4356308860f15ed434e308860f151d3b2e3be8eca9abf0dd46af835321a30b7431450ab85fe0e0c8558334a19f0d3c38385f4a19b12546f450cb83e20e7a864c2190615431e0b28d02a18b41e42a950c382ca098422350358b4a40d2860c5ff0b4a335a85fc221204b40947b54a9f953e278485ec21921193d763018f5c9de718447794f31892a3cc285dc495012a111285cc7750c1942de0f28fd0886b0eac21a506d8c2241b276dcedb0ba6177c7dd50b583ca064a342c5fd0d021a146ad86150bbe0c32859cfb11e0942c6110821d130d42be19b839ca15b088410e898ca15735441a750a986aa0d4416d827c9db717dc76d498584422612853c5f1069d429610d9070a14708644ea50258bb240927e7cd5b21193cee17f835690c33cec430474790c23f3c3a34d7189ee35c269acd3510c1428609984ae9de7128477945e785f2179a778c3bf1de1427e0998856a13b098415b509b805a09f284cc22120e13e6e2f4857089673e6c259507ba0f61d1a84bc3870c55425639887709a1714843008d0a945b180451650939f620c42273c4e70be93bce2fd8ef29feb3fd4305509180a602c2847c221211b0be41855007a00e18522f5c5eb0c45422e1108095052942261ac908785fe0dbc1a850859a0a0a52841c13510ad420617c9078a0ff3ec41874ec98e8e1d24362871920fa0c3a42bc8571d9141f62f284b0a0f71c642594539876a14e283cc20f061541de23e8430a0eb0e0c31550738762121421850718c1e148c837cd350a7d3fd617c8ff4a0db17f47e24d4f8a32353c303506b8bee17e4536506782ca3b0a830c02f003e0502820c49b01c140ee3a5875ea073184c2fe8f7c98ef1c643a345d189120b7481c4447888e173c2e8858714a6135a223c78318ee1c742235039850600c421b5035878a20fa819c1d7023e060a764c6070ee61af43898ec8a04b3fd43064edb8c7a18d43b98d5b1db5405e2908f8ca0231d4c3b085c68e9b18143a64fff8a461bfa7fbcd5b06213f4e0ad84c89f5700cc1838f93894e17d27bacef10ee53d6e0ab8129894e04a2399c71d0e653d4600f82309e93073c1cf4f458046035c1414eef85e60ae2776cd4f0c193ba61e285549db33ffc30543cb879608a42aa4755826a185463b86c50bc60c323a6c74d0ea936b62fb85fb14b131e60308dac98ef183c7764c6198ee318428a8c789da3081416c82829d9312bc2f2830c9d47184c7644e8f8bf604d477d4e739d26)) (q (ReplayFast.packedGroup 6 0x463a8cdc03b00ed466601b8096822b04540b851979eb209ea8cac4cb2327121c67951918996060a6cac2c11b29463e12d8074a31b0b2c37b518b875211c41ec5189806e01da8c3c09511d1461617e833ea30738244b3833698a711bc23c8c529b07021c15e82871b051ba63748656a3030134118822b0b4e153a8bfc20505b2092a8bec04b028145ee006801304fd45e68b884ef09d6154c2ebc3ab0bad45de23d846f0a2d38862cf8e20a2eb0b8412845e78bfa179a7b5c5f91ed617542e9906ea2e744dc26451718bde13ac27783b50bad45be313850922db121c217516b81ee11b46c15011a02216028b4c05b22653bf62278efca2cf142488c51659ac2134a6afc5f91abd33be2ad8ceea0a70afc8295163839e06020d4c1ab035145860cf81829be7017c6f947d1811e022c15787d0a2bf072c80d4e17820a019c0f08e16a20711c47f3c3a907a13f6e08f888887170e2c3114fc18396054a710c5290b2d373e24a8d64915f440c28c48a981de01e2453c21d1fd5228e2978ece910f164c2184867826a3eb2425c2fb067d20a617e831a8fc70cdc7f247af80da01a4320c4a30a12132229fc53f0fc515d632086068a7f1ebc41488af0a7e15e4451821d0aea22a42918f7f1c421d2430186c5109637347f088668aeb1ebc2dc85748a7f22bc41487af00da01ac2b98fdb0a3e228c10e853e8f5f22bc2ba88a70c02181c3bc874f0b561dcc35e87af1fce15742ed8edc8f5f3f8443388290f5e373c09988868aeb22bc2ba88a70c02181c3b886c720c6212c7f38fc106360bf48348866a2bb3b3c13a90a69d9f168c767457580d601b42ba8579114615dc831851f1096180c7108828a28715bc88d4d5788d6355a80ec15d20394436053910ca1b713d486d43cb8b520f2a2e8c5930ba12ec61ad8bb0808303a402044638b42118a0bdc4f502f541ae2d391429ffb17f4835440f8112103a267c611099d36361678d8c9fa317e47e84dab80c236aa785c3611e150db60df836c88bf01847fe445d88be187422e4e99807a01da0a6c1611aae34ec0a6801100063a628adc2f305e203828acc5c10c51372e0848dca9adb35b46aecd5d1b9d455e31482dd201e0d4c09281829ac704bc7dd44af894204c42578d631ad9455616b8f42a2a70df41bd80e0a1b30d6486c515185720adc1788282a29f0a641a9514d92ce0dbc14c839e9ddf027c777514b8b2e1abc2bb5149a23a3e4a8a3c0f9015913a627a84e8a28b19dc32244e989d213bc28381db01c1450e29682270aa145060e78d76a27f06dc0d981191e49438e1818d76990b00cc0bc90e2980f098c1474c05990a301c6028c02a27b02340478354a2670244899513b83c20d42880d11d0c1105ee0bd9100a273098c19e4ddd8a5215446ee805b0a9d0ab602182ac950717c41008a82a26f075c08f815aa26b07646bb4eaf805a3aba899c3ab006544c616d8282a24b44944f8512f8afe09a21d9c3b3085d36b62fe8dac9bc30b1c6f0512d85be09326f0c33b1bc134de27a84ab02f634dc2eb84ee9a6f13d427484eb086205ec69b417782ee13aa895c03b196532be88e85f4982300e403b4c09982230246578ca8a253086412e512784323732892ca3f04c629c2891c4b504053776294859b1bba1542890c4ad141d4476180911ca23f12e42fa5119894613a2608d119182144761818032a2370b84126511984b609546065117982e338488ac259199d444e25383030be93f2e0538fcaa22317cc1964ea38bfa3a8a608ccbf195e304232cc0650cb1443e02c81409c73046c71c510d89ee3a42274c4f509d10ede25283b6a21707ec6e3510993b608f457d5105813e06ca880c4ab09d543e60ac84c8a1d3168c2ff90f121f209d429485a30b36165c24490e106c60244217802521d143e62ff85a31a390dce1b88372a1e313d46a050e98b7a0dd4070817506a543861b1809f05e60ad2862c2612189436e0be84eea18b10342c350c3943a088453750718a4616026fac4891be940f61ae838702ea0d42807c38521a20d3a6f0c1131bc12bc630790c48a6317d4298903c9427078c7e8453fa01e14fa096d071025a284c4288af11f8d41c6509812d15ce04b45368b010c1e17ec3c4871910a22bcc780cfa312412b6e48a84969427214456d8f0114264312780cadb0bf2430c42885f921f12b6e56d88510bf2435478089f1142a18d438a8fa311d13c0656d837520e2128442890d506ba206c41a816509f6134c3928f00a0e3214457b90d50c5216ac83850d78dc2193a807c745201d431e2888626a0e317e431e878320e21d843a585c921330a1c8204adb90a2426456d90c58bf23f12861c22121f93426684860ca18313ec2d5862ea13317e45068aeb213229622f3c6030bcd34266848f7ea14b432c0704df5812237d283ac73d1e09261610e8984a0db05940d84e3b80ae38ea820c5230b053ec610e8fb09a6b183c69a4fe9843623627d8d08d1f623dfa509c6110c1e284a7c5c2211f133fa47bf4f358c6a356c39e8ecb8616178c29f4af18c22183c5784d5f8ed6148c7c54d4b8bf2429268ac5250c0a16b4689c23d0ab934463148d03891e18aa24cc4992081294e5298580959b17e48384a9f877e12b463b85428e8f0efc3a34a8f836206cc542c05102812a0e2a7805b045529a62d584fb0c4d295e17585c89497) (ReplayFast.packedGroup 6 0xb3c23c845f18f2021c0068c2707b215647b2528198722fdc07680db03fa369c7ab8c310ab2159c61d84791d363c54617518fa31e308a93fd17f010e309a93ec29905e949ee189824aa4f303c46f94c53859230ec15e8c2924ca314a93bc2c1059e30a461d810b0906381293ac5591bed49ce8bf8c26a4e3121c61b526f85a63d841289253184549b623483a7083936d6004814a994f0cec0b942458392018418b8ca71b7e18dc349800f0489329e004800b1b6919be15d82d305aa309461681fb062e09143378ca6a4d71bdc34386610dba0c4c19283671c66307419c8c1f02c236ac6db810f24b148e60de81bf065730741958c2c9bcb042c61a846b08da48e46184d899b1201e2629c10317ee041c610810b186a038c0658c53184a49b4935824c9b17362c6f2526d81c6040c5fb810b186a041c6108c53184a032c9378c3124da0932937c1071842040c5fb810b186a038c0a6526d81c6040c5fb810b186a041c6108c53096e3092935cb2708d611b4618922f186d314e0438161037a0b1412b878d0d2e11b42378c2d18a630da934c16102b6307274ac1cb038e070460e8c1f1d2a3082933d24119fe49962b38c38a4c70fb461a52618afa0a0a92fc40918714976033810301c1496e19c92598312060292bc1bf05821bda92ac087058e36fa929c2571e2730ac1928c24875b0eb4789525180d62c9c8c78075184600d40fe803d00660eb4617524f98560c9460e524d986e171462950778b8a30a26eac287184d225e0808f2b17ee096c283c03b248d091e103820503fa0abc1ad834f072208140fe835b056e168c2d4861d040e350c1578247049200c4016806b036e060c44b8c35021641dc2838fd4912f08141428c270ab20ce40fa846b112e30ec1648dd4912f08140fe82af0492225c61c5235871a30aa6eacdd5246a1a8225bcb270412081c25b4e1788ee385c61b524b8b8a30d2924c3991855491e0788078a48b0c94615524388f20f5a920c321185548fe1d483a718620fac6175003810e400a91ec25918722fdc2e28407186903de07b82cd04b2163270bc47108d630cc61a80911c2d48ee60e9239898e30da91bc82b185548d66dd83d6a42b18947958db18b8a30ea629c625187520ae89b8c1f03760714610838f18591ad661c8401185e0fdc2038c3118a6156c1d28db1080230bc04382cd00c6156c3b78479074a0c4c35a8c21185620ac616840707b2485461a52338ab60e9423c83d8a4630d8c04f81b69e73183c79c44b7896e17d2917c4c11ae936de0768db682ef13d40bb4f398c22184c55c4c7f9e7231fa916d22d190210fc61a522d888210ec6194b1b962e479458d465f8bfe197a915c05b079948a60288142a3cb01542ff91e4a44f01640a151e58756479270fc5ff003a387a912c8d911ba04d446552239eca3d8415b4d919b22117c910c01107a1487e65a8ccf04ae305a90ec125030141f609a907d1a65206e1ac881aa43713d47bc52198c26183c4384e61892a14726b0c1351a652196308861310c9294e20b8a5309a13476145828918cd325e1ac913c8f2b168c3ca4c5d8b52347226bcd6109ad315e048808f1cc1104e2098c56987f30fc64b818f18b905a63298dbb2205059e0b381691b312fee047808d05fe350a5fccbf917f5485e047808d07063cea90ac6f52351484e047808d24211a8e047808d0d4548461ac8352a41f128c278520d806200bc184520b8b4a153a7a2c2b705723d1470450a586c64292904c529005e09d41838ecf1cb2350c244817f085d481e04780911cb1481613a835b1762480e15b80fd015548061a685f4a3ff142431351fd923a125448851f9a3f229628fdc4230b2947e61df8a4c9b7317b430d8029011e0064045913d1b7219ea858c0f101de2efa0a7c111029d090e0fb82570485428e4cc8a65043627b250bd0b12146285a8fbc5ff0af547d60be9088a14b456c85251f39c1e440a8f8c27512cd47be16682bf178547b60fb91eb857e09028f4ce0f00f5479e37586e2a3cb11441e651e38392406a8f0c0f11d31477e4b9813515c9477647d82211241476e4b5813312914766491813314dd475e1318340a3ab0f8c2bb51d38a5e165a8e8c85322aa418a689c6051a253aee29285ad1d7537466e89128a39f075441a51cd869a1ce486747318e621aea8e5c52f239316e42cb4e739ce613c28e3c37507354716018824aa387087481251c18b72418a8dfc6110c6946f62d38550a37704040f95149a29200ca8aac48f22a944ee2dc86269983144c3154cab891e121c74e4c0f83b644ea414c23d1051302e6558c0f181532ae655825904ae32c2655ccab04b633020f5c51503d546e602f80ef057a386a6e2c2c11b8946de25c8cdca36b187430f81b2a28f00c40148023003a0d748764ea983fa3aa271bd18f04b638da024c049228d46ce4fd89e5043a25fa273c4e706a946c62d1827506a60d3c2f881251112166a477c5fb0bfa23ba8d7c5a50aad46b608c811d09d5372e04782dd1b95327e0dd81c1037e327a64dc087010a326a2c6c4790b1946ae0728078a35306fc07a86629a07340c2e151a785ba0a0a8d2ccb519c2095466751a3a2a618aa62fc5fb0c7931666128c59031a317a8d0c9dd133e08844c6519f8432086c536519da33a28ac10c89f4a33b087410d89e29fab3f54070518f8076)))) (q (q (ReplayFast.packedGroup 6 0x30c26f3c2831c4a09f2103d245040d354e20f833924c12ce659385f5068b158c61c4207805a092a00ac015057600b41258015068a30ec1678206868b005415d802d251502ee2b585f4817338946a88356802b02d415d810f005e006c010802701ba309416682cb057e0b1461d8c2d1852309c00a8b3924ba30845fb80b9067243741a58345183e02ec8228c230c4a170c61b8d53024612ac60e843702c230cc6f3914516c9354e59383298abe30e205dcc25058a309c05c802f004e008400d82cd187600b459385911f5502e661282bf1852037401382bb002a0b2c616802101c20b14613802d05e6354a00acc25059a30ec2448c33091a30c41d4848f186e0b1461382bf18520b2c61680bb01720aec087802d0b7609f4141829906720d2c6118c1f03ee2d9433c801500760ca281bc5910be939a623684fb206e307c25f8c311cd230cc26691030de21cb42824e699b9200bc81b8e6925370e346144f4f8912163c7a74e6985860af461d8e69184d463e0e6882b064630b278cc57b18710dae61081bd0626038c0628c2905c203740378161021a30ac1908c2d24ee0dac61c86d90ace191c7ab918e9b8705840de810f00063c6492c8dc2a4cb0724323806125024954613864300121bdc1658c2524ca3d926c5c1c902c20f4c6c58f61a50201da1e9c1c900c24a040008007000600ec0a58c230ce619b47b086f50ab20f4c618856f18764a6623782cf1b7d4a5e0318c27010e190c37b8c2b252b30b40df929387323082948c25911514a3e9248c20a4eb125c21c92531a4949be9408493186648b42348496a4a7132c27f4fc18d32368437a864307b2001c03d465d8cba0734397d23518591976940847900ca0b240438e1b0dee198c69d86430dea1cbc32e855b184a3d8482f8c23062600ec03c926f183a48847e0465d810e0b2423c806525021972397c0652502198c37a92748b6f0b4c17a846b090e371c6198df90de61cbc9298c27059215fc2db525385a60a142438c331bf21bb46d4928f0dea19341af9281053245fc102829d184632ac8a8803b06de01e46169253059e30740e48638a51f3d941268c2703ea44be164912e9b8f15646e38c2505a60bd41af92230b4e15ea6e3c40917ee1564235928100ca03742ad8c3b091e0b5c2e186250afa30b46da8e0901c2309c04681fb1b8e307a6dac2cb00d230740e4831718560e64610816106d61b6436d866d1b6a386a22fc45f07a14a363128c2ca513361c6435287897630c2941c3f318614a06078832881bb037461891b787e630e20e9c03d185d037606e8c2503a630740ee8c2d059606e40eb8c1f010a363461a81d1184203d40ef8c3700c611ac70d872d2287145428141d39b1a30d40e98c2108d603d472ec14d0651074e6c68c3508d60374612925f039e074c5fb8c1f185a03c43bb4da387de30c26c6c403187115c67ac8282896f03bc194d25f17ed037606e80db164e46dc61540dda4be0372103d2411859055625b8569049903760aa8c3b183a2fdc2b880dd06510556946925f02aa037460e415583fa0814613820702aa30840e781d3183e0d5c6168c2b06760e64203cc27184630a4157828712fd0ca661081d3185a073c60f80db0652092c94683131876368c33886dd1b190ca661081d3185a073c60f8155040e081461383570676236a06ecbf702aa03b40b0832918764a340fe82051846309c01d80750c86192c33486b9080e30b482780dc880f06e472e432997ee0584941832900764a04611432982c2055420380ed03720ca403a80091ec50ca62b8805f02aa06e407684071c1a360460f82cf03b230b20aac0c901b6450c0aa83290496007469543298652493a8a1c329183a032406d914317ee34ac00e92450495450e1948c1d01b615c461d8c2b25120c943fd432981b60ca4189925f17ee05542b881611876308494481cf03aa07f47ab8f19186e450c2ac8c311f8211dc94343298192036c125801d03fa0ca46958bf70ae24a2461d4e5d9b82076478c4329a4be055606d8bf702aa3d5c1288c2324a6397460e415598722fdc02f81b90192036c2ac85670ad230ec6188479251e30740ee81d703a230b460f8c21059e02140768e9b0cb630bc6d48155049645fc0fa8c2704ce0a1417582f51851055606a80cf164e0924929832902aa0eb4611528f9872159c61d8569186211e494780db049607f46118e5d97ee30ac12d8c2907320e3472e8c20a51f30c42ac81b906264a1c0a8528d81b64a2e932824ca513308c12d80dd9872037461452878ce61bd41eb52858e5a1bc22b8d2850ae23082942c0db164e058460e8c2b250a30948dbc325236d4a169418161183a12fc61880ed0372017c0ee8c2d059e075c60f80851b7e36ec5b0457183a215c460e528388f211ec618922f897630da3c6c4bf186115c60b08c21185630e41cc8c290b8a100c61a4407862645fc61382c9010e036c12581fd1846082412885ab03721e3425b8c3108f2364407a8c35080e15c23c6cbf70f1a30e423c85691861397661c8bf701da30b40dc80db00be397418987fb22fe09446118c270ad2159c6188c3b08f24954323919a9cbb30e45fb80ed185a036c59392811846096c61480dd18760b3c9418c310ad209347b28c27245e021c61b847b18f1037606e80c901b6159c73285c31eca0d7c72e52838372) (q (ReplayFast.packedGroup 6 0x40bc614412982ca09ac094802d040e107a094d1b71862048c016847918760b84094825284d700b413582df065f4904125426b824600b41359281096e30d46148dd3080a0c0c197869117ed09ae2ac8c2d1872158c2b3826b236e30c461d862f88f2107e0918c1d010a070c08780150c6d09ae8db8c31187611e40918c1d038602140308015021e00bc016831304d630a425b824b22fe196c33180df184e19dc37a833b02e6132c7978437083e30ca2c8c2d505b630a461384b704b2400a263c6951859101e0918c1d0042009c06e8e63021630b4702831718490c5618a8078865309649488315800a08fa135c2d3005a49ea117c015021e00b431b82078626093a094c3030251074e33e86dd1d05048e00a810f005e2c9c08f81210246307c0428207062a0ca461d82d705c60b741708c29185a309c61284b70676018c0e98c31098e30dc7a78c3316ca11cc6ce41d3840e0ca461d82e1184a0b7461381fb0036032c16b8c290b2230e408f8c1f05c630b419d812106ae0c54091810f005a2c9c20381d302e619f43528267050a395a0e9c01b040e032c1948c3b05c2309416b8c29002a34ac5fb8063096e0c5408f8c1f010a132c11786450cb611c42358c33186a4a4469081d2845f132c103832918760b5c1718121023e0b741ab8c1f185a309c19d801b019630a41708c250b22101c0fd8015187234ac5fb80df005e00b46d486e504ce09ac142857d045e10dc29d854b186630bc1d48417007a0f022c8c2591a562fda194c315040e047c60f80850246048400a8b27065230a416882d3184e30942c8862f0d6a2fdc6158c390db634e461846db984a018c23c865b0d2303b4949462f8b221a44103832918520b4c6128063023e307c16a8c2d05a2309c19d81fb02420d5c18a8085002a411432d862f1862156c78186b517ee01cc485462f840e0ca4614811f05aa04842d58d490c5d164608f8c1f040e0ca461482d5185a0b44613833b05a630940fd831501be0054087802f1b5219dc13581730afa15fc265843718650ca61948c2518560484091802d064a2ce41274329a47a12dc25e8c3708f60ca2267c5c5099d0ca618a8063023e307c04280151b7e36ec3308d87097e30c42ad83199fbe3c0a18ac11f183e071c23f42078f1a0ca461d8315004e008406e831901c2081c612801501c6497c2c68bf6862b0c546168207184a0ca436d8c3a865300bc08f812102460c64013802101ba03845938207184a30e42af90dd01c60c546168063183e021400a85f50c4a30dc0e38e1b0e5a0ca4619858f25150ca60e384cd0a090c6618a8c2d040e3094031811f183e021400a846710560ca418c8c310db634c218cc329040e30944158319184e119c18a8c2d00c6047c60f8085002a122c242848d186e30cc61d81c7099a198c37e8787247e13c65fb82590d290ca61038c2510560c64613811f183e048c2c88c31091612142468c3709e230cc61d81c7099a15fc19489d08b23081c612882b0632309c2338063023e307c04280150b2234c661d848f091230dc61981c71c2116460fd8467023e307c00a8f030ab61a6480186f5038e164461b83a9090e30ca415c315185a20ac5fb80ef01da30a4653c391184120ae94084cf880a30d218cc315185a0c64615832310550c662338315185a081c6128063023e307c04280151c3619846df86631b4a361c6dd86fd063230ec26784851862156c2c880131e061b6e91e8695a46a30a22c8c46707b1133e08f8c1f010a00542338207184a018c70d8da50cc61bf418c810f005a30cc194828306722d9423fc4bd186d0ca66198c3b08ce021400a80630cc61bf46df8dbb0afa0ca42668c3709163d4c618441f87520f62194c467083e0ea41d38c3107ce30ba18cc467021e00b4246848f091230c461b8c33099a2d941d48d52862b081c6128063023e307c0428121002a043c0168365038a11fc3bf86951b4a0c54233848d091e12243318c31186e30cc37e84cd16ca0ea419d9145083d0c5623f812302422c9c19486951b4a11fc3bf811f183e07141b28207184a048c090810f005e00b486e9037062a30cc9428de71a62309c2658ca6862b00bc23f877f023e307c0e28207184a048409190dd0d2a1b6c6d28365021e00b45928b270b22379c613833b1c6617d40b98319062a147c267459180c62c9c2be85f50b22442a81bc47f0efe047c60f8207184a00bc090812321ba1a546d28365021e00b45938c37253a30cc5b2833b184e40dc6f3529d983e4a14945c437086213cc275528580c615f42c9910ba216309a86ecb2721ba30dc2398c331e9f3d3c2fa50dd964e131c618928508e230ca34ac47f0efe047c60f81c5040e30940318085002a386c86e8c370d2a11ac2638c308d2b0484091847f023e307c0e28085002a081c61280630efe386c013802101ba119c07090dd186e1a541b2802d164e30d470c810518522fdc12c9263186211c461992850ab21a3c61385931bcd4a162e192618b1e17d286ec46d08ee498c618477f8042009c06e80e3250203842418c3488ff047c60f8207184a008401380dd18764374071928101c230d423f848108fa30c461b8c33099a1dfa8a2c57d1bce309a3bfcf55250a1dfa86ecc3b023e307c0e28207184a018c0428015208a36fc6dd84bf16c230c2822c121023e11ec23c8c371a92) (ReplayFast.packedGroup 6 0x18c461d8f03184a30e420685b7092119f61fd8c2e8cdf329c6164637a4d23082317ce6505ea0b54314458998724a0c6c68c350b1230e22c8d1f300f116266e392350c55089612b81f70076491c112868d0c950cbe169832e8487090c2b1c03b1b11013e0278d2a8a0b30a4611850385a249f2267c2f5050a44ba226d27118650d9e1b38180886f159c7b2441f8302307a18fc46b1c8d0c566188c25057e019494084670b8a30ec244848f186630dc04483a91b3e005406e81cb183a497c5fb91030de61bd46c3864d063e0c52195cc3b091230cc2478c3707520224032928108ce081461382bd1b3e3a540e581cd06550cbe0aa8c3882a730ac20f8c29058e021c20380ed06260c941978c1d186a31e408580dd08ce054c702441f858e09840438407247203b4189805f01ba0b9420f825b185630e4611832524d607f460e843700ee01ac00a8035007a30bc89983e9186611c461844378c8610dc36b836786720d9a21bc01501ba190c32486d70d1638cc6db9259183d107e2039239062630a425b801501ba49046168437083e30ac192831d183a49446e18f62886f30b4613808d183e3cec19d87dc883f101c18984b7002a0ce417f83670db2191c928440782c2493a1b5d05f020e30840858c35068b30ac197c313064a0c8460e8d8b18590c7e189815a863314a42aa425382b60c7c88f424585c2159c45a422f85a60cba0bfc5a3057105ce0e08f4a82530fbc61c412398422fdc0b08123025230a4397806d186211c461980b7018201ac6128c2b01ae031c2338b27062e39f461182f5054e39d4226849c8247054c06e812305ae38620a9c091186630e42388da2825301ac0948c24824730845fb8c290246119c06e80e1025230941b58bf70246058405b80c10ff630e461185671c6e33fc6ea4129a0264a32091c2e105c630948098c2c802b2c9c01791b7186204a460f8125024e0054233847908ee11c461d8c37186613949308436802b04a460f8123183a00540878021004e037418c8c3702a605cc61d817f091e03841178c351e56388c0828c2118522fdc0b0901e845f46dc618817318760c6461b822f24be2fdc0918c1d002a01840a9841f02fe39440e4928c845f05cc61d822f184a0c6461b8021004e0914610925f22aa2fdc12c8c28848b054c18c8c37083e46dc61881231cba30720b9c153063230dc0b98c29024630741178c25083e00548db8c310ab6094a0b9d1b7186208bc612855b063230dc0a9841f0246307400a8021004e48f40b981bd1842497c7508bf701ee30d20a9c22f184a46dc6188123183a00541a28153099e30ec2ad8245185a0b5416d8c29184e48f42e2868f186a1a6437a8f55246630cc6908c2e82a7037c1178c25063230dc8db8c310246307408780b3250212dc61a8c29080e0b5c16881531876309c338855b2511133e1178c250246307400a810f05c60b746168c2703920c5c3774345845e309418c8c370252307c0918c1d002a043c2728c3301120d142678c3b05c630b40e48dfc899f0d140948c1f063230dc2728c33099608bc61291b71862048c60e80150ab609147058c2d0afe0b6c613434581be0c6461b8123183a043c0599281096e30d4614840705ae0b440a98c3b184e19ac37c8344845f08bc0948c1f024e049459c43458252307c8db8c31099613943c08c32845f0d141698c29096e048c60e82df185a072416c8c27010e08ba1a2c129183e049c017801b0042009c0168b27049609341a28cae883f008401380dd01c64a04070848118690c6609191b709f604a460f81270991094e122872e82ff04a460f802f005a021c0448c2702fe30ca103c593234d05fe2448593050605fc21b41739d6645ec1ec41298252081c61d8123183a02148db8c31002a008401380dd05ae1dfc0b980e124ba041c0858bf7184230d40b0846b1b2505ce1038c3b024630740e18085236e30c4030801508ce12243318c330dea3f9a094c2071876048c60e81c3010a46dc6188061002a30a425b82530cc61bd409484891fce30ca094cc29096e048c60e81c3002a021403082530cc61b7c0948c2502e630ac18b8c2d040e30ec3128c37024630741038c3b038600bc59385050a06132c2668c33086e10bc2c4838f071230843118515089a30d2129c123183a04a46128173062e30b41038c3b236e30c423b81d38c4a30da0b9cc2902e604a461291b71862048c60e8021004e03740e98c2d04a6119c2358e1701c23cac5fb875d1841094e61484b7083d074e0b984b7025230940918c1d0eee46dc6188123183a008401380dd08ce11ac0708c35020a3cac5fb9013184105ce25b8207187604a46128123183a070c8db8c31021e00bc06f82e305ba30b461383170676074c20f817308e2132c61985bd086d081e0948c25024630740e191b7186200542ad8479040e0c6461484b7099e094c5fb83170b2230b218cc207236e30c40948c250ab6048c60e82d10cde309a103d1b7186204a4612855b0246307418c84b7040e158c6144319a36e30c423c8129184a156c0918c1d0386021403080150cc2198c6c386f50c5e30a491e83188c5f048c60e8129184a094c2b1cc2b062e0e34616426b9bf230ca129d1b70c5e30c2103d1b71862048c60e810f0042009c06e80e32502038461a848108fa30dc3b68c32825300b41358129096e))) (q (q (ReplayFast.packedGroup 6 0x54e1898007183a30b40e480f701c6497c5fb805f02a61a5c73e8259184630e4614815582aa1bdc6d58643000601da0aac0f7000e3074071925f17ee021c0048c270296229469d8c2f0c923a620a9d25f17ee03dc0038c1d02c2308411b8c2d01c6005406e8777066a307c17f81f10301001e07b80e324be2fdc02f801501ba001c0838c2102a61bac123815524d2101c6158c25064612fc6168c31037e0b2c82c415582aa0914612424781ee37940034155a48a09140aa8c24848b1e340a986eb01ee001c0838c21021630d4071925f17ee11ac5b0910307ae30ec6198559209a309c1628659038211fa0aac1530dd603dc00380cb24be2fdc593836b0ab233742628c311bca37da0a9c007164e054c61284b91aea374c78981538e12190c92f8bf702a6095c61c8c23185603dc00381071842042c61a80e3019a005406e8b27097e12e425e82531862080c61b854508d63c5428a8497185e10e49378f19076a14bc218415381ee001c0838c21021630d425f84bd186230dc23581c102a60b2c6158e691859001e3c68d8d000e190c3758c2902aa309415f925f17ee03dc12c8da1002a30d4086846b07a2004c11f8313035d001e00a80dd02b630a40aa8c25062611fc15f925f17ee096407b847702a607046108f2b248e0ca40038e270d31054e07b80e324be2fdc02f8d8d02a630d20aac01501ba49140ad41539ca2000492340f781ee30b40aa8267186a054c1228c1d0396493207bc15501ee09ac618415582aa309c0478267186a03dc618806d02a6037412380e105ba36c2123c15301ee30c41338c35091a36c20aac24702a6055461282bf24be2fdc25b805f010e36fc92f8bf702a60554612825904ce30d4323832b185e03dc1f38c30865700f49234315837a3082135c1c9039a48ea133c0f7025304a4618424781ee30c41238c3708da498a123c0f7250d091607b878c83a70e3c61540f7848e0f3c0a98155184a0afc92f8bf704b212dc06e80f7062a11ac61d81d3184e023c16e80e100d23074122879304cd09160e4832b1859074e0aa8c2524be2fdc0a9825901ee30ec1e78315048a30b4171826b0656307473c808d183e071c0e9432b8396074a153c4db030509ae0aa8c25010e11ac92f8bf702a60afc12c84b704cf017c728424582aa30940fd808708d6497c5fb8153057e096425b805f1ca211ac92f8bf702a6055461282bf04b2091411f86991b42190c94880071c4d09160e4824482ab054c0aa82e118763634925415582aa091e6c68c3482ab30e40a9815502db159c6d8415582aa30c40a982e501ba41dc126832b1169054e614815302da0cbc612416d82da30d4614815300da0374133824708de11a461d8c3305ae0244070424784d6091c61382c5010e497c5fb8c2b02da30d49408c290b12017c6df869304ff321c189833684d730ac614838d2529099e1238c2703f60b1492f8bf7185605b461a92811852054c02f80df08ce122c242848d186e30cc61d8267231e072c60e4267810e198435284ce848f497c5fb824704ae1412123c16d186a4a04614815300da162406e8c2b04ce38241238467091612142468c23186e30cc61d81f701123ddc1668d87054e09fa133cc2b02da30d49408c2902a601b42c48c3924be2fdc02f80dd184e021c162868f0d26361c135826701c2119c2458661186e0a9e8c78c931839099e61380910fd2099c619426b984e021c940925f17ee017c16b82d5187630b494a929884cf15842b2859d187615fc3f642478a0630a20b6cc2918720fbc0a9cc390806054c618858901ba30d41238c3302da309c0478e091c0a30940348c1d24be2fdc133863905961cba133c1bd039219ba0b6cc310b12497c5fb8c35048e30cc6fc86f31b0e05b461282c5190e099c31c8245862648dc60e416d84c230c42c4925f17ee30d41238c331bf21bb437c81531872037403587b505a63f541228e050b3a259c61d808d059215fc3c08c1f0c7205b44384247986a054c06e80911c0a3094618846b2502162492f8bf700be091c61d82d701c2008c0348c1d04ce309c2c9828306ea36d4616426788d6497c5fb928100be30ac1c68c2d252a0c5c92a8693190d091e235925f17ee4a042c4805f002a0374166826b04ae308c6158399071a308461681bf0a06309c94b92551b761a4c1ec876f000e0c4c934807682a730c40a98e0108ce162492f8bf7048e30949248c2101da363461a82a71876123c2448267186e30cc6dd80891a1a1cba153d25f17ee0b341358257184630ac14c838d184e4a5432e8639089909ae92f8bf725021632133d25f17ee3634244826b1869091e70086210c3a16242338c392446159c61d8247186a0a9c133928e854f45fc6be82b684cf497c5fb80ed080e3a6c33e42479872497c5fb85b7186e1974613917f249207e61a28c2082a730c406f849105ea119c92f8bf700be005406e82850c62187c14e82a7184e308c04381f904ae30946158399071a30840db8c2d01da06fc0a982c70cc2417c6e986a5048e099c20f4631964e1a32248c5891862497c5fb8b271b1a30d42488e65091230cc6fc86f50c9a491c01d8c23054e1a32248c4671862497c5fb85891b1a30d494086311d4a2c9c61d8f03184a12446198487186e19746138d170d1b39d4615449188ce30c42c4925f17ee363461a92811d4a) (ReplayFast.packedGroup 6 0x1d0e3008fa88e671bf4096472f89e6412a37ec5a919ad1bbe29d857a8dbb29c436dc5f70d2a3f1236bc1f107411ad630288288d2f189c2d590e68d2b29847638a3c8d230b843fd468d9f52181c2ed886c8cfb3ccc30344d389423e7c269812b20d919c609885748cdf17fc7f64661826a064a32ec32d02b5142e28580e10a1e468a285c50d1cd905de28581768cb3025468282968b3b16e474e859d0b461aba31bc52f0a660a0a318c121061117461ba90008b6f0d740be90a88b13087484986fe8ac3328c6448161181914f62fd8ee088ff11fc31545358b42335a282c37508fe20d218cc59f0631140e10e84c4863b18a42cb8365063913c61ac91c689bf14242518ee6899f1d8c263c7431a2513162fe8f34896f08843a086bd1d950536235814c892306f40f4448d8ace45d2245c5bf0c4d12161e291ae88ff0e741cd91550c5102be07d80ae816f1bb432283d1016e01da226c43b1bd1107e2398f26880f491c2358ff087df015c02981b487a718d42ed853c879f04640c141cf8232073c0c140ab80a202aa1dac5190e6613421d6c59b056e122467e436d8b423fe21b5c34b09c50d9e2d1827506b60ada1a2ccd31976095c60d432fa112259c1b7811f1eca0cd2194c3bf0a790c8e293857910450c76130833c862b16a415782b90c420d6c2e88460858b174c7e342999aa20cd2135d009069d099e28990f8803f00bc00f813a84a7286424a8a06849702442438f408017002c6248c43050e311a123c1cf2375091617f90e2847f14d4525422f85f2358a102c095210907e62d685c683a7169c2aa416d8b5638820aad05522f1054e35f90bc8297168c13a859a8253109c73741238b4216a4096410d81fe02a207bc5a91f95037623681cd0ded030609f8c0480eb04648b0401583223712007c361073d002e0058cd5051632c2005c28d051232b2004c0f51cf5001e2d08e9c8007002c189800f184a001c60e800301ee00246be8c2318a649ca004d25f0012005407b400ba4be002407b800b002b3634086400b801e30940018007183a03dc03a8c2d0016309c6298c2303fa08ba005c075185a003c612800b000e307492f8bf7001230840b080f701c6005406e82050246307c70680350076308c14c822a80eb03dc0858c35001e30940058007183a497c5fb80091842058400180c1017a038c16783d3187601d432192651ff5048e1a58f471e1e35dc27a9230801f30ac00182cb185a0afc94d400b8006002c61282bf0596131a005c0091842000c06080f7018a497c5fb80dd001630b41609277185230d41a2800e8017000c060814a8013000c07b810718520b0461682bd184e0b0c61d82bf24ce3092001c0f700060024618812300163caa091c00324be048c07b810d001204a2091c00301ee042c61a80091862002e236922e8013001c60e80f724be11ac23c8477186a3cac61d8123186d000e004800b184a000c0a5d241000e307407b80e30196497c5fb82511afe308c12d8c291872042c0838569186a30840a68c30800700240038c1d24be2fdc0aa8007183a000c18a8003000e30740e58c370012002c612816d029630a490a80f6800700240058c2502da001c60e80f701c6497c5fb805f1b02000c01d8dab18460c4c0a9416d81ee005406e8b27010e02240428c271866307c102834b1e8e3c3c7688d770b46137c1c592308017002492f8bf7000e30740058155985605841c78c20801700240038c1d01ee038c92f8bf700be2c94594800b0c8619240e9868b184206f46db86f7010a3bea005c00b01ee038c92f807d17ed052e0038c1d01ee041c61081bd01c6497c5fb805f2009002e004925f09e100260038c1d01ee038c92f8bf700be30b40e4800b1852041c61081610012309418b8e7d187205546114009801630a40048c2d001f497c5fb8d7d184600ec07b8007183a041c6108161021630d40e480e300be45fc61392550c8e3d82005c00924be2fdc005825b04b207e461181fd1849002e07b80e324be2fdc02f8007183a30b40e4800b1b7e1a4c336814b184a0c5c11f800f1881052e004925f17ee052c01d8c2302a707f407b80cb0495052e0048007183a30b40e4925f17ee017c07b80e300161bdc32180cb002a03746c0926918421fec0a58c22801700246168007183a03dc06580c7002a021c04480010016309c6198153184607fc8b48c2f03f205b43218da1047e1fec612423f862e08fa0fcc0f70196497c5fb8259049630920b6c0f701c6497c5fb801501ba0cac03a8f2b0c6d054e0048007183a30b492f8bf704b6054c61283170fb1054e93f8009985a054c0048c248297225c07b400983f200240008313000e30740e480f701c6497c5fb814b1852041c61081611ec601da0a5c1f9010a307c0438c2700120c4c0038c1d039203dc92f8bf7002a03740b68f2b184205840a589470ce2062436e836682db30e40b68f6483f30c4c0038c1d039203dc07180cb24be2fdc02f86f71b7e190c3438dbb0cda091c0fc8245185230bc195825b1872308c6d38f571862156418f4247800e30740e480f701c6497c5fb805f002a037461a8f2b021630846148db306da307c92d8db6848b001c60e81c924be2fdc02f80f701c61bdc32180c7018a0054593849303f230a40868c2b063a091444b8c22848b07f41d641f981ee497c5fb810703f1)) (q (ReplayFast.packedGroup 6 0x14fc3cf83370f6e3f843d787ab0f4a1eb484186130f2e13dc3d4885309f61132010c017004614fc19b8fe10f5e00844098839103e209425084af0f7e13dc40c837910a613ec01281e31a9e0ed430084171061009627b88190c420e7c1728f308043005c19b87af1fc2008442e8fc911210086099885710e61c6c44e40178046186430e853f01b20354063806b00d2019c02e80250042005c11981411fca07cc0ce81a909ee13d42178fd900da215441c889110fe22740998c0318da315463a807300e208ec11c81470292103a036c0d9004a10bc00b802102823f940f1806d103e203440c80d7104901b606c8025085e01a400b802102823f940f1806d0726182c3b9877b0e261cec28c84fb0992127c8508e6110f10e4e7f281e31086211c099873718ea316c26685188467008c30c86210c3a0364012879f0f561edc841879709ee13d43d4842f0f5a18442508233073a0d947ec87a30c16179c3b987710a3e1c4c36384ad21e60efc3d987b10af24052119c7ad0a7e1e7c841879703c606a406b8fd90f45035e30587730ef61c4c39d84ad1f7a1472060c2551619008e01180c101ae08ca18bcd3b1aad08ce0108017027a031c06a81f30a7e0cdc3e28c61080631ea06bc021002e04f4036806b00d2345c26485f30f8a0cd41c68c590f95030601180d701aa031c03580690042005c06081f3027a1f147ec8fe106f231640c083350f9617b473a839305ea300433785a30f8e2fe420940c189f6008c11987af01aa031c0f980c106ca0c5c3cb87ab0f4a1e8c5fb87ac862f008400b813d0fc503060108017027a01ac0348067066e1f140608c5518da0c5c639423381aa031c0f9833721b1008e5ff853f115e224463387b703c61ebc44e80230722318c315402386c201ac03380170046445c604820f1d3e188c119854918ba22ec54f887e98cf22bc29f889117fe1edc0f1838f0f5e18ac44e8c6389f6146439a87131f4620e2457cbff03c6318c1c788af0a7d318e29f81e300d6019c62c8c09072222be457860c97ff0d8406a802117fe2a3c19b87af21b235da62cc0170046318c1154bff802e00840a08bff06c206dc6008379001d300603580690552188c2f68ddb18b12ffe1b080d7018e0bd45fec379073d1f2e035806717fa1f2c5ff825518011f2e12b825b18d51f1e3e587c723861efa631c35f002e008c74f8fee98b301ac03485ed06612fe600b8021031204ec00180d700d6019c011908905060abc1cc8c5904ae2fe25fec06b00ce318c5fe825918cd08ce0358067002e008c6048233222d34d62ff859f0c4534c66d086432521348623583d09a1b18042d6867c86670d8c19948318dba34344184d1d8c2a176c2a04333814e16a415c40b3816601da18bc06b00d20d9418b83330f45345e036806b00d2414426444fd8a4213f2686c06d00d6341629785b90aed33fe0f8910499fb168c77585ed0c45335e2fc901699ab17d41a691968a0b0d641ba90df0a09334e8a9847e934b180430189a48ae30b6c2b84cb185fa0bec5144c3f878a482a093c12721fd30f629681fd0aa1285e21e875a8d63285c8514413882630fc0c8818b187913863588c068087110402183a5063e479c1e0445f8b4e0ad2006cd91001a117a135c4e504d50ece2708487076509ae122826b1aed05ce28a8172989315fc452491588d210f424b8915013515b61d2856c9497292c8a4456d80ca11e46de43f7809a34ac0658f5707fe07f41fb85670ad646021fbcc4907ee15b2624c04d1a56032c7ab81fd189208c22b6c04d1a56032c7ab83ff03fa15b48c04cad8a4a16b45294ca7a092489c2aa4c8b8c023aea642c14b09123b3a63cc053046114de2d1853704e6165a629c079105200e4001435786b609d41d7426b84d60d5a624c579208d221e24488868523023c1484c47810a38520b9c46901ea05cc720434983b20d2490e444788b6111c7734c4186ea0d641a74c3b80c2018c6454c399a3a000a61bc62922aa18aa61ac1ad1f3a061a619c087057a36fa618c375001d30be13a8e20985b0efc83d8328985708748598ff2895f07942574c298c22184c51a4c278bf23e02612c5f91a69308e24a85cc915f22bc3bd4c218b723a722ccc6130b31304e2bc8c12915f1cec4574b6581d62d9260fc6111f8d30761e283188cc305ac09a8660915b41ac4564bf782d612848b2918496cb10f4234878e832705ac0978d5d03251c6e38d8f9e96c32d848ed8131025e29625b0c91711aa04d447d481d85f62072556c2fb043a3e22330cd5d0cc12566556886712b10b1e16582c719792ce62518509209618ac2fa81d924392ca67498ed68ae317b42f98570964f1444796459d8a5e1672399c5350e650cbe181832e964b0d6c8d84a7186c2432a530c1bd1b6d251e04391b88fbb00b43ee490b86c23bba452c43b24d9225e2358e5e90db0a7c6b3482b81ca4622414c0372355208e23e8efc839f06640e747fb8b3e399a0c3c1d7030d0e161c291568fdb0d7464244e9894613a23f4c5fd21f91f7600d8d368fb30d7c8a647b586f643423c9c50f212d1e3607d8eaa8f0f17dc2fe8a628f0303ec813477f80ae35a23bbc28923310a9e0ed811903420a9a3b7c2dd0b263b023b6c5010e4e1a1a16fc2df04a111362fb844c89a33bb46b9444d89421e247798725089a13423aecf750c19) (ReplayFast.packedGroup 6 0x5ea6e4c81f0f652b2657184951591371e7ac82da9b8b0dec8ac42e389be0b8a6e1c38d107136f629785b90b3a4752171c4a30a1247fc31582e30b862c9c2448e729b273ee487347658bee1d921f0c21b1b250f761ee83e095032a645448307150136de30590951a2936262cf824f1b1230f264ece0324b90ca63038fa90ee618442ed8613193a1d045548329154536d6175867c9b47019c6d188c29b6741d431a40a9803a02a26d8c5f91c7936be2cd85950b7a3cfa0bdd07302f535662538d589b57184c3078ac6846b343c11a86288987129c2618dc90c5507660c281d903b618aa6d3ce39006510ae21585bb0b29319661c8c649b2310bc8c98d909b4701540564d9d895a280a277c0db04fa0d3c0ec8354815b019c05680c91aed12a60be84f5095210b42774d5f95d6357c5584d97a4060ac26c0c5a11cde36042ca4d938bf241ba6c8c5bb0c5936362dd90c69b1718443098aba993b18443098ab48853072c64e417782ee10a427443e187c214bc79744c987e61322212c4251cb131fe04a829690ab3e4c42a803298fb48b463f8c7c9b1345fc2468e20885310a40704c4fa4f237cc0728c4e9b030b7413d428b995231141458cbc9aff032c06d81f29afb37bc0f94d75807200dc0014d699382105c4e94d6784c633aa6afc26314193576084849c9aa70b5c2e144cf899e439a616c521185919be27a866e94eb42543034a7394ea29e41838a72944b28941838a2287a71dcc3ba874107a51c8e2f084b08b9b12548738e610e4617348bb82c30382365a6a7c08f01160ada6a4c20f1fe934e63cc81d29a6f183c697c5f70c6908562bc82149a371f740be8a8e98bf183c7e340238262008c62f481f8a26207a68bc09f01c10e062fe83ba81730e0405c48bb86c222ea409c375102533fe1af8cfe8eef03943bb4cd388da334a0f5c0f503d50536076814c888b15e4222402583b200920a4c35b02911f7601787dc8ae30d1c2b841a7834e04fa67ec5fd1f01059e042816699e30d2c8e64ceb8c1e3e121d6c3ad0b2d0f4e2fc83d299d3017c6c0438581b60e122c8c03d0b21335e3078d5e845f180c11740f381e6495a004c1c10011334e0e091428487095c121458d8b464812166c2cd0b1907ae0e081ea995f167c6ee47afa1be1eba635c4af218a4432486c4f3121917762ee8fc6981f01641e6495b9e723f1a298cf7b0a6124361f184a318d50e1e1c38c0f0c55177630985d30bba183c4ad8aaf0ce2243263ac6290a221eaa639c3751071049e30e85f51c72049a53dc6130c1e29ea635c50922e63b5a241c4810906189a20cce0f231508561f1906b0a4e085420c4a978c06180454b4c6787ce1322631c2fd1f2126d6309860f136928b63018a2c98c312847d0417b82ee128c0bd8fd298b7015c019419582ca065262cc60f0c2912ce09a84b298ab0cdc2824c4d82ca024c6ec4c4b827e000a298c4a30a6127f6309860f13f930de7108e590b7610ba169cf6505a5300641c862905c20cd208ec11d221d1f8e2d387e285a7093416982b097ff032c06f849c950717c4541855097f3063c6f04bf7826a14f243cc61310f105de251817695834464749920e953f26144cb429985fe0dbc096829894d336ec92a4a4b85fe0dbc14cd08912ce40cc14c48bb83e206c21bfc37f07020382457c35f056d22b61588c790569228e429848f20c5227612485729123123c3e945c18b8216fc070487f8582037243cc60f158121ce08b833090bb0d6c8ae4855894a14c2419c20f2139077e24a883281730bfc0ef81db01720cd2423d0330669210e1ba835910a6418c8e689669073340c314473f8e7e1d2c8204831892a3e5a154cc3106ea484c1548dd9104b05d43d6481f8a220382154c37505520a8c618819b24211f9e1c887e69033206440f843d0876312a40fcce90882313240ccc4f19e210fc675481386f219ec3d5448b8a22122a033c0670369203689a8cc11aed138621384e0895f0d8c25742918b56344a00bc01705211fbe00b8cd28a0b005c28247ed802e292a3bfc0170efd1f9e00b8c368fc7005c456450b802e142a23fc01708fd092e00b824a8a63005c29847e1802e36ba3ebc01722d11f4e00b90a48f97005c65747c7802e3b7a3e2c0171f551efe00b91828f6f005c8e847b3802e468a3d8c0171b951ebe00b90ec8f5b005c8ad47ab802e454a3d4c01722a91e9600b87ec89d3005c27447a3802e44021b9c01706e51e7e00b911c8933005c24c4799802e1f9a3cbc0171e851d1e00b8eb08e6f005c750471b802e34ba36bc0171c31038600b80e08067005c01945e78b5235022bac50910a514fe39a876100411306260919685b70a0c8d382db0c511476297914a863b16e418e44ed8b424722270c5a11841104e2098f7e895f16a405382b6882713843a4440f802e11fc1be8cd322b61b5a1dac4a10e8d0e4e1b2833e860f3bc47e1423b8b46350211cc3bf19ad08ce25082fb0c023f5a0b6c35b19f9052613a90a7029502c605887d700a60c620a3c5f321b5036606a85f481af0c1c09d40d5802e38b2063c5b9114501ce2798e3e80e313cc036c5a110d501ae130816c80d313cc21385a11dce13b468d84ab0301019e8a081b680bb0c848bf402586960612011c5d30bba15d200bc0170fde1f4c3cc909f0fc100863918a6921cd005e01080170046))))) (q (q (q (ReplayFast.packedGroup 6 0xdd42fb88d30c1e3cdc31e8a9314fe1d846c948d392ea2a6430182f91ac6247a3c2c5f714ca28ac523860b0ee61de47c0863f1472439c358c3751f710dce1be835f0b4616e42dd84110af645d43d587ad181603e415c4367964a18aa08ec0ad023a0dcc83185ab0f0a0d9c8e190bf130e25fc31f887a86cf17dc7b586b106ce26440bc899286cf3dac2fb83670436174c41889e68f0b02b408e837310a613ec831835912ce42241308cf10f0a234c11086b1124e087426888d691a704fc2d5873f171a2d142bd85b911a51e164be878513260c1c4ca46598e8626721b9c11d06e6470c85f8981060e260a1b9c3731ed6253c10d865886e726844cc898f132612543018ef505ca0dca4d0c78506ea278c4f689e70c161de431f8d9292fb279c18389e892e325fc7db897c929f26447db898e8f0b086c7b546598bee278c4f287850c1510de17c82fb13410d9e7d48f6b0c26086c8d9411d815a17dc32c90630b5610dc08e89d5136626ec0bcc6131061047605685ab0bee04740bc85d306ce1dac2cc863f0d6208648738a0482f302b42d5811d02f215ec2dc88791f5105e67da8178823b27bc51c82eb023910de429906306f20d644b382ff211233c409f88d116a212f421b83348cb302b432c493b93663edc4d146598bee24ec2e9860314fe268c4a789f5233a0bac32c493b92e224ec49789a305f2358c46f493b92e23ea471285df1276358c473497193de266c5238a6514560bac71649619e6e46742cc4179815a05e44d94373866e13c21b3c9fb05d61d920bcc9fb04322e3c7d440d589ea346a052c5a317620d9c485808b014a05241b98c850be203540bc8eea904b26fc18389c8829309d40a4921110ba1224412495f9f0228c24a9d0ab0db9254652483bf14a924562ec87610d7a4322461c2df243d19be1b083370735165e5e88fc6841308242cb45dd971a2ea412b8b208a634834647438186c23f8a093c0eb122904763098764815b0e0433785dd12a2149c4fb85790646304c8de812d0c3a0f0c29383610bfe3f343e5879f023a049c4618531015925461c0837912a219bc4a982f11071254e4a885a70bba0d842ff82b903520e7a4a8c3810cde1774421c575025a256a2eec66f070217fc2ee85270af246f442145dd8cde0e0483188a30b860b744b385dc83a7074c1fe91bc8f7f228c84481750f7e14124a6ce39194d211e2ba8846926f038490c8fc69087177417f860914951e961b791308cdf0c641e4920707020f0c3cf859f182614a42ff866f06f230dc2fa8f65098519be2ff92070a520c641e1838107921e8a1d6c84321110e061d683811c120d843d2866f21a63f1a3d2c3ad070238240968a7b1f8d18b6308861314ed12b61e483c30f490eb61d684ad0c5a24da4a5c9d9092a26fa49bc6030bee181c3b9863d0c22183c4e8462d929618b2495c4f511ff169c810462d870212b409683ad0c0616564da8fa8895b0c641d6860307020ee430385951f6a12b22cac59f0bfe0d847f186070ef218fc1ba86290b563ea43088de0895b26c431689aa86830bf41a043ad875a253430186070ef21dec31f873b1f522bb401088fe8857122c6e443ad8c06181c3b986cf129a0e0449b85a706c614a418c83ad04de09841dc90e9240e24ac48584ad1ed23b0c72a812b02ca0d9421544ad8ee61c4c2ca862d154612b45504595956612b4555442b92a207bc6e980e10b2a10ac6c8495186c606b414d839e929b24dc4a5c5a7070217fc87849379256180c6b5894b126e24ac4fe8f5c929724dc0968380926f0e0418c83b9125624dc1b0859f0bfe3f8a49bc6030c0e389c3b98713126e18b46ce8a00926f4484505492b9c66180c18c83b912562904528862d0c0d24ae1c0859f0bfe0d8418c83b90c06181c3b98713095a3f8c70c8a5b0c5b1de431f87730e0238121c0ce090c5a0e0462f8a8887030e0470490830db50e063168e0912a6252c4a684950c1a0e043bc85a70c7e07e460989508c5b180c303877b0e761de431f87731c1217dc4958f811f52183c5648aaf15c60dd477a85c706b20b942d5839f0c5a078c756492b9c6e180c30387730d7a219c3bc874f05f238244b8892b12c2432468a893712be169c60949719c6e382430186070ee61af4433877b0e761de431f87751a6e00844b84e379c1238ce3018e238d2a3ea2519cf811465386652084ad148527de2bc9106870317dc30687731c663864711838113ed38ce1dd89a69c5b180c3038779184718fc6114e278c0635aa712c6070ee61af486485df1f51388e10c87e89c331a5431e4e178b4e0ae269fc375073e34fc70ad1cf0e8d14fe2fb8fa90c7a180c511853f14510c262848609106a0c22708c61312ad38361ad8275075916362c6805506cd382e0ed80e09c130c641fe90549c0b1d5c8738de5881a16ac3e74847908e389241bcf65106d2ca659484c8916b3c241c18de50986433a3e8c0cf011e031406880d3116a34ac3e8446589321192700c52f0b7247523e8c08b0fa1130e88884c306691f460058c0b0fa137f62dc8e209bef38a46a382b49bdf3e3c19a4de99236105c4884de5835a0d2c3144de1939a439c4dc4ddd9266270404a898c930f260487389868e7f1cfc7bf42a79c4a0a9c3154dd587de43fa6e9c5bd0b7603824d6c9ad13660c1c4d54dcb85fa475a0bdd1670a12) (q (ReplayFast.packedGroup 6 0x504887801d08ba243429c8308889b459c245880d1e2e3562223c48b1ab105de1ba837d02ee0284039881282ef13dc1b081772051108e85f8a3d1f510f1e0388361215d0d5e315862903b60b5c36b8d7709ca1182137c36109ee3f340f7826f05e21eb424c842301ed09be2d480a709ee1fc4199827304de08c41e38464829305241ab4427884e436a0bbcdd90232443c2318d76821b18343b986bd002e083c08687411d95043630687730e82005c1078d090a76043436e84471e0a45fc7008176888f1b742a18f050b46472c4a8441180623d421dacdd310b90b6e3bd873b0ef218fc3b987011d7e1732162c1ff05b50436116801680e716846e991fa80e32bc4038810d00e6470c4e49083126101ce20882c5076a17e4303877300e618f43088613088e0f4e8418aa880e701cc1dc83d2888f1844708410d80e21b74086841186ea0d9a086c3b505da0ee4086807386be16a4279842700e6118c7ca85e90146166c137850a821b30a47e3407180e242fc29d91c3204a249c841898280e30ed436e841113d21d7408683b900e2307c4f544118dba04341da8f6b05da3f1c10d83b90c22265c038c35906ea437c3c9883508b6118c038850d01fe17b480780e0821b0ed417684110772180c3038fa90ef6184c614873b146e109c22d8463088e04342f7801d1b0110467e48a20881f16ac1308f1e877b00bc0c143bb857a45aa1dac017041e3daa1c9c3bf09610dce29787ca8653095433e42ed8bee1a342ea85d31f1905de52a89510eb900ae0158176814b096405242a98a5e13b20b3c35f081d02ee30e82a8814b11ac8294017814a005c05d816705da0bcc83182d70f7e0d8442985b9103e00a40458fcd0c3a4542176d0630b72210a0b3c0a520c6005c16b88a301760d846a981670b460bb43db81ef0e8e023c15b42ed85e6418c16b88531f32207a0b3c0a5002e418c05682d706f202ec429836105ea3dcc6f881f1021603f4081847f02ce0bb419481b7035a30d430c824509c640c419a43298af6418460783078976102a176c37906c20bfc41b8dee82cf15d40524017814a0de405d88a310a6418c1b0800f14e207bc00b8f0902ce37142dc893682cf02b405d8361014a0de4538885320c6003c0f780171e12228c2bd811d1ba603841708843055e38a46058372823b00643e840a581760474052830702ce0bcc1c882ed0b7216fc1dd42ed815a02941948166843f1db40f54167860e047405d83611f66059c2df8337081d059e05680bb06c204747d980a5060e0dd41be857b22ea059c1768dd31e720cdc10f416786f6059c2e1848922cd0c1e05d811d014a0dd48ff830707220e4c176837d0c4e0ed486383bb86ea0df41b087ab011a022c8da8f44876b168c3ca8cab0f590e4e05680a5060e0ca61c6857b0b2d087e8d2821e860f029405d811d23fe0d847d9837505da431c3d542ed86c207c4485809f0c3a46d40db81192269059e27a85a312163e5428540a5823a02b405d866f05ca0bcc17880a50c5216ac0b3862b0cfa180c540881f1092211442783b51081059e1b084f51a0618ac2df850f1f9a1f4a052c11d017619bc17980a50c5216e42088cc11ba5047605d8167023a0bb41ba895a85db0d843378f7304270cdc23f411d823a16e42de8213066e0bb2109c11d0b7a084c05d4167817605ec05680bb09ea04742d585bb0b7216f4183836506ea204c0b3833702f1059e4d28167086e181c7dd87730ef204ac367863f1176261c0b284b7067e26ca183c5bd04270d8433782f503e242ba08ec0ad23fe084c31483750c4e13ec08e893b1e720ca43018a7312c214fa109d1ff0c520dec1ba8627066e084c176c0ad0af605e45e8821f934a3ea2109c52f1b7a47548e2916c82f30b7c2bd81791af246920bcc57b1185059e32c86131321047608e91c3086e25c47c58824823b3ce436e897d1a96265c4cc8993089a265205dc0ad0bee04740b390630b5605e405c82ed0ed63ea431f85d50c0202ec2dc8f97060e252a05dc9d721ce26f205cc8a310a6418c1bc835f23e22fec4b382ff211202e413687390f5a34fc68182b90c2e02ec4234179843e470c0b39063043e047410981790dba28f42918307a0c616ac451885306f20d7c2fb876519d60b94130839f055e07546bf874682f316ac2fb85b9060e18045338a3b02f2292210fc16720c616ac08e80ad04260b143038fa90ef2184c31f8abd21ce2a92109c8a310a6418c1bc835f23e22fec4b382ff211202e43d6826d002e1ce469f839f1a06040415c86170abe02ec6054167823a02b40b38213043e0dce7e382ed8c2626b210fc37506ce087c62f89a6843f180c30387730bee0eec4124213815a266c4979083138d059e08e87852386218408e87850bee0dcc51e86dd0a6e28a45108a23127e202c24a8f971dee3dac6128fa90c2a16ac2d885af05da087c10983bd0bb21b540b383930c5114de1b98861147a3cda1b9c861023a1e1405688d306e614dc78e83071c0228b2469c307200228b2183c5f70c0e1dcc51985f70ee60c1c4af4861823a1e148e1811d06ea0d9c3c286dd144a0dd41af86030c1636dc430877312a21d4c6e288350c52123c2d5867d20820b94130839f1c2a0aba29fc6dd0c1e14fa43cc8791f8d1e16056878511a60b143038fa90ee6184c35e895914f1234e1ba83670f0a) (ReplayFast.packedGroup 6 0xebe23c8475198e332424d8c8c86db07040de8ccd065f12f4644430f994630342b081631b1e31b20b7cc3d02dd0abe2fc8782849b2d44311421b85d6086c20941b58b5208d42f38f9503e207bc2f48dd306d905d60da826120cd05b6086812c81bf13dc2ff85e6816313d40be816c8007000c53785fd0d7e037c4bc8a6f049a02c454e400381be0c3c1978ac50006183c1b38b0281bf0c3c1978ac500060d7c12681750196037c13682f106a61fc40be8ad5093a2bec57a8495076a06640cd8923226e0ebc1578b030866105c64a8d2d1902057c60c43b5800605d4178832f18622b120bac30f065e2b1400188c5076a05d4908827510710ed63e980cd076a20e2187c32f06ea2b12058cfaf1245000e53780031606183c2c1824d084e16d2001c30f15fe17fc2c1842712f228742cf85290bba2b540588095129a000a2eec693049a16d609b8a9c861f160c213824d153a0be457485fb218616d41878ad50d8a177458186150d27184426f8af48bbb17ec62c45b588722ba421390430b170c3c76486c30a821c643914583943a093454e8a6f0bfa160c581860f0b69160e50e8a6f0bfa093454e858315fe17fc2cf858b1ab646fc1c08af48b07287453785fd0b06093454e90c32086423c36086c50e8a34722dac6351ab6162e85e89de8b0728742c1824d153a29bc2fe844715fe430c84785990d8a2b1430a810d0c222bd22c1ca1d160629bc2fe824d153a183c31a8d5b088e423c57f435785f6086486482eb06ad09361268ac5065f184c53785fd1efa4764574428f843243d2126c967051e09c413682ff06de0cbc126832c865f0cbc17f908906de0d6441b833503ae160c2ba81828b070a3c17f88c502f10a3e0368b0312ce09841b78a1d13be29bc1758219051e1aac3538d5b0e9643242f18fb90b05156e4aa8135151513f6272916c883f0e9c21f841f21ae0262245c60109fa35ba1cec39d18c9001623c855b1f823c0c009800523d20f621b4c5b5083909e6036812c84ef397c1eb8ced0ab633120d0ccb719c60a34628406d86b2068469a858b06b247040d091f10af608b400b806d171a38fa036c1a10b1647c41168017238215ec036835912ce09e417f91c1091609dc64b91f121120dbc1898bd917521d7c16583690db21a4c80585b10bba32745e0436986de2f6419c831306d1162e8e091f10b1617fc2bd858d845a2e341b9c3732341162e4b3836f0b1a162c314458d86b2068431143738b1a467c85689f0834318648f881a123ea0eb20d0c37312ce47c413c91c1211206841ac819d0346186417f848b11690dce1ac836f211247c43af861905fe325c0c18d01003600bc1b9832e8ebf37c47a4458d93ba467c50d444786c217fc22341298b4e14a4874827506323834094858c835306a4691475d8e6220e239ec12f03ca35b2398d0e906cd1bfe175823d1ba242f2377cdb5122a295a36bc2eb0d191aee10e90f50d56356c39e90c90bc61bfa346c219180e38ac893467b8452089c01946599aea01da318c5eb0be9056e3d1815a8bd7080431842038bea080c09287d68ba703b403e45cd80ca02242388dbe8b630afc12a900a8b5f11042cb45a1851a0bba2cbc6530dce36ec1d2831f078215643774119836e06cc08c917c8abf2bd4548823d13a505261ba814906cd15462fc8c25159a1dac1dc820f0ea231aa207c461081e341a2a1c5a51dd1098e4748263121d14fe68a87311f5914e62208d27063d14de0748c328a23083c2cc446988d210ec3c54043863e1bb43288e890436010a287c6690dd611dc91090188a1b00f403b91e101da3292217cc8f085d007e00f813b0f3e21ca285d1dd11d113b62478e1c89c7331c23b8ccc89632bec57790ef195a2bf224cd12d223618a2245cf65225a0d3a241c12311090c0e1818f5a88ff149467544659f2e171c2ed85d30ebd118e294836c88c33dc452b444d8a9e154402d87ec888f13dc717442992f604d4575442795d204d44bc4423826a272a1e3ca0d026a24f211cc61304710eee54f8985043627aa1cec00318720a3463742c5858a0e721d0c4b91cb50e7646b821d11c90d5e36086bb0d5a1b3414b8c4d10950cce83f8f0486130bfc8f8835b201e0e0c41c42c584423fa2137c271228d05de2f68c5c8247029c1b184f71e0e11840d9410d8b4213dc1ae85eb084d01ce08681ef03e216841b08d1900e61fba086d0d90cf616841b0839d1a3205da050c071021a13dc29d80a10b52179c7ca85ed02f2048c137823589ee16a47ca83610bce17b40bc8d191a3e029c7838dd9023208d41ab839e846b44d41b686251dcd05e61b08375207a403c41a88910c51048e27b85a91f2a179c053812305e61f9c7838dd902320c243d5835682471fc41628332814301c408684f706c214ec05081f11f9a0cdc0918623179e1fbc245857a824701c405083370a7608b41b0810d09ee3f340f881ef0c2e168409187e708fe1fbc11a837b0a22305424583c70906431c6fa857b02f245d44d2844d19b2338464d8cf519ee30ec21183a107750f1e0ad8121088d0e861d0842919050e860e181c719210c262888c15164e061c81140a180e20d840508337074102861e38071021a0d841848e8d014235540858d712052118608c910e86130f1c1ba837d00e204341b0853b0c2e168474680a11aaa042c81481191aee))) (q (q (ReplayFast.packedGroup 6 0x32c0668747188a0404606846d075200240b48a16801303cc665843d01960a141468289195232f4760857d083a1bec32382eb105100060798ccb199a11b40008cc7004a31140048ca30202041c6068cbf006e004c664843d0742049c1738e48802704046068037020e32fc05180f3199611b40718013092e39243858c090ca21d6c14282890419004e0838cbf0202020c03280f3199611b407180cd019203145cc843908820e9c5b18cc5197a0eac67982bd086215f400986a11b521a94323865b19260ba40e38c8900b6326408f815a80270a2415e806504d23c440fa801319521f5c8158537038e072c64c811f19110026041806501e6332c23680e3038202740048dbf0e12079c24b8c0d088233142008cce813b028c0798ccb08da09dc6068103197e0b0415e8cc3197a0da4386870b1b76194404e9103199102760798ccb01c6032c2c983a7008232a40ff8ec1040e0a141a583af01390e9e21c8441110e0eac662436981e6332c0718b99092e10e421e83a7199109de0e080f3199611b407180cd03ce1c343958497087210f42208cc9198a494c67941e780de078c0798ccb1b76191c415856102c631b408b889702e7443c66240a380ca03cc665846d01c633440f38cbf020e328c0518cc9075210f424b81730e1a1c2c13b86f906d1028e66881e7197e040c08380650146079c65f8107194607040798ccb08da038c06685b30a72331413b870d0e56125c2808439099633ca13bcdbb2485028e65181c1010603cc665846d01c600246df86431b76333c1fe8276804b00046638ccd01e6332c07e8cbf004a0db466483a901f6328c07e8cbf01f2303403280f3199633342d583b1014633121d8c46d007a11a421d8e490e1a1c2c0b9825b0dce1be415e83c10e7e2292051ccc9075203ec65181c101fa32fc03280f3199611b407180a3197a40ac61940a380aa332407e80f901e6332c06580a305d20a7c760903f0a9632ba174cc0d1812141c65440a3875203cc665846d1fe1009607d8ca3038203f465f806501e6332c23680e3004a190c32686470dd61c4461980a3092e171465e83a30872221c668402581f6328c0e080fd197e01940798ccb08da038c5cc8025092e171421c8ccf19a20e9c65e8c3305d236ec05143a7991e221a174c3a501cf0ff466240a381e6332c23683d0804b03ec651806501e6332c236870d0e1236ec01290570011009607e8cbf019a2e6416182bd19a232f42c98025191e10c2012c0fd197e0af465e82c319a203e460680f30146332a000c0f3199633342368001004a33241d880e7188a03e407e8c0d197e0b0c15e82e919a232f438688870c8e028e05184510ede3314604832a81cf33340008025199203cc665846d01ce194c32b86470e220ba465f810702060ed2073cccd0002009466483b1018a0e9c6068103020232fc65182c3057a334465e88870b2610e46a2804101ce13cc6548c6d235a07fc62d43a7804a33240798ccb08da106c65f8107074d106e1d882c3057a0ba46688cbd0e1a221c323843910520b9c3ad43a7804a332405e80f3199611b407183a70c861934393871124e90ebe0c68c98874f01bc1d3402581e6332c23683af0e1a1c2c32386e70df219440128cbf01fa041c0818c45076b30341d3c3b5105500960798ccb05820b0c15e8cc3197a0e9c6228025198a0fa420983eb1819009620d82ad099613340c480251931104e88a8828874f03e46068ccf01e6332c1f48cc5007a10ec19583a7114a0f0412d873e875f03cc66580e3092e10ec1d78cc4800303cc6658ccd08da018462280f901fa03ec6068cbf00020ba46678cc907d211a46624001981a328c0798ccb01c60ed400042e981e6332c071849708720ba2000c05f0e1a1c243238009000201da174cd2501e6332c5cc85c519a22d8c304406181e6332c666846d01c6020c25f8c8900c2072c17443af87d2333a1d0cc0d006e017c65f808301e6332c23680e3019610f409384971c920a141448709181232f462380dd1e7e32641a58cc285d31bdc06187090996125c21c843d05d10db62e28cd085d3349466441e781e6171466540f381c603fc0828c45181a00dc07981e700ed08363b78cbc83cf0424651836d07da331c324868b0c8619a407983af19a20414606805f0212328c07f8c45021632fc071820d08e2138c66484bd19120acc6e08c99021e079c444420d8c861bac3238537197a0f4472f910307463314664844b110d03ce0828c0d00be03fc622803701060424651810b197e03240628b990ac2058c1878c6d022e12fc25e84b9198e138c66681c105d2190c32386eb01e614dc72f83d1198632f466283a30742083402c803285d3017c082810b01c6031403c8c090efe0e8c1748d9e875f041460680ff188a00dc08480e3082633341d78077084f12f42b043af884e331c23c8413199a042c65f82c3020a303402f80ff188a020c0848ca301c6190c1d786f703763262213c41309763332209c3f9021632fc2d58105181a017c07f8c450212328c23d81c119be36ec3238276876b12fc2b04277981a20ac2b084bf04ee331a1d7c6450ca2190c1fc8cc5021632fc1618105181a017c07f8c45006e020c0848ca301c60ebc07986f7198606f4644811f076a10fc66484e51fb6061c0c48777069632f21dac09b01320a240c48f471979) (ReplayFast.packedGroup 6 0x2146ca403f8026311407e8cbf01f230340ad8ccd0012328c0e080f3199611b4071803f0d121a2c3238947197a333c030850d233601dc6628ca9006a152c14f903e80c300040098c4501f2303407e8cbf01e6332c0ad8ccd08da002465181c1007e1a2c4a38cbd041605a409080c90196058c1878c6d05fe014413d809f027500fe0ad8ccd0012328c07981eb1995004e0ad8ccd0012328c0798ccb0a2a11b40718013092e1c3c34581eb007e31b40048ca300c203240c4818d024d004e0798ccb0882004c662403f81e6332c0ad8ccd0012328c28a846d01c600fc0c8836d198a004c56d8098802701840798ccb019a10e421e8cf3199100260ad8ccd0002033406480cb0e8e041c6228cbf01ae31b4004867900260a14144820d197a32640e3820b04f6063c0898e4c8027002432980c9019603343a38c450202303401b806101e6332c0718e89142e026c6628cc9087233ca004c0d718da032406580cd0e8e31140808c0d02b633346dd86471056057c64484bf198e0024881801281af032406580cd0e8e31140808c0d006e041c030815b199a00042f980f3199603145cc811b039e32640e380d7022a08043bf83a3024a445c118822b0a76152c1428cc508823a2437483c0824b000408a82010192032c0668747188a020c0808c0d006e041c65f80f31996056c666846d1052313c32282c105860af43288cc319a232f42b8834704f6164c1428a171991045606480cb019a1d1c62280830202303401b8107197e03cc665815b199a11b40718c09195220a4627828d0c8a0b0c15e865119a232f450b809b074e332206bc107197e032406580cd0e8e31140808c0d01e6332c02b8059181232a46628829051a02f66eb8e8880c3056c00085f301e6332c26580bd00c23264275861d0c4213cc06b8c45031a063c6518c6d0202041c65f811500ae01646048ca90572331414684411301045600084cb017a018464c80d7188a063c636811b1c9d035e00084cb00c2326405e818901f6328c0c58c6d023648a2030c0bd031203cc665815b199a11b400080c9024a0d240c08cc3069a0bfc0e68cbd00c2311407c80fd01f6303465f8ca3128e1454345830f03d9018600080bd03120d246618125019206041a682c7197a056c66681cd01e6332c23680e301ae32fc08381031946303428a805f00c249540f38cc681af000405e8189024a03240c0834d197a021c1a48cc3058e056c66681cd05ca0a2408a8c0d0202328c0c88c6d0096035a08ac0f31996056c666846d000217c42f980e3173201bc02f803724f22d943c78c09199211041018cc4817b03cc665815b199a11b4071821f188a020c1748ca30202041c6068cbf00be00dc05e8009198e072c25f8c8905ce045464c820d075e025c661887f0c9d0b9e01b805f010619e46d286470caa386c41482e7012d0ebe0838cbf020230340008349041a06643b3815f18d9072e0ad8009198e33340e583a1897e322205ec2e91946041c080821f188a056c66683af017a01841d08cc70027004c66443af81c603cc665815b199a11b410f8c4505d2328c0808c0d020e32fc27f80370e561ca4323865110520bac04b436d88822b6c15642e982b633340798ccb03d6056c66681c101e6332c28a846d0ed9087e0798ccb02b6333423680fb194614540e0821e82d303cc665815b199a03ec651851501f230340718c890ac2124434486870c8e143c2868169198e0fa4662420d800217c42f980cb17320a14144820c82b703cc665815b198a0ba404e8c0d23c2190c375889706d10ba604e84bd02b633140798ccb181a12ec66388970dda194401e83a5080e033406480cb0ac21d1c622844105d1056e0798ccb02b611ac1b4c4bb198d083666a8cbc82d3303441585d3188a03f488b415b800203cc66580c902d212ec25e8cc719120da40ad8c0d1aae34ec106415b86d2331c0718103020232fc65181bd001a0b0c0ad436987fe0004606815f18da046c887420d85663c6c64c41699986031406680cb041a328c3cb8cbf058205a46228101181a00dc02f80830002038c25d84bd198e32240e4800d0cc637cc0af86f5181231b4881820102361f5c664420d841a09de1ff8c0c841b03cc0518cca82d303cc66580f901f6303465180a38976028c663415b8c4a3342093c3cf1931000604e800081cf09dc24b409d8812333a000c127188a02746638001181a056c0b48ccf01ce328c0798ccb08d613ec0718b9b074a083441482e904d309a432942e9818a03340658797197e0bac3ad42778e1a09a66dd8896841b00dc322864d0dca1c441e08fd1092d05a606280cd0002032c04e8cc7024e056c6518797197e303462280f31996110466281690c8e0ff42094169887200040938c4501e6332c21e8cc9088233141d584fd1932175c1d980c5019a032c04e8cc702b6328c3cb8cbf08d601945cc84bd0bea32242c781c319be33420adcc0d01e6028c665412781e6332c000809d198e03e460680fb1946028e25e814d1911027625d800180020024663802587e6333a004c0f31996333424a80091992032406580cd01e6332c28a8ca30e8e31140838cbf004a0a141468289195232f43b7836c804b032406580cd01e6332c28a8ca30e8e31140808c0d020e32fc3ad86531b76191c209889701cd00260798ccb0a2a328c0838cbf0192)) (q (ReplayFast.packedGroup 6 0x36415d80e103c2330c16782c719a2164c68740d988d60e9403280f5008a1bdc6df8d990cca1b8c6dd813907820c7c10b8db2801b035c05f809b089e332c2358011194603d404880090002076c07082bb097a32240de800c81af026c2278ccb005633142358011194603d421c8ccd0a2a039a05fc09b089e332c2358011194603d421c801318da00242438421199a02fc0e0851503d2125c0c4818b0e12326428790331911026e03a8ccb0022328c0158cc5002631b404d84bb097a331c644846b1cbe033e69e901c813700446518075199603d40158cc5001233340e08515017e07a40c48e97181a478404d8642817f026c3434011800202fc622801108fa113c24e4011999600ac66280090136190c8f080111819026e0158cc50dd619a444b809b198d004600880bf802631b405f8405013206240c78247193102fe0498c0d01ca0094606802b198a004c6368009198e196432186eb0cd2397c05f84e320360cba061d0190ce61bd472f40a3a3e601da04dc4bb00c2333204cc02b199633140048b2b181a02641fa8cc6813309a41564061802631b400484bf00c101d623e8001093901be004807680c3457c6444059a3c237ac23440379056039473840138026332c000803700c204fc0048059198a4784324868b194603d40c48b2b188a067c64c81bb03d214540518ccc80b3328c02c801f191101661f38cc707fe0534606403799960024000806f198a01641ff83e7181a331c01b8d23027a34a4666810f19120c5c80c4037999630340788cc7001206240d28199188a326401b882b0c86191433a865101323ca421c8cc9221e007c0878c890386143c0b89195199901be0378dfb181901be09f8009031206945958c4480c337b46064051875211c47f8882a8013002466580138806333a004c013001238a4606400980a20024651800103e6004c0048ca303a232240af806080a30144663846b00ca004c0048ca3173206240d2819b035631b464c811300de3034078815f007232240e8809b00ea33141d284bd199a030c66183d1010a1bb46dd86771b7e4a640b882bb19a213343a384891991030e0d5803907160e4425c8407222e302402985490556392a04dc1c7097a333203acc0d01e202145cc8075071639fc6618cbf1b360b0465e9279222e30242a5886c80eb01540008e3508b232a47af8f0d054632fc6048d83197901be714801280a3004c71480130012328c02880619d0a31b2028cc0d02be0e82009c013007f3314015c3fd199d007e08b910e8027311422083b909260024651809d003e004c1c8802a802700246518013181a017c075808317320e44661803f050a3a24328839700a2381c0dc81d10cb63224163815f053a31b40d3862280a30bc40048ca3072e0a14744864f1986004c5cc81ef0f5a014416382cf053a33443118f0b0f5212240ce8c6d199a33246738c9880a3330c07580830012328c00086f701ba07240e28ccd19123264243811f226e13a432e82ff228100fe0048ca30722330c0098c0d00be03ac0418001007e0624156864f0dc20bd46f882bb05a20b5c37b80dd197a33440e481c5199a31246448c991992047c1359136807f002465180011af900ae661808d011e02449098c99197a117419d885a803f02746068cbf188a007c22086530df61d6c02085c5050a0a246548cd1197a07fc3b782dd04fa33242be926c803f32fc6068dbb0c8e104c1f98897198d004e237846d19a21ea466640098012027460640119c523112004c1e300de158425f800900de078c213816318da1584015801f027e07740c480db019e33340e0811701da443c6628cc31932138c663811700be2e6425c8013188a014400880d91eb2379a00fc02b00de078c213816318da158408b801f150a311200fcc9909c6331c66681c101da063401b8117010a017c000910f198a397c20f86ed1b76007c664402b80de078c21384e3001233340e0816318da158408b80ed00be000404681d7226e197401f8c45010600ac0c481e5206606047a384cb06fe32f406184ff05921cb4668870f1c6212246658cc9087a125a01fc08d028a067c03a837f182a02aa015ccc7022e00dc0158cc9221e3314881843f1d4d00ae04181d7022e017c000910f198a397c3768dbb003f19446df82ad05761f84665400980de078c2138ccd0382058c6368561022e03b402f8001173217cc0048c45010600dc01f832705fe0c04661910f198a12fc66384e30136007c64c808d030e3a4c0eb9119031200ac3f080610efe332c145902c803f33340e080ed003d026e15d8dbf1b76397a030c08304f6081c1428cd1012e0b3c31d403f8012311403781e3084e33340e0816318da158408b80ed061e390c89b84bf01b6326466384e3003f06340b98013998600dc041805f0002397c3768dbb0ca236fc04b82c1050a0bd465f400980de078c0b1800918d900466638cbd1b364954008902a801301442b081170281000606280c90012328c0098c4501f2303401f81890002058c1878c6d00a2007a000c013188a03e460680fd197e056c6668009194607040798ccb0a2a038c0308cbd00020a7c60485d3201a1922030c1c10a2a11b480689468003004c62280f9181a017c07e8cbf02b633340048ca3038203cc665851508da00042f885f301c6032c5cc820b04f633541a38c991986) (ReplayFast.packedGroup 6 0x29440278a51150e01443098aab0ba22b8437f89c480a32b8c3078ae500a23cdc543405195c6183c57285f70c2a1b147d485d50bb2418c52885ab061633ac1438764809f2714025c5fd02a501262fe821908c201ac683404594a2166410c89c4806f3f1c572402d938a087428185df1fd500ae78287490d8a0c2c2ef84c4804f11ac29c402591ce23d410c88de80270bd43d58e76801b354c3374009890a02b482a800913c2183c0098003139600346b487f90ea23bfa006c485015a002401285570c3a272c2fd85530a5a17c42f7905513c2004c00185ad0a4a00344c6815502ca009c2db8d67136d009e056905513c2183c6ee89331d1e267a012c485015a415400489e10026000c2d685250c1e00344c689c1004a0ee41e483c3139617ec013802b1266077c4ed402b894602b482a89e10bfe1f7427a87c702aa1e8c0b2817d1352318c4db402793820ee44f08d690ff21d64382875713b5004e24280ad20aa00244f089c1004a17fc22289f70646149c20a82e107720f0c4e585fb004e128c6b489e10c1e20444ed4009890a02b401285ff002611144fb83230a4e105417083c3004e128c009841518260c8c2ff8527090a02b4012844505c227dc1e180270be6215412484a720aa00346a8861f0c3a002421a85bf1b9200ac0858107188212e488783371b4630145b08925122247f448d8417190100ae253910f066e00ac5b0812d1b4500ae6348c7104b6300a013c7cb19b9004e00480270b5600ac00986288057009c2d58009181618a41bc82de804f4154004802d1816009c015402da0aa00340048e031aa60d14831905e8057339460d825b1975009e8ba82e106f2340a009c2d520c60e34128921e801b1214056802520aa0024835835f1fba46f42d383b907921e6428f852700060b4c006809300260ac46cb80fd0fba009c01585ab002100ae90f834505ae370a013c9e1138235a42d68ee50b01004e04982610536302c4f089c121d61d643828449092a276a006c5a720d60d7c8de852720aa004c15b915105a231ca004c009090a02b40068025811e022c01285a7115d0096045808f1ee6002c404400d87fe00242ab861d090a3f7402480ad0c3e154c29685f1001a41540138d2b1bda006c19b802b071e0e64012834f005a15d4033402d96c200b2012c025050100b60f185f1069e0e748b189f1141a24f44ff91710cc22852015c3370c5e2ff2013c52d0a5602b406580cd020a040c080827d0862012408c813f16c231f41ce8a06804b13bc09691ba801b002400683ff0aa627dc296849880270d7c70b400d9c52002424280ad20aa1054001800d1a56013c2a985571fba187c0258013234a238c4f089cb131a267c2d6813303421c1c1ce40139c061fba006c0030196033408281030b86469400689c107d641cc40c401198ea189a004c00907ee105402685ff1a56031406580cd0f8e1f8c1ff87fb0b86189c891822a80130ffc004400d813a33bc67c400980121fec016804d1c5234ac6a38d2d01963abc1af85a7056a436414140098012055c19b40099a8e013471487fb005e009c1fb83370f3e0cd401687a50712117c7574001804a00ac2028c0d002631b401c802b000206240068cc9198e0ea40328011194602240048b9900a2440c05b8c450dea199c0cd864d193201ec608811301de18cc09c8cbf04223a04654805308ad00ae00080111946062404c8c45199600ac02280f1006d01160068cc9198e440c37a864d00020044651818901323114015801318da0024608803780fe3032000c011194600ac0e8800103e500ae0158c89001a33246638037220500fe1a59130806f004c6368111001a33241d48471001200045cc86ed0de21be469d841d20320acc8f1857d199a3264661808d0e361e9c1b5834b1b8d00ae0098c6d191200346648cc708e200240158ccb006e33142028c0d008a397c37886f51a761934059901a806f322401583f9199500ae21c800d199200446518001087a10ec6228cc500aa1e347af87810312326401580f104ed00ae0e1801318da0444663801119460034664802b0cd619b433b85cd02e20aec2668ccd03aa1d1c2478cd105860b2465f829b197900ae0e1801318da002480d4011802200ac6658515001a33240048037198e00fc662805907ea303201fc03707ce331a01bc03f001a33241d480110056332c28a80f508e610ec24b870d1b763482015c01103820034664801318da00241fc8cc5008a00ac20283ed181a331c07680770c8e1732015c0b5002631b41fc8cc5008a003466480090056322404e8c0d097e028c663402b87f233140098c6d002240740158c0d002631b4088800d199211cc00483f10186331a015cd3b0c9202d40098c6d07f23314022806e8023333425d8cc7001a33240098c6d097a440c0678c88801b003462280111946004c6368191013200ac6628045001201d421c8405006e3032006c09b089e332c0088ca3015233340068cc700c219cc36f8cd281530da4006c0111946026c2278ccb0872004c636802b198a00245cb8b9b001a326404281130376062c06c80db01ae02fc0488001057603840f08cc3059e0b1c1608cd1197e164c14d80a904f9036e0098c6d0022328c0068c99031606ec089808501ae02fc04d844f1996114c21c802b198a02440048001172e2e6c44281b106ba)))) (q (q (ReplayFast.packedGroup 6 0x1d4c3bc863f0b92047c05485c70926439c3ba85f705da18d461383b91852116c518411f8dba426408f415ba17e0112090cb4f169617145a9402989e6179a00cc019005104163d783bd06a503e66f182b8805300a490380f8807f055c181803f066903e630e82311a9d03160908962811b1424560864080ab44d48b38180801f27fc49e89f1078e35b450a400986f2002490380d1001e40d441c400f80123e0c90b886501a60314048808f011a0c4c24e800f00aa20f445988a110ee220c17d887b082e1254699870319b6328475c8bf919f501564328fc6801f481c36e887100aa2322004c37920c60024029831913ee20e42ba87b512ce3ce44518d5310a613ec6d680f9088e003c0568a1302b503e618c83791072418c17088a31aa635fc1cf861f0aaa17c46f7405386f2014c29485270be2214c25e8c0080a703e4114805300ae418c429857509f616ac6608dad0bfe12d42fa82f705fe09140b78067008a30a4082860d09a21dec39d851903c606b44948461126905be107830b0d8a1df4306820f06161b146c5816d9b5a1852082c9f108c2267a07cc009020a00c425283db076e099c6bd85a701f2418c826822b1146214c2ff835f0f5a169c15a839f01f606a2082c5ff22261e7c01985f503fa130a004c10507fa00220b4c26f0259056e2588ad082170f241e1879f0bfe0f8c2bc852702162152082c3c907861e7c2ff854d0a96151c22685f503fa0de408241558a420f820a9cd8d0f6600442de881e829b184c3088add1d8e2ac20a3c1ab1ed905162d78e88827b07f463c413b8b32045209cc90b002104a6031918c824f08741df858a824b41747924121922229345678193154d01d60be8074823f3dfc36e411b85f237fc7d64115921e019c08d8909022a409208dc90f2172243c033811b1206420c22388ce8237046c47e8067121e3524056411b823615d4482411b8c2234bc48741199ab6420208bc2190b31045610e8025804a019c47187e9041e005a012c8e3004a019c9128eda804b019c08a88df004a238c08b90bf11ad045e08a88df11c602843cd823520c60de445181ef0b7a1f4a012c067022a045c012812d0b32236a08bc11511be2384291860f0aa104564718115015a083c47187e900cd045647188dd00ce420c22388ca82273e947d6410d891a05ba085c533113904162f984c2820704bc85a40f3807634c42d840e18bfa18d410c8ff6818f41740c14071a2122a52022c045018e299a022ca6b008a1de46b7404594d6039c514860300e229ac0638a6701ce02845328a290c061d3c07086dd008a30bc87485ab133208f46b78d130ee2178c363831b06ca0d9a063c0e10dba29ac0738a29008a182c3b986cf018e02845328529008a168c06c8cb10639039e53580e10dba01148f880e681d70dd439840e198be29aa038cfb501b1011653589ed01c2299c0798a65008a1b746458d0d050e342a022c04501e62994075807081e71b6c022894301c2299c30085f713da181c3b987750d5203cc26f8a45015a025410790e5052d03ce8df8a5a808b03cc0228a6481e7040c29485ff01c2299c3008fa90c22184c52d80d9021a03cc056410381c2299c3008e2281e7038453386010c0e1dd42fb882d1f5246fc3098a5b01b213d4254817d06ba37546a683ef1b4d01160708045014103860818a650142040c53289ed133203cc07086dd04360362079c0f314c9040e36d80518b7241a402840f9878620fa022ca6720c616ac2908601133219f402282551a1503d61b08a71073e07542e040f394d603ae05480e781b2184c8e0874314cd0396870861d19fd038e906823e81c30dd431488350b72142414c40dd8e72480206cc0d9157d036e2c485db0a05036651b802d01b204cc48340d9805a215c51b40d781ca3c8c62940cf96c201c446840c39812377403740bf8a06274a05bc2210b3102d609789728167248410e88e280cf02cc47a8067206a019c2d285ff11de23dc47d8d6f0eea02d4279886b1f4e23aa05ac8f711f635bc3ba88ef237e23c2033c067016623d2033c8fb11da23cc3ce806703120b6c30640b391f602cc05091c120c623dc2d588d90c02342c194848a81671b6c47d40a980da0282051c23d0b8e11943b185cf098d02762ff852902520f2c1138275084a1f12033c0ad0f4202747e386110c261a54478806711d5027647688f3092a2334056820f0bee42444728095013a3e5c102876b0b5609843818e21217615fc36e409d91da23cc24a8b4108062cf204dcde9124902662ad8a2e80ff24448c388d4804b0b14012407b86e632d203bc6230bda0d3a03ac14706a901be5b08c4a80a317fc2dc8dc500a244ea035cc1d0159019e294814b044e08a4904842d006501961ac826d06e20d4a030c0df02d9016611e800080a3167c6fe84c10a39004e7018012809f13dc1b180a702ea12ba022c60114ea157201bc4ad107d00b6528804f150e2b940228a0b006e01440638ae1005a2b7c6a4812880a32b940278a871f6e2aaa027c04f006f2b8c3078036809f2b940278aab0c2601442dc874315c10146572804f155629440288adf23862712028c05100ab144405640518f9e103471082610a5217fc0228a0b1116037c23189450796259456c879f02d617d4761849f09ad013e02291f114150116027805100da0114555404f950e) (q (ReplayFast.packedGroup 6 0x305c07782ef0d6e01f204ac6dd043a2c02044c95512661bfc49e40859522274c37f8a1481071fa47d4861314710206211899e80ff000c54d89a9145e30ac53e406f8902382a007c18903c60314057800f012a01ba03ac1850306006c082400780ea235448b8007124a183c041806680eb01d40038925025a098c08a806706c201fc20689170bfa3efc75187190e4a059404084f71ef2246c266808503c6134a042c067000e249403a812d022a098c48e8ea300fe17f42068165010213dc7bc891b099a3efc39d85188103019c003892500ea04b408a82631d46059403f840d2436026a03ac07f000e01d406f892b013501d603a80a709ee01fc2068e910246078c07b8493123a001c492860f00ce17f4790407592420a141b0807f081a245c003892500ce24448fe809b077e13d403a8081022a128c86d408180fe10340338ea302ca3de203ac5230312103430785fd04c215fc03a811504ca33f46d888170ec2088c10e87910b9501fe040826100fe245c00389250c1e019c2fe80850eaa2352042c067000e249413080250112248406f808481133adc77c8ffe810b001c4928261123a24448fe8085000602243dd85ab20c6371419b917f0c4e14140b3863709d902262c2903b21cd021629285ad2021020603380810166247403f8081041e001c492835f122e183c2d382b70126021406f89111d721c0c77f4085922e001c492860f00ce23545b08d611d1e40e417b81651a860452040c0670b3204544b38c5480ff23a4033808100ce04ec003892500ce183c2fe812d16c2401a02cc2e516b1001e00386c500b2045403386130bfa1852003c007041e019c02c8084800f001c4908319077201fc46a806700b2045417d84b3122d01fe003892100fe111c488407f800e248448e806700b2045417d86130bfa18d46ad907900e7125418c83b9102237947cb4059800e2484033806d120203ac4748051013d001e03385fd0a760164044890105f2001c08a837506ce142c7e786810d5601cc5b083330c6a000c30884e1123501ce29d850b11d20dd41ac88d500ce244403f908b18fe09841728353032a2d62003c0891202016446a80730b7244ec3148365000e0524488400780e616e43148365227613ec02c88d500ce0aa4270800704c2246c2068e5502d63b320a4c4fb00ce247430985fd092a359481c816f03161b548c2407380ce022448082f900e5022603391c100da000c08a82fb114e238a02cc0670112045417d8059238201ce00188a700490166033890100b223a4039809f80061bfc471407380b223a404481150f7614bc2dc913b0c520d94039861d013e1eac27684870b39027e03381f106ae0092039cdc522760cdc3dd805900e6244429d850b0112472c610891704f63cfc1d983bf1eb2387c5c24059866e1eec2d18059227632ac0b340598b46245c4808089022a1eec0018239122208d40f781f11ba60162044c53b00ce1eec1ba806d12020be4043850b1fd64004001408786ea0d840a482750c56217404f835303b6374a042cdcd02290166012833700b23d94104824e810735842f28bf681030864471407785d6103a030c15b0c1a1dcc38f87010d9e056c042808902e20284030817300ee23fc04080eb0106061c495834302e9020e3678085010e060440783411029020638f87010112020c040889909e6063a040c08501123ad44464077850a1f7c1af8081116e20bc1a1886906ea052413a83672422068c03b418f91563ae443e41818d9e0d0c33f808501061f0c769885e82e7183c76e815a80c3056c05087730ea61b3c04280611daa16ac0b9884d1006372c834886882e71d4c76a85ab010e02242c385e30a3e183c38981810b4a05cc10785550772063c367867f010a020c223862906ca0dd489c885f102a3b4c3e1418f8fe61ff4223907d0f7905ce35e86a902e6063c3fa418182b602b410787531daa16ac36781810fe60d0c31483750fed060635481738106021c14a406182b602843b986a90106021c0c088b7100a0a5410780ad111a0224042871f1d6a2264367867f01061b740b98ed300c21f220c0c08502b602843b9871f0d9e19fc04480830302200c3fa8191015a1fcc3fe83431da63ad43fb87bd00c21ffa0c8c7730d7a083c0c7d08d0fe506060ad80a10ee61aa4041808705260a54175820f1c121f920bac8211d6a209a0b8c77302e21b3c3a98ebd02ea060461388148303056c1a191c30fb505d60ad806d0dba470c3f541738dba0d0c43741718ee605d43548083010e05cc0c087d5031e05c43f9418f8ee6056c38f80850112214c27d804500ce1354268882712561f020c0c77302ea1b3c1a18180830f037c42c8ebf01b106060ad87790c7e1dcc38f80850112060483188530b5613ec3ed8a570fee036408a84d509a2218c49587c2830317fc040835905fe259c844836f00da418c429900f0b56340c3f58a570a4e20140bc80dc82e71d4c0b941758ea61b3c417834310d201b445b8173a0ca3b520b8c2eb052505be2fc861482b71ee40ad889f1076224c099872082b7021404188b110763b1c43a83430da61a0c0ad87cd1da6224a0adc83b1d8e21d41a186d10ea21c0c3568083010e13d40ad88bd10023af440388c7036a3afc440415b86c217fc0cb8fe2823f171c86085168153183405090630b56056c85f87730e82) (ReplayFast.packedGroup 6 0x17fc2bd8bcf071a330400b808d179e0e340448054811b17fc2c640898c3217fc2f485ed0c36185c047809101a2034c7bd913d0b362c145d98beb0b862fd42bf88c11192223c36e8871113608cc45c408581d2168203fc6dd002e10a44bd8afd00fe001c4f086dd0a760254035831115ae1b0c3418719216a3e7c0b280838e5e003203fc8f90dba036c4e4407d86b6403c3ae407b80662d62039d0d90067005c00383750016078c762883521aa13ec0198b61001a01cc0228973005a43bc5fb40739b5a146439a87131f3e42dc4b5403380160dd490987e701ee01d2007c56720c5002e00b8007001616e4314838f06ea315c89d8dc50e6e13ec0f18017006607c40078045149a28fc24a861317923592007c1e3001e47fc062400f83c647fc2fe8d8b1b9e25cc0078aef1ada0362019c5b918ae054a007c0b50089002e00b800f001600cc03d8285001e002c019808506ea0de41c882df0106005c0018bcf00fe000411d823d023e277421b8feb041e05fc722807301f63a5c055893318f604bc03e40858106005c1cd8bcf00f608ec00c87e68107005c1af807b845a01ea019c00f0af5002e007857b071e18a42dd8d5d0b7a16ec19b885303aa1d1c1ca8399001e002c1168f870822417469685a301f200cc02d8306801716f42dd833710a607543a3800f072a0e6400b817f023a0dcc6e98c43197204040f88ddd04a6302c7b2800a801f005c04180cb020207c408380fb001e418c7108d89066e021406184f11e7d02162cf8084801f020c07d810703e2167c007808586be0ae447f808d09f1003e04180fb020e07c408080cd0a52167c2ff8017001e0dd41bc838b05be0e3c3128085018636bc09385f309ba10ba042c5290b3e17fc5418caf0bea1374042400f8012020c0f8862b002e000c0838d89066e13c4000811f011214240074083a40e054a034c1b3175e06da02acd110f59005e00b8c1f0019005e2848ec7015a18ac1be8069002e083c02a8853014244ec54b8082815b214c02a80a11d8e21e202ac5ff00aa111c1c0859f0245015605685ff0aea3b1c28484a300aa2ce430e812880ab3b1c29382e3011a3b141be91ff1d8e2d8c7b38eaf00a90236762837b094614248ff8ec70aea17fc2d38029042a04a42948b630b860f7c0464129824e17fc2a785f50bd6319a093c5ff0a8a18c426440ad815a0f142ff80ad09e616944358447235e15542f785091651048e2ba817a823f28bc11e899e813b14a404e41199a66179429e409d86b617fc13a8c8502960274273842e8217042c41f4115829a36b4142876b0d5a045408c807586b220d440d83751d8e04b41c285130306426c03a411994b20a146af828f1395045608a8a5902322ac489389ca8233053452c806d1516012c4e541158d8a05340b641058bfe253207ac93d129225744bd868d12650186030812881cf01842b640c780c233a205fc061235102ee0308df28167018433140a980c236fa039c29b028d01ae1df821d024e178c2f2854118ee0e4a01bc5fd1061008e24a80ea804318d408c8072801b01ac01b8023001a00847e48ab5014226bc10e8d0b1a122adc8e08ab8804300340118fc901b20f4c4ab80df00422a8a006c023001a0dd4351808706be0e1441c80a9106a0dd4314848f06be0e143518b59239e1cdc3a380b30176002410a40bb8176031c84440bb81422a344b6822f123102ce18a801681530dd4351835f070a20d402cc2f3103d00361ba86a306be20d43148179091e05dc0068dc501ea1f4c0ed914f002d003641a83750c52123c35180e7010e003201bc06b004602cc55d8375015202fc0b48aef15ee228441a862902f213ec2d5848f02ee2b3c24a80590e8204143f38d5313a602ec7ff803715e50416450837501ef039c33740598e6a1d8402c851a81d718f46b2876100b3078c02c85ca81cf0bfc0bc40bf95de02a486a878712de18f430a87350d8a02fc42984fb1ae6001a05fc96f1522219c56e40b380460bec05490d51a662b740998006815322840548af3010e362c05f408786ea021c1b340a98a52074c07585111575021629487fb187e33ca035c02301521e1c04280090166041481a844701ce03dc107821900d626942ca4105802e083c07bc0f71fea1b14316861481ef37347fa8a7681670dd404280090166111c33782e50c5216ac07b86ef141e3cc450140f7939a3cc44dc40b386ea02cc0738fb90ddd039e4f989391db204d450440b3925a420c4e140858bfe28544e9808520c616ac0578abb224e1b0431f8a56815f09e41d6408593a6285417580850006014457b868d18aa2aea054c0a9142a274c57982eb0d76098425b869b225208dc0578a910abe3ec457b85b907ba3412057c6bb04c2259c55d82fb0dae229c57b91c1000502a605483bb204902a64e78a1104321bbc7fa85ab20c62a32011ca63015e019c4cb80450c1a1de43bd863f0e76293c01180a914ba0284429837909f6047c2688519092625040f18482815318343bc874f206a111c52f89410c0219c426885e109f6214c3138291144d008e306877313d602a452e844700462502010c60d0ef61cec3bc863f004102be52180b3015e289a059ca630c1a1dec39d87790c7e008407340af94c618343b9878706260cdc2828f811469027e0e887b0813738ec792407da22e000467082bf19c2))) (q (q (ReplayFast.packedGroup 6 0x2c145f78ba921620afc12c85c517ea00548268beb003e2e34743864b0d720bbc1428fc70119007e2ff822d1bbe0a1459f88291bae285a00ac5ff0af62fbc0078bc104b242c45d9801503f6007c10780170006277478287490d8a267c0078bc11b9a1a7a00fc015001e2f042ff861b0c2e2e34158822506e603cc18980a08027001400785ff0c36185c11b80130af63d945908bc117de005400f8b8d0562096c1b9898b13121714245401f801e17fc30d861703fa018a00ac5ff050a08b40078bc1171a0a1c5d94013804a0014013803d0026009400280150bfe08b42ac801f0ace2fbc5f28b8d04b644aa00fc5ff045a156400f85c51722096c01d8cb317cd007e5f88be317120b0c12d803b003e190c32586eb0d72462c0428be923ca2cea00ac5ff007a004c11680250ab200142058567002a011c5f14015802a15642e28be717c22e4418f8e0f003d00f601280050ad215bc5f785c517e9004e01280050026009e59085671646171458e4013804a00140098be317ca159c2e28be6802700942ac8005001e186c30b803d0ace2fbc205801305722e348f2803b003e009c5f5403d850a00942ac80050bfe0104023805517c200f418f86ed0dea19443268e89003e2d0c09e8b9080ab17140124047801e42c45f88bdd0586039c5e5833706420c945eb81c916b50106007861b0c2e004c15c91e500822e245f4803b0832007a020c5c517222fb401d801f004f383c6fc40258ab20014007861b0c2e2f045df8b110ad2159c0788bbb1786009c0208b31008e0ac48bf8bb500ba0c945db8b57059e07240738639004a2ee2023c00f000a2f042b48bbb177e009c5be80438bfe0222020c00f17822efc0138b7d0bfe186c30b809305720222013c00f0bfe004c32f813d045a2ee401a8b31050a0512012d1e51779004e02d865e800b0014007801307da0fe4201801517be2c845e08b8d17ca007c32186eb1cbe11dc23c8bf30c4a2fd200fc25b1151004e02180130ab2003c2f4801f07da0fe4201857317ca3e6c5ef8bc105c20e9412d80ef1d0e190c32586eb0d720f648c5847717d62fcc0488737004a2de200fc00508062e32009c62b0bd2185c009808f012203442cd883880271204002800f002600548fb8bdf16422f045c680ef04b6007c084849d087201e4322865100822cfc4118beb07da16445f2401fa3ee2c840028b8d17b2004c00a8b790976007a012c00f17822f6416085ed0c36413c709808517660a1459f82d90d5e03fc0378350803f06fc0078bc10582096c0778be500f202ec325847908e21ae45fa8beb209e41345d94015803e2c5c0238b0a80270f941fd8005001e2c845e08b8d17b22f94077825b0076004c39b8bff00f210e422a8645167e19440204013964200ec0078bc104b60b0430c85ff0c36185c5bc81bf002611c45f591e50756112c59f8c0f002a0932009cb21001e2f040778013018d001601383ed004a003c30c861b0c2e010c2018bc117be2f9401e83a500aa09340028b5d00ce2ea403086452521019e00785ff0c36185c0fe832522fe018e456822c80c3003c5e080ef17ca18642ff861b175209641668bf500c22ecc6c28b670626043c0d79137151e033a030c09f002e2de40b1800680ab003c5e080ef0bfe3aa404d813f17523c9414281892522043c3228b670ca22ecc04b829f167d00160078bc101de057c60886430cd20014189814e800b2f9402a800520b62ea2002c15f001e2f040778c110c86143c5f98669022209640028e8b17ea18945ec40558bd23e6c34885728087100c590402780b6003c2ff861b0c2e08b42088e9f079a115407c402588062f3a00fc03d00762e12009c6190c36185c5908b7902c60584126801f16b9003e02a85590bda004c189800f00ce055c013832d0732018c05584bf097a0ff4201806101da0094121803b17422e9c5cf8ba5196611dc74d804302c62cbc5428b4680c3017c5b58b7316de2ddc5ba8b710596073423b80f107aa1bd40594025815617fc00985ed001e009c19685e900aa019c25f857708060ff416b84bd00c6017c1cc815702b2156417286190c3601a4152822d0fb23c94056913f050a119c7498c9f015201845a38163004902a65eb8bd317aa40b459a406181da017c16580610152190c6dd865907ae058c5a6406996f62e2c5c38b83170a2e2423b82cb00d20f52056c5ff1f0e1eb411640ab801e019c02a85e90155018e007806700aa17a403180ab897e15ca031c0130bda003c013832d0732019c02a8559097e12f42048b1f161a2c2458c8b1508ee018c165840307ae2c74034c6f5017d009e033800f00aa17a41c68027162612fc2048572804f019c00780550bd212fc2b9838d00ce12f45e684bf178e0e445b680ed001e00040098377062601542ac83fd0806090c5e28bcb16fe145415280271665019e00780130bda376c198400f802601540078066804b001c01289690c19019e009823706260b942ff8bcf071a0e641928bd916f22d740df8069000e019c01281510c1a19b43bc86890d3a097412f821d14c2420c48940698c32186c30b816102ba2c84735824c802736e402a801305e20bcc21540138bfe08b400b837316fe0e341cc85ff045a0dcc5b48df11b72015417286190c3618a476280130b7203f403a8b2d00d2076407a818d16bd022600b837280ab) (ReplayFast.packedGroup 6 0x1f2062c0a9010d02262d3810b042901de0448dad00ed02ce26f800c80ef000c05980950c26031401185290a86083c03b805c818b0254309815500b902260598285012a184c29790351ffa0174044807681870bac02e40b3812a184c00080b30b56418c314809306ca0bf489c86cd1b5a1e0a059c2850166000466b80231b5a11fc81a80028183125404f40bf8ec2295c02e40bd8432023205dc509001902de36786bd1b9a20cc72a4017802e477a011c0170045007e00b801e816b005c08a4099802e0262003c017000d01c600b80708007005c00140b3802e4492058c017078d02be00b91f8815b005c6d540ab802e2d82054c0171079029e00b88b2814b005c44a40a1802e2b2a04fc0171499026e00b8ad0812f005c4994095802e28fa049c017145d024600b8a58811f005c545408d802e276a042c0171419020600b8a1880ff005c54a4079802e2a9a03ac01713fd01ce00b8a7c80df005c5584069802e21da033c01713f1019600b895c80c7005c4db4061802e27c202fc0171291017600b899e80b7005c4d44053802e272a01cc01712d500de09990388003005c0008ac700ea005c01c8001158e141401b88c9066e014c05c4001802e001c00b86dd05f60ce401b8afd12f604bc39e830d001a1b0c34190b502ca15d48ff85091ece3d342448001086100e600b802300fe00de00b89e1002e016c57e805d15ae1b7401c8ac71b5623242cc8037041e02542d585a70271016e00b803900b5017600b8039158e1b742238015004602dc50f4039802e214401c8ad715fa125486a86dd0bfa0dd441a862909f616ac075405b958e1b7450f811713c10106020800c8047008c763800d14da3ff48df871500b5008e5368ac305f6184c02e802312ee3584573405d801a2b0c3098a6d1ffa1e2438c805b9e022b9a011c02300b613d401e405b8946001c5368ae70266016c1b084f502fa3b8c86d80b100ca33fc12580d48047008c003403b89f64332011cae7004625dc098803b00b629b2011cae700462b0c309881d14d9016e81c8ac28047008c096403b917e0d6400783750425008e7fe8851001a184441a837515f218a401d84fb0b56008c56940578c1e0462000c0010a6100a6000802880ab0004071404d80020372023c001047501060008380807b00042f3403b800214d201cc0010e6500d600086fc804f00043e540258002350200fc13714f90076279800c802b000462e40058b3e04340024013866e01ca007c001015d00168bf91d28003000430b861b000a17fc116804d1d3e07fc6fb4005802e0004007861b0c2e102471482b9011900060098005001e00542ac8027000200745888bad172a42c43478da10c86003c2ff8e8700f22df401a803920ba05045a5401d8002009c00a85590026001400785ff0c36185c00f822d050a22b40fa8025216200745d282bf0d6647aa00ec00f2162185c30d85ff045a22b40fa801d050a41742ac8619007601e401c8141168e093409080a50aca2d3201dc6430c96368435c91eb05de0af45c94025804e185c007861b0bfe007c11688ad03ea0ad400080150ab2004c0028b1d161a17148f58b2116461a642b286f50081000601380150026001400785ff0c36185c012822d056a00ec0008b1d161a2c4c5878b210ab20cdc1898c870d321bd42e28b230aca0102000c617001e186c2ff822d115a007415a841120ba156402f90b104b22e945d48001172600f40928b4702c6057c5b58b5507fa0fcc1c784bd173e2e845ce8ba708d60c7c0e68a68807b2ea42ac803d173e478432186eb063e0f8c5d0403d8bfe0fa48f2922b17422e8c0538df902861bd401e8b468077009c0078013002a00145df8bad172a2ed45e0803b07fa2ee201ec64d182100ee2ac800f07c62eec18f86f31b0e09fa013c005001e17fc013822d03fe377c1428e9f006a016c01d8bbf16622ee474484411782165c1f98bba807700ec01381ff1d3e016c01a85ff045a0a146ef8013000a00f412c8ba5165e2e7c5d48e890882165c1f98ba0807b00140138ddf03fe3a7c02d80350bfe08b41428047002900ee0138ddf000a07fc74f805b00ae00d42ff822d050a0054009803b007a011e58e8b07162e1714744844116422c8c2cb8565163100f601e8b3b169e035c021c017010100f62ac85c5007a2f7c5cf8be1014a15945ed403d8ab20cac32186450dd6194418f8e89167e2d0c2b28b368077003c5df8b1116622ee405e832a804f003c00f8bc1001e007c5be8013172a07dc588803b000a42c45df8025002a156474386431b4209048f7856519662eea00fc013004a00542ac8005001e186c30b8027007a2c7458685c523da2c845918699003e159437a82b900832c648c5831f163500f600a8013004a009c2ac8005001e186c30b90b1007a2e942e28ba91756007c2b282b917423a1c32186eb1bf20c7c5d191e5173d00f600a8013004a009c01d85591a6247b2013c559002600145858b7b171202942e28b87171a15945c84025804a009c585825916f5009e12d80c0804b003c5888b7d04ae2e5200fc0150ab217fc00f8013000a003c0128b1116fa2e5485882431d0e0dcc30186430cfa36847bb40258ab217140218b0b16f62e440528565170d007e0098005001e2c745d28bbf171242c412c856323d900560098005001e17fc2bd8b211782)) (q (ReplayFast.packedGroup 5 0xd941bc800300fe181404680710d6a046c364801700f602da004c045010202f42cc8005800a003c0028079012a01d403182eb04320024001800d04320bac2fe802b004601240668460801b177c18580d918461b02004c0090b72014404a807500c60864011822d0a06418c19b8b808013002424a80d8801302b404a807500c617f487b4005800a003404a80790002036424a8009003e000c00d8717000e01bc0998fa3185a01f447f8022803f003403c806f012a01a40318089004601ac09980068013025430780630a06008c0328009003d006e31f81f90005004e29f808c801b00a400940058036001403780950bfa46fc38a8fa3000d00162d18005001a006e2d1808700320092006c023012a018c012807d00ca036a002c529240e00cc03c809501b212542fe8005006200bc00687cf1a7216ac10790e70ec21af487d8f96800b00cc06c8079092a018c90385290b4600142cd8c210f9e09cc00185ab0086006c04e8027014601ca002c03301b201e403192070a5200fc00d809d004e001403980950bfa036429485a3004a01f40578065227600840828003047a2d2201fc40d00f21254903867b06320ee422187050ed2439c2d5916e8067481c294803302964824182800d008500a61ad82ff006a42244b3836f00da09c418480290542009441a9069070e0a9c062804d232215ac01f4029806a02e2007c035001e00a4030804b00b2016c042811300cd016e070813700b5012e30880588053018405880990096000401486ff0ba2000a025c061013202c4307804b005101860308dad106a41a405d85ab1ede02fa03bc22100ed03362d680008187189c2df87b28183030c030409780c20ce403b40918a4a1d343fc406580ca04d4037408b8182011201ac505066e09e41ba803480f7022c68b4035906a00d403d82f105e61a8c40f40438cf634e2014c043012d005600e8015012a184c014876b0c7e027c02280bb0d2d01760018d1500b9017e42980932276000c00a80950c560d9435a805c8053005404a805f02d6007404f86130f061c740638091008e254a00ec015012a184c02f87830e3a00f400e809102d63cf427d88530c56024c1b28028818f132c27c400d885a0032062c4db001902be26c800c813b12ac006407d89ea0032019d207013900661af8018800b00146c440298c26394a00ac0330052003404884a1018a1a5400a80ab0a79005600a80338d62027c02280c5000200cc011807d20e21d6438280af0ead01f604f80c50002105c02ccec7001900ce03e8003015200cc41a8dc500b22d6203ec09f00ba031400085ad0a4a01f404984cf008901f62ac838305fe) (ReplayFast.packedGroup 4 0x70002000c04b8004800f0004001803d1b5a13dc00e4005801e0252000c007000a04cc00180570232000430880b2800b001c01680b5010a00140558039016a02141af800320721a14037810302ca421c04781370c22020a002c00301be008c001803500de184c81c8599055e04ac10780770d9a013c04240038016003400286130006008c281805300120012001c005001a000c00480a08007169c47f8dad000a184c00687830d9a1c7400185ab0c52189c1b284fb01763954063826121c23884008800118c20292001c003092a00143098dad1f2d00366d6809f00060014309803b1b5a001430987830d9a18d4365876b0e9e0054054885300be18ac049800106ca0bf419f805d067a0594061826101c9002e6d680050c26002c045876b0c7e003431385ab0182172a006c09f000a184c0018dad0075002e002800b00120212005c005016a002601b8006800700240068005008a0bec2fe800b0002184c04d8019000616b4292802d0026105c2508a53012213ec429807e8027169c0228001008202ec00b8853002601fa00cc009001a029c044400d800a0114005800100462ab4046400b8012168c0028339001616e48e08c2100aa45ba005c009008a011c00c800b06be168c00281531b1a032c06482f3073e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27085 : (runProg 6 (evenMask 217) (s27085,get4 s27085 0) p27085).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h56 h64 h76 h84 h90 h96 h100 h107 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u100 Z2270 100) 107) 108)
  have u112 := (R u108 (R u107 (R u100 Z2273 100) 107) 108)
  have u124 := (R u108 (R u107 (R u100 Z2276 100) 107) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27085 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4227 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R Z5258 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1860 100),Z6737,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u57 Z3020 57)⟩,⟨⟨Z194,(R Z4547 u124 124),Z194,Z194⟩,⟨Z1074,Z5460,Z1074,Z1074⟩,⟨(R u71 Z2012 71),Z7158,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3454⟩,⟨⟨(R u71 Z365 71),(R (R Z4811 u76 76) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),(R Z5858 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2425 u63 63),Z3672⟩,⟨⟨Z646,(R Z5062 u84 84),Z646,Z646⟩,⟨Z1591,(R Z6363 u28 28),Z1591,Z1591⟩,(R Z2740 u54 54),Z3868⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4275 u90 90) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,(R Z5313 u90 90),Z882,Z882⟩,⟨Z1899,Z6886,Z1899,Z1899⟩,(R u126 Z3209 126)⟩,⟨⟨Z288,(R Z4644 u124 124),Z288,Z288⟩,⟨Z1109,(R Z5532 u106 106),Z1109,Z1109⟩,⟨(R u57 Z2089 57),Z7383,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3521⟩,⟨⟨(R u65 Z427 65),(R (R Z4892 u76 76) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,(R Z6022 u52 52),Z1372,Z1372⟩,(R u57 Z2509 57),Z3737⟩,⟨⟨Z685,(R Z5088 u84 84),Z685,Z685⟩,⟨(R (R u96 Z1658 96) u128 128),Z6422,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u126 Z2806 126),(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4328,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z940,(R (R Z5363 u90 90) u106 106),Z940,Z940⟩,⟨Z1937,(R Z6949 u28 28),Z1937,Z1937⟩,Z3337⟩,⟨⟨(R u7 Z316 7),Z4696,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),Z5573,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2226 107),(R Z7586 u52 52),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3568⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4944 u90 90),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1472 u30 30),(R Z6095 u52 52),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R Z2585 u54 54),Z3776⟩,⟨⟨(R u7 Z714 7),(R (R Z5146 u84 84) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1735 u36 36),(R Z6526 u52 52),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u127 Z2869 127),(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4384 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R Z5393 u90 90),Z1023,Z1023⟩,⟨Z1974,(R Z7072 u28 28),Z1974,Z1974⟩,Z3388⟩,⟨⟨(R u71 Z333 71),(R (R Z4764 u76 76) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R (R Z5769 u106 106) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2332,(R (R Z7695 u28 28) u52 52),Z2332,Z2332⟩,Z3620⟩,⟨⟨Z551,Z5008,Z551,Z551⟩,⟨(R u126 (R u96 Z1542 96) 126),Z6247,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,Z2642,Z3827⟩,⟨⟨(R u71 Z751 71),(R (R Z5188 u84 84) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1797 100),Z6626,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u57 Z2945 57),(R (R Z4150 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4248 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z5269 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6796 u28 28),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4563 u106 106) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R Z5469 u106 106),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z7217 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3471⟩,⟨⟨(R u71 Z369 71),(R Z4820 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1282 u90 90),Z5970,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u127 (R u107 Z2439 107) 127),Z3689⟩,⟨⟨Z652,(R Z5067 u84 84),Z652,Z652⟩,⟨(R u96 Z1633 96),Z6382,(R u96 Z1633 96),(R u96 Z1633 96)⟩,Z2748,Z3876⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4286 u90 90) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z909,(R (R Z5320 u90 90) u112 112),Z909,Z909⟩,⟨Z1908,Z6890,Z1908,Z1908⟩,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z294,(R Z4658 u112 112),Z294,Z294⟩,⟨Z1118,(R Z5543 u106 106),Z1118,Z1118⟩,⟨(R u121 Z2126 121),(R Z7491 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3528⟩,⟨⟨Z436,(R (R Z4905 u84 84) u90 90),Z436,Z436⟩,⟨Z1381,Z6031,Z1381,Z1381⟩,(R u121 Z2538 121),Z3752⟩,⟨⟨Z692,(R (R Z5100 u84 84) u124 124),Z692,Z692⟩,⟨(R u1 Z1672 1),(R Z6442 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2818 126),(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4340,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z958,(R Z5368 u90 90),Z958,Z958⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6990 u52 52),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3355⟩,⟨⟨(R u71 Z320 71),(R Z4716 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R Z5713 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7591 u28 28),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3574⟩,⟨⟨Z499,(R (R Z4950 u90 90) u124 124),Z499,Z499⟩,⟨Z1485,Z6119,Z1485,Z1485⟩,Z2599,Z3783⟩,⟨⟨(R u7 Z722 7),(R (R Z5153 u84 84) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1754 100),(R Z6549 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z4107⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4399,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R (R Z5399 u90 90) u112 112),Z1046,Z1046⟩,⟨(R u7 Z1981 7),(R Z7085 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3422⟩,⟨⟨(R u7 Z337 7),(R (R Z4782 u76 76) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1189 56),(R (R Z5781 u106 106) u124 124),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R Z2342 u125 125),(R Z7742 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3641⟩,⟨⟨Z605,(R Z5017 u106 106),Z605,Z605⟩,⟨(R (R Z1575 u32 32) u63 63),Z6294,(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,Z2649,Z3831⟩,⟨⟨Z780,(R (R Z5198 u90 90) u106 106),Z780,Z780⟩,⟨(R u100 Z1847 100),Z6654,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u121 Z2951 121),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4256 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,Z5286,Z866,Z866⟩,⟨Z1874,(R Z6829 u28 28),Z1874,Z1874⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4582 u106 106) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1099 u54 54),(R Z5486 u124 124),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2024,(R Z7254 u28 28),Z2024,Z2024⟩,Z3500⟩,⟨⟨(R u1 Z389 1),(R (R Z4857 u76 76) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5986,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u127 (R u107 Z2444 107) 127),Z3696⟩,⟨⟨Z663,(R (R Z5074 u84 84) u90 90),Z663,Z663⟩,⟨(R u96 Z1640 96),Z6398,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2758,Z3881⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4294 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5329 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1920,Z6894,Z1920,Z1920⟩,Z3318⟩,⟨⟨Z298,(R (R Z4667 u112 112) u124 124),Z298,Z298⟩,⟨Z1124,(R (R Z5549 u106 106) u124 124),Z1124,Z1124⟩,⟨(R Z2161 u46 46),(R Z7520 u52 52),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3534⟩,⟨⟨Z453,(R Z4917 u84 84),Z453,Z453⟩,⟨(R Z1391 u123 123),Z6058,(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R u121 Z2547 121),Z3757⟩,⟨⟨Z701,(R (R Z5108 u84 84) u112 112),Z701,Z701⟩,⟨(R u65 Z1698 65),Z6471,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u56 Z2829 56),(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4352,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5375 u90 90) u106 106) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1957,(R Z7000 u28 28),Z1957,Z1957⟩,Z3373⟩,⟨⟨(R u71 Z325 71),(R Z4745 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R (R Z5736 u112 112) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2316 u46 46),(R Z7596 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3594⟩,⟨⟨(R Z518 u43 43),Z4961,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1496 u125 125),(R Z6162 u52 52),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2608,Z3801⟩,⟨⟨(R u71 Z736 71),(R Z5168 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z6563 u28 28) u52 52),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,(R u57 Z2936 57),(R Z4124 u84 84)⟩⟩,⟨⟨⟨Z155,Z4408,Z155,Z155⟩,⟨Z1054,(R (R Z5413 u90 90) u124 124),Z1054,Z1054⟩,⟨(R u7 Z1990 7),(R Z7118 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3428⟩,⟨⟨(R u7 Z341 7),(R (R Z4791 u76 76) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 Z1210 96),Z5824,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2347 u125 125),(R Z7754 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3647⟩,⟨⟨Z621,(R Z5038 u112 112),Z621,Z621⟩,⟨(R u96 Z1581 96),Z6318,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R Z2660 u123 123),Z3858⟩,⟨⟨(R u96 Z798 96),(R (R Z5206 u90 90) u124 124),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u100 Z1851 100),Z6686,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u121 Z2962 121),(R (R Z4184 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4270 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z875,(R (R Z5296 u112 112) u124 124),Z875,Z875⟩,⟨Z1885,Z6869,Z1885,Z1885⟩,(R u126 Z3205 126)⟩,⟨⟨Z269,Z4635,Z269,Z269⟩,⟨Z1103,Z5495,Z1103,Z1103⟩,⟨(R u100 Z2057 100),(R Z7322 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3506⟩,⟨⟨(R u65 Z418 65),(R Z4877 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1359,Z6002,Z1359,Z1359⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3713⟩,⟨⟨Z679,(R (R (R Z5081 u84 84) u90 90) u112 112),Z679,Z679⟩,⟨(R u96 Z1649 96),(R Z6410 u28 28),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2769 u125 125),(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4306 u90 90) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z919,(R Z5334 u90 90),Z919,Z919⟩,⟨Z1924,(R Z6899 u52 52),Z1924,Z1924⟩,Z3326⟩,⟨⟨(R u7 Z309 7),Z4680,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1128,Z5562,Z1128,Z1128⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z7559 u52 52),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3550⟩,⟨⟨Z461,Z4929,Z461,Z461⟩,⟨Z1447,Z6079,Z1447,Z1447⟩,Z2556,Z3761⟩,⟨⟨Z705,(R Z5140 u84 84),Z705,Z705⟩,⟨Z1712,Z6502,Z1712,Z1712⟩,(R u127 Z2862 127),(R (R Z4043 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4379,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,(R (R (R Z5380 u90 90) u106 106) u124 124),Z976,Z976⟩,⟨Z1969,Z7055,Z1969,Z1969⟩,Z3382⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R (R Z5761 u106 106) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2323,(R (R Z7650 u28 28) u52 52),Z2323,Z2323⟩,Z3609⟩,⟨⟨(R u107 Z538 107),Z4973,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z6195 u28 28),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,Z2613,Z3808⟩,⟨⟨(R u71 Z745 71),(R (R Z5174 u84 84) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1791 u43 43),(R Z6594 u52 52),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u57 Z2941 57),(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4514 u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1067,Z5425,Z1067,Z1067⟩,⟨(R u7 Z1996 7),(R Z7134 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3445⟩,⟨⟨(R u71 Z361 71),(R (R Z4795 u76 76) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R (R Z5841 u112 112) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z7768 u28 28) u52 52),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3663⟩,⟨⟨Z631,(R Z5049 u124 124),Z631,Z631⟩,⟨(R u127 (R u96 Z1586 96) 127),(R Z6342 u52 52),(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,(R u100 Z2695 100),Z3862⟩,⟨⟨(R u1 Z817 1),(R Z5220 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6732,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R u62 (R u57 Z2970 57) 62),Z4200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4231,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z5260,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z6738 u28 28),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4548 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1075,(R Z5462 u124 124),Z1075,Z1075⟩,⟨(R u71 Z2013 71),(R Z7178 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3456⟩,⟨⟨(R u71 Z366 71),(R (R Z4816 u76 76) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),(R Z5864 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2426 u43 43) u63 63),Z3675⟩,⟨⟨Z647,(R (R Z5063 u84 84) u106 106),Z647,Z647⟩,⟨(R u127 Z1592 127),Z6366,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R Z2741 u54 54),Z3873⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4276 u90 90) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,(R Z5316 u90 90),Z884,Z884⟩,⟨Z1900,Z6887,Z1900,Z1900⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨Z289,(R Z4650 u112 112),Z289,Z289⟩,⟨Z1112,Z5534,Z1112,Z1112⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7413 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3522⟩,⟨⟨(R u65 Z428 65),(R (R Z4896 u76 76) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,Z6026,Z1373,Z1373⟩,(R u57 Z2512 57),Z3738⟩,⟨⟨Z687,(R Z5096 u84 84),Z687,Z687⟩,⟨Z1659,Z6426,Z1659,Z1659⟩,(R u126 Z2807 126),(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4330 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z941,(R Z5365 u90 90),Z941,Z941⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6957 u52 52),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3351⟩,⟨⟨(R u7 Z317 7),(R Z4701 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z5575 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2228 107),(R Z7588 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3569⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4945 u90 90) u112 112),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1473,Z6098,Z1473,Z1473⟩,(R (R Z2586 u52 52) u54 54),Z3778⟩,⟨⟨(R u7 Z716 7),(R (R Z5149 u84 84) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1741 100),Z6530,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R Z2874 u120 120),Z4067⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4391,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R (R Z5395 u90 90) u124 124),Z1032,Z1032⟩,⟨Z1975,Z7082,Z1975,Z1975⟩,Z3390⟩,⟨⟨Z334,(R (R (R Z4766 u76 76) u84 84) u124 124),Z334,Z334⟩,⟨(R u71 Z1175 71),(R (R Z5770 u106 106) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2334,(R Z7696 u28 28),Z2334,Z2334⟩,Z3632⟩,⟨⟨Z557,(R Z5010 u124 124),Z557,Z557⟩,⟨(R u126 Z1546 126),(R Z6255 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2643,Z3828⟩,⟨⟨Z758,(R Z5193 u90 90),Z758,Z758⟩,⟨(R u107 (R u100 Z1799 100) 107),Z6634,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,(R u57 Z2946 57),(R (R Z4162 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4253 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R (R Z5270 u106 106) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1867 100),(R Z6804 u52 52),(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4564 u106 106) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R (R Z5471 u106 106) u124 124),Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R Z7225 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3472⟩,⟨⟨(R u71 Z370 71),(R Z4821 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5974,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u107 Z2440 107),Z3690⟩,⟨⟨Z653,(R Z5068 u84 84),Z653,Z653⟩,⟨(R u96 Z1635 96),Z6390,(R u96 Z1635 96),(R u96 Z1635 96)⟩,Z2749,Z3877⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4287 u90 90) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5321 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1909,(R Z6891 u28 28),Z1909,Z1909⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z295,(R Z4659 u112 112),Z295,Z295⟩,⟨Z1119,(R (R Z5544 u106 106) u112 112),Z1119,Z1119⟩,⟨(R u121 Z2128 121),(R Z7499 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3530⟩,⟨⟨Z440,(R Z4910 u84 84),Z440,Z440⟩,⟨Z1384,Z6039,Z1384,Z1384⟩,(R u121 Z2541 121),Z3753⟩,⟨⟨Z693,(R Z5104 u84 84),Z693,Z693⟩,⟨(R u65 Z1692 65),Z6446,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2825,(R (R Z4010 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4342 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z964 u84 84),(R Z5369 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1951,(R Z6993 u28 28),Z1951,Z1951⟩,Z3357⟩,⟨⟨(R u71 Z321 71),(R (R Z4733 u76 76) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R (R Z5715 u106 106) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2295,(R Z7592 u28 28),Z2295,Z2295⟩,Z3575⟩,⟨⟨Z514,Z4955,Z514,Z514⟩,⟨Z1487,Z6126,Z1487,Z1487⟩,Z2602,Z3784⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5155 u84 84) u106 106) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,(R Z6550 u28 28),Z1757,Z1757⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4400,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,(R (R (R Z5401 u90 90) u112 112) u124 124),Z1049,Z1049⟩,⟨(R u7 Z1984 7),Z7096,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3424⟩,⟨⟨(R u7 Z338 7),(R (R Z4785 u76 76) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u56 Z1195 56),(R (R Z5784 u106 106) u124 124),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2344 u125 125),(R Z7743 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3642⟩,⟨⟨Z609,(R (R Z5019 u106 106) u124 124),Z609,Z609⟩,⟨(R (R Z1578 u32 32) u63 63),Z6298,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,Z2652,Z3833⟩,⟨⟨(R Z782 u32 32),(R Z5200 u90 90),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u100 Z1848 100),(R Z6666 u52 52),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u121 Z2952 121),(R Z4175 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4258 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z868,Z5288,Z868,Z868⟩,⟨Z1876,(R Z6837 u52 52),Z1876,Z1876⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z247,(R (R Z4583 u106 106) u124 124),Z247,Z247⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5488 u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2030,(R (R Z7255 u28 28) u52 52),Z2030,Z2030⟩,Z3501⟩,⟨⟨(R u1 Z392 1),(R (R Z4862 u76 76) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R Z5990 u28 28),Z1341,Z1341⟩,(R u127 (R u107 Z2446 107) 127),Z3708⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5077 u84 84) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u96 Z1643 96),Z6402,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2761,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4296 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z915 u90 90),(R (R Z5330 u90 90) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1921,Z6895,Z1921,Z1921⟩,Z3319⟩,⟨⟨(R u7 Z304 7),(R (R Z4668 u112 112) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1125,(R Z5559 u112 112),Z1125,Z1125⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z7525 u28 28),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3545⟩,⟨⟨Z456,(R (R Z4919 u84 84) u124 124),Z456,Z456⟩,⟨(R Z1392 u123 123),(R Z6062 u28 28),(R Z1392 u123 123),(R Z1392 u123 123)⟩,(R u121 Z2548 121),Z3758⟩,⟨⟨Z702,(R Z5109 u84 84),Z702,Z702⟩,⟨(R u65 Z1703 65),(R Z6486 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u56 Z2832 56),(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4356,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,(R (R Z5376 u90 90) u106 106),Z969,Z969⟩,⟨Z1959,Z7017,Z1959,Z1959⟩,Z3375⟩,⟨⟨(R u71 Z326 71),(R Z4747 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z5741 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2318 u46 46),(R Z7632 u52 52),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3595⟩,⟨⟨(R Z519 u43 43),Z4962,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1497 u125 125),Z6166,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2610,Z3803⟩,⟨⟨(R u71 Z739 71),(R (R Z5170 u84 84) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1788 u36 36),Z6570,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z2938 57),(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨Z158,(R Z4414 u124 124),Z158,Z158⟩,⟨Z1056,Z5420,Z1056,Z1056⟩,⟨(R u7 Z1992 7),(R Z7128 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3430⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4792 u76 76) u90 90) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1222 96),(R Z5826 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u126 Z2382 126),(R (R Z7757 u28 28) u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3649⟩,⟨⟨Z625,(R (R Z5040 u112 112) u124 124),Z625,Z625⟩,⟨(R u96 Z1582 96),Z6322,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R Z2663 u123 123),Z3859⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z5214,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z6702 u52 52),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R u121 Z2963 121),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4271 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z877,(R Z5301 u124 124),Z877,Z877⟩,⟨Z1893,(R Z6883 u52 52),Z1893,Z1893⟩,(R u126 Z3206 126)⟩,⟨⟨Z270,Z4636,Z270,Z270⟩,⟨Z1105,(R Z5497 u124 124),Z1105,Z1105⟩,⟨(R u100 Z2069 100),(R Z7341 u52 52),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3509⟩,⟨⟨(R u65 Z421 65),(R (R Z4881 u76 76) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),Z6006,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2478 u46 46) u64 64),Z3715⟩,⟨⟨Z680,(R (R Z5082 u84 84) u90 90),Z680,Z680⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z6411 u28 28),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,(R Z2770 u125 125),(R (R Z3980 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4307 u90 90) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z922,(R Z5335 u90 90),Z922,Z922⟩,⟨Z1925,Z6900,Z1925,Z1925⟩,Z3328⟩,⟨⟨(R u7 Z312 7),(R Z4686 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1129,(R Z5564 u124 124),Z1129,Z1129⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z7566 u52 52),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3563⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4931,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1461,Z6082,Z1461,Z1461⟩,Z2560,Z3762⟩,⟨⟨(R u7 Z707 7),(R Z5142 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1717,Z6506,Z1717,Z1717⟩,(R u127 Z2865 127),(R (R Z4044 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4380,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z982,(R (R Z5390 u90 90) u112 112),Z982,Z982⟩,⟨Z1971,(R Z7058 u28 28),Z1971,Z1971⟩,Z3384⟩,⟨⟨(R u71 Z330 71),(R (R Z4754 u76 76) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R Z5764 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2325,Z7673,Z2325,Z2325⟩,Z3610⟩,⟨⟨(R Z540 u76 76),Z4975,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1535 126),Z6214,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2632,Z3823⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5176 u84 84) u112 112) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 (R u100 Z1793 100) 107),Z6602,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,(R u57 Z2942 57),(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4531,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1070,Z5427,Z1070,Z1070⟩,⟨(R u7 Z1997 7),(R (R Z7135 u28 28) u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3446⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4797 u76 76) u90 90) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),(R (R Z5845 u112 112) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2401,Z7782,Z2401,Z2401⟩,Z3665⟩,⟨⟨Z632,(R Z5052 u124 124),Z632,Z632⟩,⟨(R u127 (R u96 Z1588 96) 127),Z6350,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,(R (R (R Z2714 u84 84) u120 120) u124 124),Z3863⟩,⟨⟨(R u1 Z823 1),Z5229,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1856 100),Z6733,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u62 (R u57 Z2971 57) 62),Z4211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4239,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z5262,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z6754 u28 28),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4559 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R Z5465 u106 106),Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R Z7192 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3458⟩,⟨⟨(R u71 Z367 71),(R Z4818 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1279 121),(R Z5947 u52 52),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2427 u43 43) u63 63),Z3677⟩,⟨⟨Z649,(R Z5065 u84 84),Z649,Z649⟩,⟨(R u127 Z1594 127),Z6370,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R Z2743 u54 54),Z3874⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4282 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z887,(R (R Z5317 u90 90) u106 106),Z887,Z887⟩,⟨Z1903,Z6888,Z1903,Z1903⟩,(R u127 Z3257 127)⟩,⟨⟨Z290,(R Z4651 u112 112),Z290,Z290⟩,⟨Z1114,Z5536,Z1114,Z1114⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7418,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3524⟩,⟨⟨(R u65 Z430 65),(R (R Z4899 u76 76) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,Z6029,Z1375,Z1375⟩,(R u57 Z2518 57),Z3739⟩,⟨⟨Z689,(R Z5097 u84 84),Z689,Z689⟩,⟨(R u1 Z1663 1),Z6430,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2815 126),(R Z3994 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4332 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R (R Z5366 u90 90) u112 112),Z943,Z943⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6961 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3352⟩,⟨⟨(R u71 Z318 71),(R Z4704 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R Z5579 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2230 107),(R Z7589 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3570⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4946 u90 90),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1475,Z6114,Z1475,Z1475⟩,Z2590,Z3780⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5150 u84 84) u106 106) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1750 100),(R Z6538 u28 28),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u56 Z2888 56),(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4392,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1038,(R (R Z5397 u90 90) u112 112),Z1038,Z1038⟩,⟨Z1976,Z7083,Z1976,Z1976⟩,Z3412⟩,⟨⟨(R u7 Z335 7),(R (R Z4768 u76 76) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R (R (R Z5772 u106 106) u112 112) u124 124),Z1182,Z1182⟩,⟨Z2336,(R Z7732 u52 52),Z2336,Z2336⟩,Z3633⟩,⟨⟨Z599,(R (R Z5014 u106 106) u112 112),Z599,Z599⟩,⟨Z1553,Z6271,Z1553,Z1553⟩,Z2645,Z3829⟩,⟨⟨Z771,(R Z5194 u90 90),Z771,Z771⟩,⟨(R u100 Z1845 100),(R Z6646 u52 52),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u57 Z2947 57),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4254 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R (R Z5275 u106 106) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R Z6808 u28 28),Z1871,Z1871⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4575 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,Z5482,Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R Z7238 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3495⟩,⟨⟨Z386,(R Z4822 u76 76),Z386,Z386⟩,⟨(R (R Z1311 u28 28) u30 30),Z5978,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u127 Z2441 127),Z3691⟩,⟨⟨Z654,(R (R Z5071 u84 84) u124 124),Z654,Z654⟩,⟨(R u96 Z1637 96),(R Z6394 u52 52),(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2755,Z3878⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4288 u90 90) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5322 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1914,Z6892,Z1914,Z1914⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z296,(R (R Z4665 u112 112) u124 124),Z296,Z296⟩,⟨Z1121,(R Z5545 u106 106),Z1121,Z1121⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7510 u52 52),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3531⟩,⟨⟨Z450,(R Z4913 u84 84),Z450,Z450⟩,⟨(R Z1389 u123 123),Z6046,(R Z1389 u123 123),(R Z1389 u123 123)⟩,(R u121 Z2542 121),Z3754⟩,⟨⟨Z699,(R (R Z5105 u84 84) u106 106),Z699,Z699⟩,⟨(R u65 Z1694 65),Z6450,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u56 Z2826 56),(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4347,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),(R (R Z5371 u90 90) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1952,(R Z6995 u28 28),Z1952,Z1952⟩,Z3359⟩,⟨⟨(R u71 Z322 71),(R (R Z4735 u76 76) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),Z5728,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2310,(R Z7594 u28 28),Z2310,Z2310⟩,Z3589⟩,⟨⟨(R Z515 u43 43),(R Z4959 u112 112),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1490,Z6142,Z1490,Z1490⟩,Z2605,Z3787⟩,⟨⟨(R u7 Z725 7),(R (R Z5165 u84 84) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1763 u106 106),(R Z6558 u28 28),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4404,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,(R (R Z5406 u90 90) u124 124),Z1051,Z1051⟩,⟨(R u7 Z1986 7),(R Z7097 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3425⟩,⟨⟨(R u7 Z339 7),(R (R Z4788 u76 76) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u56 Z1201 56),(R Z5819 u112 112),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R Z2345 u125 125),(R Z7747 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3644⟩,⟨⟨Z615,Z5030,Z615,Z615⟩,⟨(R Z1579 u63 63),(R Z6310 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2655,Z3837⟩,⟨⟨(R Z783 u32 32),(R (R Z5201 u90 90) u112 112),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6670,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R u121 Z2953 121),(R Z4176 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4259 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z869,(R Z5290 u124 124),Z869,Z869⟩,⟨Z1877,(R Z6842 u28 28),Z1877,Z1877⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z267,(R (R Z4584 u106 106) u124 124),Z267,Z267⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5492 u112 112) u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u56 Z2044 56),Z7278,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3503⟩,⟨⟨(R u1 Z398 1),(R (R Z4864 u76 76) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1352,Z5994,Z1352,Z1352⟩,Z2463,Z3710⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5078 u84 84) u90 90) u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u96 Z1644 96),Z6406,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z2766 u125 125),Z3918⟩⟩,⟨⟨⟨Z35,(R Z4299 u90 90),Z35,Z35⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5332 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1922,Z6896,Z1922,Z1922⟩,Z3321⟩,⟨⟨(R u7 Z305 7),Z4676,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1126,Z5560,Z1126,Z1126⟩,⟨(R u108 (R u107 Z2216 107) 108),(R (R Z7529 u28 28) u52 52),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3546⟩,⟨⟨Z459,(R Z4921 u90 90),Z459,Z459⟩,⟨(R Z1393 u123 123),Z6066,(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R u121 Z2550 121),Z3759⟩,⟨⟨Z703,(R Z5111 u84 84),Z703,Z703⟩,⟨(R u65 Z1704 65),(R Z6494 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2838,(R Z4035 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4362 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,(R (R Z5377 u90 90) u106 106),Z971,Z971⟩,⟨Z1963,(R Z7043 u28 28),Z1963,Z1963⟩,Z3376⟩,⟨⟨(R u71 Z327 71),(R (R Z4749 u76 76) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R Z5745 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2319 u46 46),(R Z7641 u52 52),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3596⟩,⟨⟨Z531,(R Z4964 u124 124),Z531,Z531⟩,⟨(R Z1498 u125 125),Z6182,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2611,Z3805⟩,⟨⟨(R u71 Z740 71),(R (R Z5172 u84 84) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1789 u36 36) u43 43),Z6574,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,(R u57 Z2939 57),(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨Z162,(R Z4415 u124 124),Z162,Z162⟩,⟨Z1058,(R Z5421 u106 106),Z1058,Z1058⟩,⟨(R u7 Z1993 7),(R Z7131 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3441⟩,⟨⟨(R u7 Z343 7),(R (R Z4793 u76 76) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5830 u124 124),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u126 Z2384 126),(R (R Z7761 u28 28) u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3651⟩,⟨⟨Z628,Z5043,Z628,Z628⟩,⟨(R u127 (R u96 Z1583 96) 127),Z6330,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,(R Z2664 u123 123),Z3860⟩,⟨⟨Z811,Z5216,Z811,Z811⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6710 u52 52),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4272 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z879,(R Z5305 u124 124),Z879,Z879⟩,⟨Z1894,Z6884,Z1894,Z1894⟩,(R u126 Z3207 126)⟩,⟨⟨Z271,(R Z4642 u124 124),Z271,Z271⟩,⟨Z1106,(R Z5501 u124 124),Z1106,Z1106⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7359 u28 28),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3512⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4887 u76 76) u112 112) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1369,Z6010,Z1369,Z1369⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3733⟩,⟨⟨Z682,(R (R Z5083 u84 84) u90 90),Z682,Z682⟩,⟨(R (R u96 Z1655 96) u128 128),Z6414,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,(R Z2771 u125 125),(R (R Z3985 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4308 u90 90) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z926,(R Z5336 u90 90),Z926,Z926⟩,⟨Z1928,Z6918,Z1928,Z1928⟩,Z3331⟩,⟨⟨(R u7 Z314 7),(R Z4687 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z5566 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z7568 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3564⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4935 u124 124),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1469 u30 30),Z6083,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R (R Z2581 u52 52) u54 54),Z3763⟩,⟨⟨(R u7 Z710 7),(R Z5143 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1718,Z6510,Z1718,Z1718⟩,(R u127 Z2866 127),Z4055⟩⟩,⟨⟨⟨Z88,(R Z4382 u106 106),Z88,Z88⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5391 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1972,Z7068,Z1972,Z1972⟩,Z3385⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4758 u76 76) u84 84) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R (R Z5766 u106 106) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2326,(R Z7688 u28 28),Z2326,Z2326⟩,Z3611⟩,⟨⟨Z547,(R Z4977 u124 124),Z547,Z547⟩,⟨(R u126 Z1536 126),(R Z6226 u52 52),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R Z2635 u52 52),Z3824⟩,⟨⟨(R u71 Z748 71),(R (R Z5181 u84 84) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1794 100),Z6610,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u57 Z2943 57),(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4539,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1072,(R Z5429 u124 124),Z1072,Z1072⟩,⟨(R u71 Z2007 71),Z7146,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3447⟩,⟨⟨(R u71 Z363 71),(R Z4799 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R (R Z5848 u112 112) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2405,Z3670⟩,⟨⟨Z635,(R Z5058 u84 84),Z635,Z635⟩,⟨(R u127 (R u96 Z1589 96) 127),Z6358,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,Z2719,Z3864⟩,⟨⟨(R u65 Z840 65),Z5231,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6734,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4215 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4247 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z5266 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1863 100),(R Z6783 u28 28),(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4562 u106 106) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R (R Z5466 u106 106) u112 112),Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R Z7205 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3469⟩,⟨⟨(R u71 Z368 71),(R (R Z4819 u76 76) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1280 121),Z5954,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u107 Z2438 107),Z3679⟩,⟨⟨Z651,(R (R Z5066 u84 84) u112 112),Z651,Z651⟩,⟨(R u127 Z1595 127),Z6374,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R Z2744 u54 54),Z3875⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4283 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z897,(R Z5319 u90 90),Z897,Z897⟩,⟨Z1905,Z6889,Z1905,Z1905⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z293,(R Z4654 u112 112),Z293,Z293⟩,⟨Z1115,(R Z5540 u124 124),Z1115,Z1115⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7447 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3527⟩,⟨⟨(R u65 Z431 65),(R Z4904 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,Z6030,Z1379,Z1379⟩,(R u121 Z2535 121),Z3750⟩,⟨⟨Z691,(R Z5098 u84 84),Z691,Z691⟩,⟨(R u1 Z1666 1),Z6438,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2816 126),(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4338,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z956,(R Z5367 u90 90),Z956,Z956⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6980 u52 52),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3353⟩,⟨⟨(R u71 Z319 71),(R Z4715 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R Z5582 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2233 107),(R Z7590 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3572⟩,⟨⟨Z496,(R Z4948 u90 90),Z496,Z496⟩,⟨Z1484,Z6118,Z1484,Z1484⟩,Z2596,Z3782⟩,⟨⟨(R u7 Z720 7),(R (R Z5151 u84 84) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1751 100),(R Z6542 u28 28),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z4098⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4394 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R (R Z5398 u90 90) u112 112),Z1044,Z1044⟩,⟨Z1977,Z7084,Z1977,Z1977⟩,Z3413⟩,⟨⟨(R u7 Z336 7),(R Z4778 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1183,(R (R Z5777 u106 106) u124 124),Z1183,Z1183⟩,⟨Z2339,(R Z7735 u28 28),Z2339,Z2339⟩,Z3635⟩,⟨⟨Z602,(R Z5015 u106 106),Z602,Z602⟩,⟨(R Z1574 u32 32),Z6275,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2646,Z3830⟩,⟨⟨(R Z779 u32 32),(R Z5197 u90 90),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6650,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u57 Z2948 57),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4255 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R Z5285 u112 112),Z864,Z864⟩,⟨Z1873,(R Z6816 u52 52),Z1873,Z1873⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4576 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5484,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R Z7251 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3498⟩,⟨⟨Z387,(R (R Z4824 u76 76) u124 124),Z387,Z387⟩,⟨(R Z1312 u28 28),Z5982,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u127 Z2443 127),Z3692⟩,⟨⟨Z657,(R (R Z5073 u84 84) u90 90),Z657,Z657⟩,⟨(R u96 Z1638 96),(R Z6395 u52 52),(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2757,Z3879⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4291 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z913 u84 84),(R (R Z5325 u90 90) u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1919,Z6893,Z1919,Z1919⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z297,(R (R Z4666 u112 112) u124 124),Z297,Z297⟩,⟨Z1123,(R Z5547 u106 106),Z1123,Z1123⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7512 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3533⟩,⟨⟨Z452,(R Z4915 u84 84),Z452,Z452⟩,⟨(R Z1390 u123 123),Z6050,(R Z1390 u123 123),(R Z1390 u123 123)⟩,(R u121 Z2544 121),Z3756⟩,⟨⟨Z700,(R Z5107 u84 84),Z700,Z700⟩,⟨(R u65 Z1695 65),(R Z6455 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u56 Z2828 56),(R (R Z4022 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4348,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z967 u84 84),(R (R Z5374 u90 90) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1954,(R Z6996 u28 28),Z1954,Z1954⟩,Z3372⟩,⟨⟨(R u71 Z324 71),(R Z4737 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R Z5730 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2313,(R (R Z7595 u28 28) u52 52),Z2313,Z2313⟩,Z3591⟩,⟨⟨(R Z517 u43 43),Z4960,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1495 u125 125),Z6150,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2607,Z3789⟩,⟨⟨(R u71 Z733 71),(R Z5166 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1765,(R (R Z6562 u28 28) u52 52),Z1765,Z1765⟩,(R u57 Z2935 57),(R Z4123 u84 84)⟩⟩,⟨⟨⟨Z141,Z4407,Z141,Z141⟩,⟨Z1053,(R (R Z5410 u90 90) u124 124),Z1053,Z1053⟩,⟨(R u7 Z1987 7),Z7107,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3427⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4789 u76 76) u90 90) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1203 u32 32),(R (R Z5821 u112 112) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2346 u125 125),(R (R Z7752 u28 28) u52 52),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3645⟩,⟨⟨Z620,(R Z5034 u124 124),Z620,Z620⟩,⟨(R u96 Z1580 96),Z6314,(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2658,Z3854⟩,⟨⟨(R u96 Z787 96),(R Z5202 u90 90),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u100 Z1850 100),(R Z6682 u52 52),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u121 Z2961 121),(R (R Z4182 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4260 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z873,(R Z5292 u112 112),Z873,Z873⟩,⟨Z1879,(R (R Z6846 u28 28) u52 52),Z1879,Z1879⟩,(R u126 Z3204 126)⟩,⟨⟨Z268,Z4627,Z268,Z268⟩,⟨(R (R Z1102 u30 30) u54 54),Z5494,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2052 u36 36),Z7293,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3505⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4866 u76 76) u106 106) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z5998,Z1358,Z1358⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3712⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5080 u84 84) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 Z1646 96),(R Z6409 u28 28),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z2767 u125 125),(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4300 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R (R Z5333 u90 90) u112 112),Z917,Z917⟩,⟨Z1923,Z6898,Z1923,Z1923⟩,Z3322⟩,⟨⟨(R u7 Z306 7),Z4679,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1127,Z5561,Z1127,Z1127⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7530 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3547⟩,⟨⟨Z460,Z4926,Z460,Z460⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),Z6074,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,(R u121 Z2551 121),Z3760⟩,⟨⟨Z704,(R (R Z5113 u84 84) u124 124),Z704,Z704⟩,⟨Z1706,Z6498,Z1706,Z1706⟩,(R Z2851 u63 63),(R (R Z4042 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4364 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z973,(R (R Z5378 u90 90) u106 106),Z973,Z973⟩,⟨Z1966,Z7054,Z1966,Z1966⟩,Z3380⟩,⟨⟨(R u71 Z328 71),(R (R Z4751 u76 76) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R Z5748 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2320 u46 46),(R Z7647 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3606⟩,⟨⟨(R u107 Z535 107),Z4971,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1499 u125 125),Z6190,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2612,Z3806⟩,⟨⟨(R u71 Z742 71),(R (R Z5173 u84 84) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1790 u36 36) u43 43),Z6582,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,(R u57 Z2940 57),(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4416 u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1064,Z5423,Z1064,Z1064⟩,⟨(R u7 Z1995 7),(R Z7132 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3443⟩,⟨⟨(R u7 Z344 7),(R (R Z4794 u76 76) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,(R Z5833 u124 124),Z1235,Z1235⟩,⟨(R u126 Z2394 126),(R (R Z7766 u28 28) u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3661⟩,⟨⟨Z629,(R Z5045 u124 124),Z629,Z629⟩,⟨(R u96 Z1584 96),Z6338,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R Z2665 u123 123),Z3861⟩,⟨⟨(R u1 Z814 1),Z5218,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1854 100),Z6713,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u62 (R u57 Z2966 57) 62),Z4199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4274 u90 90) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,(R Z5308 u124 124),Z880,Z880⟩,⟨Z1897,Z6885,Z1897,Z1897⟩,(R u126 Z3208 126)⟩,⟨⟨Z287,(R Z4643 u124 124),Z287,Z287⟩,⟨Z1108,(R Z5504 u124 124),Z1108,Z1108⟩,⟨Z2083,Z7367,Z2083,Z2083⟩,Z3519⟩,⟨⟨(R u65 Z424 65),(R Z4890 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,Z6018,Z1370,Z1370⟩,Z2507,Z3735⟩,⟨⟨Z683,(R (R (R Z5086 u84 84) u90 90) u124 124),Z683,Z683⟩,⟨(R (R u96 Z1656 96) u128 128),Z6418,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,(R u126 Z2803 126),(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4316,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z938,(R (R Z5338 u90 90) u124 124),Z938,Z938⟩,⟨Z1931,Z6932,Z1931,Z1931⟩,Z3335⟩,⟨⟨(R u7 Z315 7),(R Z4688 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R (R Z5570 u112 112) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z7578 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3566⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4937 u90 90),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1470 u30 30),(R Z6094 u52 52),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R Z2582 u52 52) u54 54),Z3775⟩,⟨⟨(R u7 Z713 7),(R Z5144 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1729,Z6514,Z1729,Z1729⟩,(R u127 Z2868 127),(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4383 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5392 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1973,Z7069,Z1973,Z1973⟩,Z3386⟩,⟨⟨(R u71 Z332 71),(R (R Z4762 u76 76) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R (R Z5768 u106 106) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2330,(R Z7691 u28 28),Z2330,Z2330⟩,Z3613⟩,⟨⟨Z548,Z5007,Z548,Z548⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6238,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,Z2640,Z3826⟩,⟨⟨(R u71 Z749 71),(R (R Z5185 u84 84) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 (R u100 Z1796 100) 107),(R Z6622 u52 52),(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,(R u57 Z2944 57),(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4546 u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1073,Z5458,Z1073,Z1073⟩,⟨(R u71 Z2010 71),Z7147,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3452⟩,⟨⟨(R u71 Z364 71),(R Z4805 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1274 121),(R Z5855 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2423 u43 43),Z3671⟩,⟨⟨Z644,(R Z5059 u84 84),Z644,Z644⟩,⟨Z1590,(R Z6362 u28 28),Z1590,Z1590⟩,Z2735,Z3866⟩,⟨⟨(R u65 Z843 65),(R Z5233 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6735,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u126 (R u121 Z2996 121) 126),Z4223⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27085 ok27085)
