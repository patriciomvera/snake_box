import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s37086 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457381) (lf 90117) (lf 90117)) (node (lf 29140078338083) (lf 16643981352) (lf 29140078338083) (lf 29140078338083)) (node (lf 120410282221763) (lf 9150639026026098540640) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438291503) (lf 6493992586751244533782) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1400971) (lf 1026904286984699928) (lf 1400971) (lf 1400971)) (node (lf 11068532859376786243596) (lf 9371972904725949218860) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728659) (lf 134702523744288) (lf 1728659) (lf 1728659)) (node (lf 2023655) (lf 7305658338692754096160) (lf 2023655) (lf 2023655))) (node (node (lf 12013723795) (lf 981894679258415176) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 119858981978166) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853197) (lf 1103500669115629636) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 8781559996377811468324) (lf 3178765) (lf 3178765))) (node (node (lf 10805797005) (lf 109961363914776) (lf 10805797005) (lf 10805797005)) (node (lf 15235342531) (lf 9150639012831959007304) (lf 15235342531) (lf 15235342531)) (node (lf 13134604257418382426180) (lf 101164465651724) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3408183) (lf 1071965575314260038) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 1026915284114751620) (lf 864785690750517292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162629) (lf 1103489670241091596) (lf 59928820162629) (lf 59928820162629)) (node (lf 9372022478413690945710) (lf 7305703369191469744150) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 253963) (lf 327691) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 13690830900) (lf 4228243499) (lf 4228243499)) (node (lf 14966907031) (lf 1103492970386636836) (lf 14966907031) (lf 14966907031)) (node (lf 1007707) (lf 999887084515213344) (lf 1007707) (lf 1007707))) (node (node (lf 1252030385236402194) (lf 15033524320) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 136902151184567) (lf 9371972910223507357750) (lf 136902151184567) (lf 136902151184567)) (node (lf 140202833862863) (lf 1103512765488545886) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162391) (lf 101166210482214) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 9150593950447406153752) (lf 2214846487) (lf 2214846487)) (node (lf 125907840344261) (lf 9150593979034708475980) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007367) (lf 828744804740546580) (lf 15504007367) (lf 15504007367)) (node (lf 3178821) (lf 1071978764487606334) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 8412580083304722071596) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 1103490770289606676) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 891795194960723990) (lf 679987) (lf 679987))) (node (node (lf 1433759) (lf 11543085067) (lf 1433759) (lf 1433759)) (node (lf 35737416572945) (lf 1117012562409111604) (lf 35737416572945) (lf 35737416572945)) (node (lf 16711950553) (lf 1103512761730449446) (lf 16711950553) (lf 16711950553)) (node (lf 140754603131118) (lf 7453232293481722200100) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 2214797333) (lf 1117012562409111563) (lf 2214797333) (lf 2214797333)) (node (lf 69823350956079) (lf 128655746220096) (lf 69823350956079) (lf 69823350956079)) (node (lf 12986944728738600517712) (lf 8781316788803793485836) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178789) (lf 792726998274670634) (lf 3178789) (lf 3178789))) (node (node (lf 1318945) (lf 119852807651368) (lf 1318945) (lf 1318945)) (node (lf 13490512067) (lf 139652607492186) (lf 13490512067) (lf 13490512067)) (node (lf 16711999689) (lf 7305658332095684329492) (lf 16711999689) (lf 16711999689)) (lf 3391821))) (node (node (node (lf 2751602693) (lf 100064618266635) (lf 2751602693) (lf 2751602693)) (node (lf 11611234467) (lf 123156845821996) (lf 11611234467) (lf 11611234467)) (node (lf 16040845519) (lf 1103490770423824406) (lf 16040845519) (lf 16040845519)) (node (lf 958517) (lf 909828290133966874) (lf 958517) (lf 958517))) (node (node (lf 11879456909) (lf 981884780365135883) (lf 11879456909) (lf 11879456909)) (node (lf 3691405347) (lf 8412580088802280210486) (lf 3691405347) (lf 3691405347)) (node (lf 104576584816600607743361050) (lf 134703463465030) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195139) (lf 999900283352629284) (lf 3195139) (lf 3195139))) (node (node (lf 7969822190145161576596) (lf 6715389545532692463640) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 141300197630113) (lf 8633995070778330677320) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214564909216) (lf 828752500785184780) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3375405) (lf 107764488110142) (lf 3375405) (lf 3375405))) (node (node (lf 123708011454617) (lf 13422362664) (lf 123708011454617) (lf 123708011454617)) (node (lf 5973286981) (lf 9150593986731289870426) (lf 5973286981) (lf 5973286981)) (node (lf 131407411765419) (lf 891794095449096212) (lf 131407411765419) (lf 131407411765419)) (lf 3490139)))) (node (node (node (node (lf 155659) (lf 3408231) (lf 155659) (lf 155659)) (node (lf 55528894308389) (lf 1035947767908483112) (lf 55528894308389) (lf 55528894308389)) (node (lf 129207314800843) (lf 9150639028225121796196) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943847) (lf 7969732112650693017622) (lf 16040943847) (lf 16040943847))) (node (node (lf 9887797105876965343236) (lf 1143997877296545816) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318390243469) (lf 12214255668) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564352199) (lf 134700912476192) (lf 14564352199) (lf 14564352199)) (node (lf 1693419988264583256) (lf 7305703374689027883040) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 29138736029715) (lf 1035937874518523976) (lf 29138736029715) (lf 29138736029715)) (node (lf 101717107957911) (lf 128655075131446) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810637) (lf 134703462613062) (lf 1810637) (lf 1810637)) (node (lf 3293453) (lf 8191327236412815376420) (lf 3293453) (lf 3293453))) (node (node (lf 14832328845) (lf 8633977029991542095896) (lf 14832328845) (lf 14832328845)) (node (lf 1613893) (lf 125358016593996) (lf 1613893) (lf 1613893)) (node (lf 13134604257418382180388) (lf 972854491232059404) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3162431) (lf 122058139484240) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (node (lf 56628003282983) (lf 1008900880973856812) (lf 56628003282983) (lf 56628003282983)) (node (lf 100344827939109294114947140) (lf 1103500665357533196) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2105521) (lf 891813891356016662) (lf 2105521) (lf 2105521))) (node (node (lf 9961593105864873607178) (lf 125353386082344) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 7449600047) (lf 1053954470104891444) (lf 7449600047) (lf 7449600047)) (node (lf 999917878626533526) (lf 1103512761596231716) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2105589) (lf 7969885240535582031904) (lf 2105589) (lf 2105589))) (node (node (lf 12282175639) (lf 15435874315) (lf 12282175639) (lf 12282175639)) (node (lf 136352328261814) (lf 109964048269376) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967070879) (lf 6051198665889813790732) (lf 14967070879) (lf 14967070879)) (node (lf 3293463) (lf 891803990382592038) (lf 3293463) (lf 3293463))) (node (node (lf 4228112411) (lf 900814488306286632) (lf 4228112411) (lf 4228112411)) (node (lf 918844288368394372) (lf 9150611993433217990732) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577781959) (lf 7305604288900155785236) (lf 16577781959) (lf 16577781959)) (node (lf 3162439) (lf 909834882237677636) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 8412616112101741101100) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449747535) (lf 81372115501076) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 972859988790345750) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 109960223064116) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681310224) (lf 1117015860944044084) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16711884953) (lf 134701583564842) (lf 16711884953) (lf 16711884953)) (node (lf 17249067257) (lf 8781397866791225835556) (lf 17249067257) (lf 17249067257))) (node (node (lf 88520954929301) (lf 1117015861950873696) (lf 88520954929301) (lf 88520954929301)) (node (lf 11732417495893667069982) (lf 8486484164185122619456) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12986944727638820388896) (lf 675616915288408076) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227943) (lf 882806693846089776) (lf 3227943) (lf 3227943))) (node (node (lf 10625756967207516225552) (lf 139646432870440) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15503777987) (lf 136354475212896) (lf 15503777987) (lf 15503777987)) (node (lf 2040009) (lf 7305703368091958116372) (lf 2040009) (lf 2040009)) (lf 3211601))) (node (node (node (lf 4899282969) (lf 83565568262155) (lf 4899282969) (lf 4899282969)) (node (lf 15772016811) (lf 136350985551916) (lf 15772016811) (lf 15772016811)) (node (lf 53331750395977) (lf 1103503964563554326) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523817079) (lf 7305793443383040573466) (lf 8523817079) (lf 8523817079))) (node (node (lf 1543675923) (lf 1144014369366392843) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 109963377180726) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066955) (lf 134705074077790) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 90165322694692) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 9150359763266782461976) (lf 1269787) (lf 1269787)) (node (lf 1153027619828400288) (lf 125357748158536) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7181492323) (lf 738667310071709708) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 118759604551742) (lf 3522861) (lf 3522861))) (node (node (lf 2885984291) (lf 1144024264971190312) (lf 2885984291) (lf 2885984291)) (node (lf 13490512069) (lf 9150612001129799385178) (lf 13490512069) (lf 13490512069)) (node (lf 130857655943338) (lf 909808493958610964) (lf 130857655943338) (lf 130857655943338)) (lf 3277151)))) (node (node (node (node (lf 548883) (lf 3359083) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 1053965465221333032) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8634058124478226456714) (lf 134703328747588) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 17114718439) (lf 747680005676646422) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552868493) (lf 3489988619) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119165653132) (lf 1026926274868150324) (lf 95119165653132) (lf 95119165653132)) (node (lf 14967054487) (lf 1103473179177041956) (lf 14967054487) (lf 14967054487)) (node (lf 16712130777) (lf 909828290536620064) (lf 16712130777) (lf 16712130777))) (node (node (lf 10268876933) (lf 1144024265575612488) (lf 10268876933) (lf 10268876933)) (node (lf 100617327796375) (lf 8412697182392592056374) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701855) (lf 134703731048522) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244303) (lf 828759099599880230) (lf 3244303) (lf 3244303))) (node (node (lf 14832279693) (lf 119856968712216) (lf 14832279693) (lf 14832279693)) (node (lf 42336097181701) (lf 139651667968076) (lf 42336097181701) (lf 42336097181701)) (node (lf 1099004218327990436) (lf 7969885229540465754124) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3309887) (lf 1071978769453793374) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 1144008871808237612) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849541) (lf 1103469879568367636) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007735) (lf 999900282413105174) (lf 1007735) (lf 1007735))) (node (node (lf 1433745) (lf 128652189450280) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 15301640244) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568218308758) (lf 101166210834470) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2089087) (lf 999887084515360800) (lf 2089087) (lf 2089087))) (node (node (lf 6715326495144419672198) (lf 15704612970) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136352328261784) (lf 8043699256020504772672) (lf 136352328261784) (lf 136352328261784)) (node (lf 1843297) (lf 828743704692031500) (lf 1843297) (lf 1843297)) (node (lf 3244315) (lf 882796791798988838) (lf 3244315) (lf 3244315))) (node (node (lf 6375858207) (lf 1008900880973791272) (lf 6375858207) (lf 6375858207)) (node (lf 1026932878649892996) (lf 9371981929517390020684) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 135805726941351) (lf 7305631310497920057364) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293511) (lf 972886377069412422) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 3288670245) (lf 8043699245025388494892) (lf 3288670245) (lf 3288670245)) (node (lf 6375989319) (lf 1103469879702585366) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 7453205266386399789082) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 119856096297012) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 1117018059967332404) (lf 106114751766673) (lf 106114751766673)) (node (lf 52233044189267) (lf 1103489672657010736) (lf 52233044189267) (lf 52233044189267)) (node (lf 2105593) (lf 792723699739787300) (lf 2105593) (lf 2105593))) (node (node (lf 119307817394327) (lf 774702701744554008) (lf 119307817394327) (lf 119307817394327)) (node (lf 1581121) (lf 9150593972437638709312) (lf 1581121) (lf 1581121)) (node (lf 123710025179297) (lf 7453178237092054122508) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457321) (lf 891809487940730928) (lf 3457321) (lf 3457321))) (node (node (lf 15100813471) (lf 1008906378532012072) (lf 15100813471) (lf 15100813471)) (node (lf 44535120453701) (lf 136354743648356) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 101165002522644) (lf 61030076604459) (lf 61030076604459)) (lf 3342673))) (node (node (node (lf 1188989886728962064) (lf 900803497418096664) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 26941055131685) (lf 8486484153190006341676) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502292496) (lf 1103475377529241626) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523800631) (lf 738678303980027936) (lf 8523800631) (lf 8523800631))) (node (node (lf 3422740499) (lf 12886040640) (lf 3422740499) (lf 3422740499)) (node (lf 1387172460461703204) (lf 8633977046484216512566) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 999920078253867162) (lf 134703730999358) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3547567) (lf 7305793448880598712356) (lf 3547567) (lf 3547567))) (node (node (lf 10671579283) (lf 7379517368183718068248) (lf 10671579283) (lf 10671579283)) (node (lf 5570601027) (lf 139651399532616) (lf 5570601027) (lf 5570601027)) (node (lf 15369789603) (lf 7305658327697637818380) (lf 15369789603) (lf 15369789603)) (node (lf 3309873) (lf 107764488208452) (lf 3309873) (lf 3309873))) (node (node (lf 12013838499) (lf 1053954470104891432) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 9371999951612480929882) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 8191327227616722354196) (lf 7315742797) (lf 7315742797)) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3162479) (lf 1138821) (lf 1138821)) (node (lf 94569074278532) (lf 1144039658134208552) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 1103472078054785036) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773485287) (lf 8781397859094644441110) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 13758734477) (lf 105562176487464) (lf 13758734477) (lf 13758734477)) (node (lf 3288719399) (lf 981894675969933364) (lf 3288719399) (lf 3288719399)) (node (lf 14967005383) (lf 101166076616740) (lf 14967005383) (lf 14967005383)) (node (lf 16711884985) (lf 1071957877122252832) (lf 16711884985) (lf 16711884985))) (node (node (lf 30238650343447) (lf 14630838362) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 8634085132875273601078) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321435) (lf 134705073340496) (lf 15101321435) (lf 15101321435)) (node (lf 3178773) (lf 101166210334758) (lf 3178773) (lf 3178773))) (node (node (lf 120956615032972) (lf 128653061865496) (lf 120956615032972) (lf 120956615032972)) (node (lf 11953940559313576148996) (lf 9150566957436944203852) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61029808136231) (lf 8191327223218675843084) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408193) (lf 999907975236206654) (lf 3408193) (lf 3408193)))) (node (node (node (lf 106501) (lf 3473785) (lf 106501) (lf 106501)) (node (lf 10847144912193109418018) (lf 8412535047308448284716) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 112713499443340) (lf 1103478675661520916) (lf 112713499443340) (lf 112713499443340)) (node (lf 1007715) (lf 972859988790198294) (lf 1007715) (lf 1007715))) (node (node (lf 1695883) (lf 139646432772107) (lf 1695883) (lf 1695883)) (node (lf 26941189365801) (lf 17046683700) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526963769369) (lf 1103492970520854566) (lf 66526963769369) (lf 66526963769369)) (node (lf 14093884496544902398014) (lf 828753601907441700) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 48929945346069) (lf 17046683659) (lf 48929945346069) (lf 48929945346069)) (node (lf 1392794) (lf 119859653066816) (lf 1392794) (lf 1392794)) (node (lf 53332690018337) (lf 7453151215494289850380) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211553) (lf 972868784883367974) (lf 3211553) (lf 3211553))) (node (node (lf 10671579287) (lf 1144008871808172072) (lf 10671579287) (lf 10671579287)) (node (lf 1468216364308684866) (lf 125358956118106) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 16711999717) (lf 7453223277486374420500) (lf 16711999717) (lf 16711999717)) (lf 3195211))) (node (node (node (lf 882795696851353733) (lf 3506559) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 90068884478223274941366282) (lf 8633995055385167888428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 1103478675795738646) (lf 14966972619) (lf 14966972619)) (node (lf 1108019663920054450) (lf 828759098794573850) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3288604689) (lf 139646432870411) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 1144042956669141044) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 50033349713947) (lf 1103500667773452336) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105537) (lf 891813892295540772) (lf 2105537) (lf 2105537))) (node (node (lf 119309428007061) (lf 981868287690604568) (lf 119309428007061) (lf 119309428007061)) (node (lf 175926222913568) (lf 112163608428616) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214564942040) (lf 7453205258689818394636) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244331) (lf 7969885249331675054128) (lf 3244331) (lf 3244331))) (node (node (lf 12953329809) (lf 12885426216) (lf 12953329809) (lf 12953329809)) (node (lf 5436416071) (lf 139653412798566) (lf 5436416071) (lf 5436416071)) (node (lf 109412288167125515646877738) (lf 81369229672468) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3359067))) (node (node (node (lf 352267) (lf 10200743947) (lf 352267) (lf 352267)) (node (lf 59926672416805) (lf 8634085127377715462188) (lf 59926672416805) (lf 59926672416805)) (node (lf 6107586627) (lf 1103472079396962336) (lf 6107586627) (lf 6107586627)) (node (lf 16712130743) (lf 7969732118148251156512) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 13422878792) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 8412634131997808754742) (lf 1499191) (lf 1499191)) (node (lf 6510321755) (lf 134706147213374) (lf 6510321755) (lf 6510321755)) (node (lf 3227913) (lf 891802891542118436) (lf 3227913) (lf 3227913))) (node (node (lf 14698111123) (lf 7379562404179991855128) (lf 14698111123) (lf 14698111123)) (node (lf 14161584323) (lf 9150566955237920948296) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 101164465504268) (lf 15772442787) (lf 15772442787)) (node (lf 3473717) (lf 909835988728627270) (lf 3473717) (lf 3473717))) (node (node (lf 15235080355) (lf 15033172008) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 9150612004428334268512) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315497005) (lf 7305631311597431685142) (lf 7315497005) (lf 7315497005)) (lf 3539297))))) (node (node (node (node (node (lf 155653) (lf 3506533) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 17046683688) (lf 55528894275619) (lf 55528894275619)) (node (lf 129206375243971) (lf 9371999954911015813216) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503516619794991923246) (lf 738672806421889046) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1663115) (lf 1035911486239457304) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 9150638997438796218412) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 134700912328736) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 747685504442744864) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 1008916276754251848) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 123157516910646) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810651) (lf 1103503967650562116) (lf 1810651) (lf 1810651)) (node (lf 3195149) (lf 972867685371740196) (lf 3195149) (lf 3195149))) (node (node (lf 14832378011) (lf 8043681219631762702360) (lf 14832378011) (lf 14832378011)) (node (lf 14161633475) (lf 9371999941716876279880) (lf 14161633475) (lf 14161633475)) (node (lf 13134604257418382426148) (lf 972878683977744396) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3424567) (lf 111063023091786) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204359) (lf 3309935) (lf 1204359) (lf 1204359)) (node (lf 125355869642884) (lf 918828887084269612) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388872717) (lf 1103490769752735756) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105583) (lf 792716003158392854) (lf 2105583) (lf 2105583))) (node (node (lf 385055) (lf 119852807553035) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 981896874993221684) (lf 7449468971) (lf 7449468971)) (node (lf 16577716375) (lf 134701180911652) (lf 16577716375) (lf 16577716375)) (node (lf 1007725) (lf 7305793446681575456800) (lf 1007725) (lf 1007725))) (node (node (lf 100615582834835) (lf 15301927012) (lf 100615582834835) (lf 100615582834835)) (node (lf 136901614297241) (lf 9150620988537844842550) (lf 136901614297241) (lf 136901614297241)) (node (lf 140202833862815) (lf 5534689831825006821388) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211543) (lf 972878685722574886) (lf 3211543) (lf 3211543))) (node (node (lf 4228128799) (lf 94561490010152) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342661) (lf 9371954907919625748556) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007335) (lf 7305586274501646270484) (lf 15504007335) (lf 15504007335)) (node (lf 3195205) (lf 891820483728162884) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 7527172396562072010796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 1103492969312894996) (lf 5436465227) (lf 5436465227)) (node (lf 111830139851395718072385586) (lf 7969885235038023893014) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695903) (lf 981879282806915083) (lf 1695903) (lf 1695903)) (node (lf 91880723694654925561987088) (lf 1144034160575987764) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101272217) (lf 134702523826218) (lf 15101272217) (lf 15101272217)) (node (lf 140754603131102) (lf 747687703466000420) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 48930482233365) (lf 1144034160575987723) (lf 48930482233365) (lf 48930482233365)) (node (lf 69823350956063) (lf 136352327729216) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517664) (lf 675616914080448524) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195173) (lf 972878685991010346) (lf 3195173) (lf 3195173))) (node (node (lf 53330676293657) (lf 123151745187880) (lf 53330676293657) (lf 53330676293657)) (node (lf 13893181639) (lf 125359358771296) (lf 13893181639) (lf 13893181639)) (node (lf 2040037) (lf 747678907372978196) (lf 2040037) (lf 2040037)) (lf 3457357))) (node (node (node (lf 4899151877) (lf 1105931) (lf 4899151877) (lf 4899151877)) (node (lf 129204227498147) (lf 125355869110316) (lf 129204227498147) (lf 129204227498147)) (node (lf 1071978770998051014) (lf 1103492969447112726) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2040053) (lf 101165405175834) (lf 2040053) (lf 2040053))) (node (node (lf 11879587985) (lf 1008906381149601846) (lf 11879587985) (lf 11879587985)) (node (lf 3691405331) (lf 8486367065097252634678) (lf 3691405331) (lf 3691405331)) (node (lf 104576584825607806998102042) (lf 134703731900490) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3252619) (lf 1071957877390688292) (lf 3252619) (lf 3252619))) (node (node (lf 972878684850667668) (lf 7379472332187444281368) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 140750441873584) (lf 9150503904843137646664) (lf 140750441873584) (lf 140750441873584)) (node (lf 1153045214430691488) (lf 738667308863750156) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3391789) (lf 108863999754302) (lf 3391789) (lf 3391789))) (node (node (lf 8265006124671624741008) (lf 1008916274136809512) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5973352521) (lf 9371954915616207143002) (lf 5973352521) (lf 5973352521)) (node (lf 129207851638955) (lf 7969885233938512265236) (lf 129207851638955) (lf 129207851638955)) (lf 3162463)))) (node (node (node (node (lf 286731) (lf 3424615) (lf 286731) (lf 286731)) (node (lf 55528088969221) (lf 1117012562409111592) (lf 55528088969221) (lf 55528088969221)) (node (lf 129207314768067) (lf 9371999957110039068772) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114718443) (lf 8781388851895389683734) (lf 17114718443) (lf 17114718443))) (node (node (lf 81000834017446539126980612) (lf 94560953106443) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768634470564) (lf 1026920777309929524) (lf 96768634470564) (lf 96768634470564)) (node (lf 14564352151) (lf 1103500666699710496) (lf 14564352151) (lf 14564352151)) (node (lf 206716307161204) (lf 792721500716531744) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1243006692703223812) (lf 1053952273028038728) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 101717107859607) (lf 136351656640566) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 1103500669249847366) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 8781623046772594769956) (lf 3326221) (lf 3326221))) (node (node (lf 10805747853) (lf 9150485864056349065240) (lf 10805747853) (lf 10805747853)) (node (lf 42336097181763) (lf 126457528238156) (lf 42336097181763) (lf 42336097181763)) (node (lf 15369789637) (lf 7305793435686459179020) (lf 15369789637) (lf 15369789637)) (node (lf 3211583) (lf 130854232637520) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1335435) (lf 3391859) (lf 1335435) (lf 1335435)) (node (lf 56628540153895) (lf 1026915279751774252) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344237589254090412032012) (lf 1103503963892465676) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17181819056) (lf 909828289865531414) (lf 17181819056) (lf 17181819056))) (node (node (lf 1187979) (lf 125351036780555) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 1144026463994478644) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568621060246) (lf 1103478676869480486) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2105565) (lf 8191246169420499304480) (lf 2105565) (lf 2105565))) (node (node (lf 100615985488019) (lf 15436177510) (lf 100615985488019) (lf 100615985488019)) (node (lf 1116998273120780440) (lf 8043681241621995257920) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 17114587343) (lf 6124985642184786214924) (lf 17114587343) (lf 17114587343)) (node (lf 3326231) (lf 972868784883220518) (lf 3326231) (lf 3326231))) (node (node (lf 6375596059) (lf 918828887084204072) (lf 6375596059) (lf 6375596059)) (node (lf 8412634141899923931268) (lf 9371972922318135263308) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 6051252713483388846100) (lf 16577781927) (lf 16577781927)) (node (lf 3211591) (lf 972885277557784644) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630814725) (lf 3473789) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 8633977040986658373676) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 1103500665894404116) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 999881586957221910) (lf 2007219) (lf 2007219))) (node (node (lf 139277) (lf 1105972) (lf 139277) (lf 139277)) (node (lf 106114751783085) (lf 1144037459110920244) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709622395033) (lf 1103500667370799146) (lf 123709622395033) (lf 123709622395033)) (node (lf 2105599) (lf 7969759141945038684196) (lf 2105599) (lf 2105599))) (node (node (lf 101715094462613) (lf 1053967664244621323) (lf 101715094462613) (lf 101715094462613)) (node (lf 11732696719620923834398) (lf 8634058116775067467840) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025212121) (lf 8781325796003048243212) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260711) (lf 101166881570864) (lf 3260711) (lf 3260711))) (node (node (lf 87046201075363972919787536) (lf 864791188308672552) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15503843527) (lf 139653010145376) (lf 15503843527) (lf 15503843527)) (node (lf 136354878750920) (lf 792714903646765076) (lf 136354878750920) (lf 136354878750920)) (lf 3244369))) (node (node (node (lf 1188972293469110276) (lf 83571943833624) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 15771984035) (lf 139649520484396) (lf 15771984035) (lf 15771984035)) (node (lf 53331750363153) (lf 1103512760656707606) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147495) (lf 7969885237237047148570) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 900825487650652224) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 8043681236124437119030) (lf 1466531) (lf 1466531)) (node (lf 122610245001371) (lf 134706147819630) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326211) (lf 972867685371592740) (lf 3326211) (lf 3326211))) (node (node (lf 1270031589404983306) (lf 900803493190074392) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1597507) (lf 126457259802696) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 8191093036038052151308) (lf 15504023779) (lf 15504023779)) (node (lf 3178801) (lf 122058139484222) (lf 3178801) (lf 3178801))) (node (node (lf 2886000675) (lf 13690830888) (lf 2886000675) (lf 2886000675)) (node (lf 14564270279) (lf 9371972930014716657754) (lf 14564270279) (lf 14564270279)) (node (lf 129207784521898) (lf 972858889278717972) (lf 129207784521898) (lf 129207784521898)) (lf 3318163)))) (node (node (node (node (lf 548899) (lf 3391851) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 1117015860944044072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634058123378647646346) (lf 1103463281961631756) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911023) (lf 7305658333195195957270) (lf 16040911023) (lf 16040911023))) (node (node (lf 11610988677) (lf 9328558120) (lf 11610988677) (lf 11610988677)) (node (lf 96768634421388) (lf 1035933474257109044) (lf 96768634421388) (lf 96768634421388)) (node (lf 16577667271) (lf 1103475378200330276) (lf 16577667271) (lf 16577667271)) (node (lf 16712130745) (lf 101165807829024) (lf 16712130745) (lf 16712130745))) (node (node (lf 83572884127876) (lf 13690830859) (lf 83572884127876) (lf 83572884127876)) (node (lf 828762948696850582) (lf 9371927874227233570870) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 69825364451359) (lf 1103500669518282826) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260687) (lf 7305703377987562766374) (lf 3260687) (lf 3260687))) (node (node (lf 87971266199692) (lf 123155503644696) (lf 87971266199692) (lf 87971266199692)) (node (lf 55530236715013) (lf 8265123241897275113548) (lf 55530236715013) (lf 55530236715013)) (node (lf 1892455) (lf 909804095912099852) (lf 1892455) (lf 1892455)) (node (lf 3326271) (lf 891820483057057854) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 10846928735012546469922) (lf 7527091331768779194412) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 112713566560397) (lf 1103472078591655956) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 1071957876451164182) (lf 974947) (lf 974947))) (node (node (lf 1695889) (lf 136348502523944) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 15435874356) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 134701314981926) (lf 1777753) (lf 1777753)) (node (lf 69826438225983) (lf 1071944679627030560) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1253401) (lf 16644104312) (lf 1253401) (lf 1253401)) (node (lf 12013887643) (lf 8265060184905422045248) (lf 12013887643) (lf 12013887643)) (node (lf 53332690051161) (lf 666609714825691148) (lf 53332690051161) (lf 53332690051161)) (node (lf 3277083) (lf 7453376409769309945894) (lf 3277083) (lf 3277083))) (node (node (lf 10805829787) (lf 1026915279751708712) (lf 10805829787) (lf 10805829787)) (node (lf 1630279) (lf 9150639015030982262860) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 7969714097152671875092) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342663) (lf 1071965570347958342) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 1333091880732508196) (lf 8265060173910305767468) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7449731143) (lf 1103472078725873686) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 7453223280784909303834) (lf 1859795) (lf 1859795))) (node (node (lf 270353) (lf 125353386082356) (lf 270353) (lf 270353)) (node (lf 12953460909) (lf 1144039658134208564) (lf 12953460909) (lf 12953460909)) (node (lf 52233044189259) (lf 1103490772168654896) (lf 52233044189259) (lf 52233044189259)) (node (lf 17249018081) (lf 7969786163542802956324) (lf 17249018081) (lf 17249018081))) (node (node (lf 119309428007063) (lf 83566373699608) (lf 119309428007063) (lf 119309428007063)) (node (lf 35738356162593) (lf 8486529200181396406336) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345490593) (lf 6051252709085342334988) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522857) (lf 7305793455477668479024) (lf 3522857) (lf 3522857))) (node (node (lf 10805780625) (lf 1026920777309929512) (lf 10805780625) (lf 10805780625)) (node (lf 48933166964805) (lf 139653278580836) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288176133265261609034) (lf 972878684514615316) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3277139))) (node (node (node (lf 1138699) (lf 918817895927611416) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 8634058105779951190060) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502259728) (lf 134702523695130) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986798647) (lf 7305649331493499338784) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570224147) (lf 981890277923356683) (lf 5570224147) (lf 5570224147)) (node (lf 1387172460461703188) (lf 9150485880549023481910) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 999920078253801626) (lf 16442327102) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3383707) (lf 7969876235535350530084) (lf 3383707) (lf 3383707))) (node (node (lf 1302683) (lf 7527091320773662916632) (lf 1302683) (lf 1302683)) (node (lf 5033746499) (lf 8265123239698251857992) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 747674509326467084) (lf 15772475619) (lf 15772475619)) (node (lf 3375413) (lf 972885284000301124) (lf 3375413) (lf 3375413))) (node (node (lf 15235063971) (lf 1117004865827602472) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 9372063002007264231514) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742765) (lf 7305604289999667413014) (lf 7315742765) (lf 7315742765)) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (node (lf 125355869642914) (lf 1117019159478976552) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928820162635) (lf 1103473177566429196) (lf 59928820162635) (lf 59928820162635)) (node (lf 131407411994799) (lf 765694405394120726) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7527046280383705464964) (lf 109960223064104) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 1026930672914726964) (lf 4228259887) (lf 4228259887)) (node (lf 14967005335) (lf 134701180764196) (lf 14967005335) (lf 14967005335)) (node (lf 9445854497302812229816) (lf 891800691847708704) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10256632915856673923090) (lf 14630469643) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1107986675685179542) (lf 9150593966940080570422) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 140202833862875) (lf 134706147213392) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195157) (lf 882806693175001126) (lf 3195157) (lf 3195157))) (node (node (lf 120957017686156) (lf 136349643374616) (lf 120957017686156) (lf 120957017686156)) (node (lf 112713432342723) (lf 9371927886321861476428) (lf 112713432342723) (lf 112713432342723)) (node (lf 65427854647335) (lf 8781623033578455236620) (lf 65427854647335) (lf 65427854647335)) (node (lf 3440961) (lf 118753162035262) (lf 3440961) (lf 3440961)))) (node (node (node (lf 172037) (lf 3506553) (lf 172037) (lf 172037)) (node (lf 100617059360931) (lf 105564659515436) (lf 100617059360931) (lf 100617059360931)) (node (lf 120960038027404) (lf 134702523645972) (lf 120960038027404) (lf 120960038027404)) (node (lf 1007667) (lf 7305793441184017317910) (lf 1007667) (lf 1007667))) (node (node (lf 1302663) (lf 94567060111404) (lf 1302663) (lf 1302663)) (node (lf 35737416622125) (lf 1026940568519524404) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426767385) (lf 134701315129382) (lf 66526426767385) (lf 66526426767385)) (node (lf 14093884496544365527102) (lf 747687702258040868) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2214797335) (lf 1008926169741606923) (lf 2214797335) (lf 2214797335)) (node (lf 11946770586) (lf 123158187999296) (lf 11946770586) (lf 11946770586)) (node (lf 53332689952801) (lf 666609716033650700) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244321) (lf 999890383050244134) (lf 3244321) (lf 3244321))) (node (node (lf 14966579355) (lf 100059182432296) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106405347394) (lf 126458467762266) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 15504023753) (lf 738671708118220820) (lf 15504023753) (lf 15504023753)) (lf 3244363))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (node (lf 10994736874783114616842) (lf 9150503889449974857772) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 16040714443) (lf 134702523662358) (lf 16040714443) (lf 16040714443)) (node (lf 2007157) (lf 7453277323980437848090) (lf 2007157) (lf 2007157))) (node (node (lf 5436088337) (lf 900819990092513334) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 105565330604086) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961290) (lf 1103503966308384816) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17248821441) (lf 909828290805055524) (lf 17248821441) (lf 17248821441))) (node (node (lf 119309428072601) (lf 1026904284635398168) (lf 119309428072601) (lf 119309428072601)) (node (lf 106115288670369) (lf 8043699260418551283784) (lf 106115288670369) (lf 106115288670369)) (node (lf 1013431976714764448) (lf 720652911562194956) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260715) (lf 972874282441506864) (lf 3260715) (lf 3260715))) (node (node (lf 15100813457) (lf 981890277923356712) (lf 15100813457) (lf 15100813457)) (node (lf 5973286983) (lf 136355146301546) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176132714901618730) (lf 7305793440084505690132) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3391835))) (node (node (node (lf 614411) (lf 981868290710913048) (lf 614411) (lf 614411)) (node (lf 11068262641749675245580) (lf 9150593961442522431532) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1522266157645053970) (lf 1103473178908606496) (lf 1522266157645053970) (lf 1522266157645053970)) (node (lf 17114783975) (lf 8191093047033168429088) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013707411) (lf 13422362635) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 8633995060882726027318) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869901) (lf 1103490773510832196) (lf 6241869901) (lf 6241869901)) (node (lf 3260681) (lf 7969885242734605287460) (lf 3260681) (lf 3260681))) (node (node (lf 1794203) (lf 105563317338136) (lf 1794203) (lf 1794203)) (node (lf 15235326147) (lf 8634085142770878251080) (lf 15235326147) (lf 15235326147)) (node (lf 8634112179769926238370) (lf 882806691430170636) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506485) (lf 108863999836230) (lf 3506485) (lf 3506485))) (node (node (lf 15235113123) (lf 15301640232) (lf 15235113123) (lf 15235113123)) (node (lf 113813212455107) (lf 9371972933313251541088) (lf 113813212455107) (lf 113813212455107)) (node (lf 1957999) (lf 720658409120333846) (lf 1957999) (lf 1957999)) (lf 3375461))))) (node (node (node (node (node (lf 286725) (lf 3539301) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 1008926169741606952) (lf 29140078370853) (lf 29140078370853)) (node (lf 129207314784459) (lf 9372063005305799114848) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503584176538449985582) (lf 7305649325995941199894) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1155085) (lf 1053925882802143243) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 9371999926323713490988) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 1103489671583268896) (lf 14698569875) (lf 14698569875)) (node (lf 2023607) (lf 7969741125347505913888) (lf 2023607) (lf 2023607))) (node (node (lf 7748434236364146507923) (lf 1008916274136809483) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503480342) (lf 125356540198966) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101305037) (lf 1103512763743715396) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 999889283538616356) (lf 3244301) (lf 3244301))) (node (node (lf 10403094669) (lf 8265042148516679974936) (lf 10403094669) (lf 10403094669)) (node (lf 15235375299) (lf 119860458373196) (lf 15235375299) (lf 15235375299)) (node (lf 13134604253569890156580) (lf 999900281742016524) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473719) (lf 972888582535184458) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 11543150636) (lf 1368103) (lf 1368103)) (node (lf 51132727140365) (lf 1103492968776024076) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958065) (lf 7969786155846221561878) (lf 1958065) (lf 1958065))) (node (node (lf 647199) (lf 119856096297000) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 1026932871938015284) (lf 4228243495) (lf 4228243495)) (node (lf 16577519767) (lf 1103500666968145956) (lf 16577519767) (lf 16577519767)) (node (lf 893021) (lf 882793493264105504) (lf 893021) (lf 893021))) (node (node (lf 10268893331) (lf 15301640203) (lf 10268893331) (lf 10268893331)) (node (lf 136902151184537) (lf 9371981917422762115126) (lf 136902151184537) (lf 136902151184537)) (node (lf 14967070927) (lf 5682263784414951669772) (lf 14967070927) (lf 14967070927)) (node (lf 3227927) (lf 999900283486847014) (lf 3227927) (lf 3227927))) (node (node (lf 6375612447) (lf 819749693805658152) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311429) (lf 8486529206778466173004) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 675621313334919188) (lf 16040911047) (lf 16040911047)) (node (lf 3227973) (lf 7969885260326791331908) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981061849222) (lf 109962706092076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465223) (lf 81371712847892) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 8191246163922941165590) (lf 2023669) (lf 2023669))) (node (node (lf 1695919) (lf 1026915282100977708) (lf 1695919) (lf 1695919)) (node (lf 11215841098488869093392) (lf 1026943867054456884) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711885001) (lf 1103489672254357546) (lf 16711885001) (lf 16711885001)) (node (lf 140754603065566) (lf 7969741127546529169444) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 5972893717) (lf 1053965465221333003) (lf 5972893717) (lf 5972893717)) (node (lf 69823216672815) (lf 139650862661696) (lf 69823216672815) (lf 69823216672815)) (node (lf 12986944728738600452128) (lf 7305586270103599759372) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162407) (lf 891806190077001770) (lf 3162407) (lf 3162407))) (node (node (lf 10625612834976808763408) (lf 125351036878888) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15503794375) (lf 126458870415456) (lf 15503794375) (lf 15503794375)) (node (lf 1876169) (lf 7969741118750436147220) (lf 1876169) (lf 1876169)) (lf 3490125))) (node (node (node (lf 4899151889) (lf 123154362793995) (lf 4899151889) (lf 4899151889)) (node (lf 15772000427) (lf 126455380754476) (lf 15772000427) (lf 15772000427)) (node (lf 44535523156041) (lf 134700241387542) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007269) (lf 972878684917268506) (lf 2007269) (lf 2007269))) (node (node (lf 96767761850508) (lf 1026920777309929483) (lf 96767761850508) (lf 96767761850508)) (node (lf 1499315) (lf 8633941017687197483062) (lf 1499315) (lf 1499315)) (node (lf 122610379350219) (lf 16443179088) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260675) (lf 891802890870964260) (lf 3260675) (lf 3260675))) (node (node (lf 972878685320454294) (lf 94568200896536) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 140750441873568) (lf 119860189937736) (lf 140750441873568) (lf 140750441873568)) (node (lf 6913040483) (lf 7305649320498383061004) (lf 6913040483) (lf 6913040483)) (node (lf 3440941) (lf 111063023042622) (lf 3440941) (lf 3440941))) (node (node (lf 1335331) (lf 1026930672914726952) (lf 1335331) (lf 1335331)) (node (lf 12101460473106039095364) (lf 8486529214475047567450) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 130857656139978) (lf 8191246162823429537812) (lf 130857656139978) (lf 130857656139978)) (lf 3211615)))) (node (node (node (node (lf 548875) (lf 3457383) (lf 548875) (lf 548875)) (node (lf 29140078338053) (lf 1026943867054456872) (lf 29140078338053) (lf 29140078338053)) (node (lf 8043708269824413548682) (lf 9372063010803357253738) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943823) (lf 6494001593950499291158) (lf 16040943823) (lf 16040943823))) (node (node (lf 11611021453) (lf 94567328481320) (lf 11611021453) (lf 11611021453)) (node (lf 792728653582860428) (lf 12885426228) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14967054535) (lf 1103503965234642976) (lf 14967054535) (lf 14967054535)) (node (lf 1693419988264583256) (lf 882806692772347936) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1243022086067363844) (lf 1053952273296474184) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 135802102669479) (lf 139650191573046) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690034767) (lf 1103503967784779846) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162383) (lf 8781650068370359042084) (lf 3162383) (lf 3162383))) (node (node (lf 14832378005) (lf 9371846792941266337816) (lf 14832378005) (lf 14832378005)) (node (lf 55530505150531) (lf 128656551526476) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789605) (lf 7453367388276404027404) (lf 15369789605) (lf 15369789605)) (node (lf 3244351) (lf 999917876880851032) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 56628003266595) (lf 1053936877918650412) (lf 56628003266595) (lf 56628003266595)) (node (lf 100344827939109294114947084) (lf 1103512759985618956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 958563) (lf 101165136740374) (lf 958563) (lf 958563))) (node (node (lf 1187975) (lf 125353654517800) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 14630469684) (lf 11879702695) (lf 11879702695)) (node (lf 1108004269683425430) (lf 101166210785318) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2007261) (lf 8781541979780278698016) (lf 2007261) (lf 2007261))) (node (node (lf 12282159251) (lf 15704580202) (lf 12282159251) (lf 12282159251)) (node (lf 136351858475160) (lf 8486403099391829803072) (lf 136351858475160) (lf 136351858475160)) (node (lf 17114587295) (lf 6272559594774731063308) (lf 17114587295) (lf 17114587295)) (node (lf 3162395) (lf 999890383050096678) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 11543085096) (lf 4228112407) (lf 4228112407)) (node (lf 1026930679425286276) (lf 8634112166567665778764) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 828750302298767380) (lf 15503777959) (lf 15503777959)) (node (lf 3227975) (lf 999906875724660804) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 10000375941) (lf 10000375941)) (node (lf 2751782949) (lf 9371846803936382615596) (lf 2751782949) (lf 2751782949)) (node (lf 6375989323) (lf 1103503964429336596) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 1071939182068891670) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 425995) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 1035953265466703924) (lf 11879702701) (lf 11879702701)) (node (lf 1117015867454455960) (lf 134702523875376) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 17249067233) (lf 828759099465662500) (lf 17249067233) (lf 17249067233))) (node (node (lf 119307280507029) (lf 1144039658134208523) (lf 119307280507029) (lf 119307280507029)) (node (lf 96114251527134608588390430) (lf 8486511185782886891584) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025212065) (lf 6272586616372495335436) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309863) (lf 972878686393663536) (lf 3309863) (lf 3309863))) (node (node (lf 10805829785) (lf 12214255656) (lf 10805829785) (lf 10805829785)) (node (lf 8486430125394151096454) (lf 126459138850916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 882806691967041556) (lf 1925227) (lf 1925227)) (lf 3260753))) (node (node (node (lf 1188989885655154692) (lf 819738704125280280) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 8633859947400709554314) (lf 8265123224305089069100) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 101553310987325458780586000) (lf 1103469879971020826) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147447) (lf 6125057710773940551712) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570207763) (lf 12886007872) (lf 5570207763) (lf 5570207763)) (node (lf 1466515) (lf 8265042165009354391606) (lf 1466515) (lf 1466515)) (node (lf 120410684874907) (lf 134703328297022) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 999889283538468900) (lf 3350935) (lf 3350935))) (node (node (lf 1270064574753816586) (lf 10200973336) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4765294659) (lf 128656283091016) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 8781388846397831544844) (lf 15772459235) (lf 15772459235)) (node (lf 3211569) (lf 891820490707484740) (lf 3211569) (lf 3211569))) (node (node (lf 11208532131) (lf 981896874993221672) (lf 11208532131) (lf 11208532131)) (node (lf 14564270277) (lf 9150621008329054142554) (lf 14564270277) (lf 14564270277)) (node (lf 1071985919098699946) (lf 999880487445594132) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3342687)))) (node (node (node (node (lf 9518817198302440800260) (lf 3441003) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 125905692565667) (lf 1053967664244621352) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634058124478159274122) (lf 1103464381473275916) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17114718415) (lf 747680006884605974) (lf 17114718415) (lf 17114718415))) (node (node (lf 13758472325) (lf 100064618266664) (lf 13758472325) (lf 13758472325)) (node (lf 1433647) (lf 918844280247222324) (lf 1433647) (lf 1433647)) (node (lf 14564253847) (lf 1103478676735262756) (lf 14564253847) (lf 14564253847)) (node (lf 17249018073) (lf 972878685319921696) (lf 17249018073) (lf 17249018073))) (node (node (lf 1237015) (lf 1008918473160097803) (lf 1237015) (lf 1237015)) (node (lf 1107986675685277862) (lf 8412724203990356328502) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12913153249393756454942) (lf 1103512764146368586) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293455) (lf 792724799251415078) (lf 3293455) (lf 3293455))) (node (node (lf 120957017735316) (lf 125354526933016) (lf 120957017735316) (lf 120957017735316)) (node (lf 11953832472922519257092) (lf 8412697194487219961932) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61029808365607) (lf 7969903243938975268876) (lf 61029808365607) (lf 61029808365607)) (node (lf 3350935) (lf 108857020432446) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794660253730) (lf 100067101294636) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 121509793800333) (lf 1103473178103300116) (lf 121509793800333) (lf 121509793800333)) (node (lf 974931) (lf 891795194289569814) (lf 974931) (lf 974931))) (node (node (lf 1302667) (lf 136347495235595) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 15704342580) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769417) (lf 1103489671985922086) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902529118) (lf 8191327234213792120864) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 18143619768341) (lf 16643981323) (lf 18143619768341) (lf 18143619768341)) (node (lf 1458346) (lf 8412634137495366893632) (lf 1458346) (lf 1458346)) (node (lf 53332690051105) (lf 7231790286609372577804) (lf 53332690051105) (lf 53332690051105)) (node (lf 3293467) (lf 891803991053746214) (lf 3293467) (lf 3293467))) (node (node (lf 10805829783) (lf 1053936877918584872) (lf 10805829783) (lf 10805829783)) (node (lf 56629748359235) (lf 9371999943915899535436) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870067985174806694) (lf 738671706910261268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457353) (lf 999917870841004112) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 8412634126500250615852) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 1103473178237517846) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 828753601236353050) (lf 1859763) (lf 1859763))) (node (node (lf 401425) (lf 125353654517812) (lf 401425) (lf 401425)) (node (lf 11879686289) (lf 1117019159478976564) (lf 11879686289) (lf 11879686289)) (node (lf 51133398278219) (lf 1103492971191943216) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018049) (lf 101166076117028) (lf 17249018049) (lf 17249018049))) (node (node (lf 101715631349909) (lf 819738698689347608) (lf 101715631349909) (lf 101715631349909)) (node (lf 175926223028272) (lf 8634103152771341254720) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709890961569) (lf 828750301761896460) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162411) (lf 882802289357127728) (lf 3162411) (lf 3162411))) (node (node (lf 12953329817) (lf 1035927976698888232) (lf 12953329817) (lf 12953329817)) (node (lf 4899528773) (lf 128658296356966) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133265261609002) (lf 999900282278887444) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3342675))) (node (node (node (lf 106507) (lf 918817891967762443) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 9371927868729675431980) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632368042000) (lf 134700509675546) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114800375) (lf 7453223284083444187168) (lf 17114800375) (lf 17114800375))) (node (node (lf 3422773267) (lf 1008911876090232843) (lf 3422773267) (lf 3422773267)) (node (lf 11363716796102272647188) (lf 112162400469046) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 990912328639266970) (lf 134704670638142) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178761) (lf 8191237164420267802660) (lf 3178761) (lf 3178761))) (node (node (lf 14698143899) (lf 100065759117336) (lf 14698143899) (lf 14698143899)) (node (lf 13356277955) (lf 8412697192288196706376) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 7453250294686092181516) (lf 15504007363) (lf 15504007363)) (node (lf 3391797) (lf 999906881764573252) (lf 3391797) (lf 3391797))) (node (node (lf 11476983971) (lf 1144026463994478632) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 8486529217773582450784) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693645) (lf 828750302432985110) (lf 7315693645) (lf 7315693645)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 1117021358502264872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 1103475376589717516) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773485263) (lf 7969759134248457289750) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 139275) (lf 112159246352424) (lf 139275) (lf 139275)) (node (lf 7449485359) (lf 1053952271081603124) (lf 7449485359) (lf 7449485359)) (node (lf 14161600663) (lf 1103489671851704356) (lf 14161600663) (lf 14161600663)) (node (lf 1040507) (lf 87966299439136) (lf 1040507) (lf 1040507))) (node (node (lf 1252017190694215698) (lf 15033491552) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 1107986125593821334) (lf 8486529194683838267446) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101321423) (lf 1103503968992739416) (lf 15101321423) (lf 15101321423)) (node (lf 3227925) (lf 891813892429758502) (lf 3227925) (lf 3227925))) (node (node (lf 1302559) (lf 139648178307096) (lf 1302559) (lf 1302559)) (node (lf 125907571876035) (lf 8412724216084984234060) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208400242012121219110) (lf 6051207677487115059220) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3522881) (lf 122052099571774) (lf 3522881) (lf 3522881)))) (node (node (node (lf 303109) (lf 3539321) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 8043645201829859950636) (lf 127005875298467) (lf 127005875298467)) (node (lf 990904631520952460) (lf 134700107022356) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 811091) (lf 882787995705966614) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 900814492534374444) (lf 1433735) (lf 1433735)) (node (lf 35737416605737) (lf 1035947767908483124) (lf 35737416605737) (lf 35737416605737)) (node (lf 1549304248486395928) (lf 1103500667102363686) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 140204310388959) (lf 7231871364596804927524) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 48930482233367) (lf 1026940571136852058) (lf 48930482233367) (lf 48930482233367)) (node (lf 11946770586) (lf 125357211287616) (lf 11946770586) (lf 11946770586)) (node (lf 53332555735073) (lf 7969660049559096819724) (lf 53332555735073) (lf 53332555735073)) (node (lf 3277089) (lf 8191327237512327004198) (lf 3277089) (lf 3277089))) (node (node (lf 14966579351) (lf 105557411659816) (lf 14966579351) (lf 14966579351)) (node (lf 1468229558850879559) (lf 128657491050586) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 2040039) (lf 828753600833699860) (lf 2040039) (lf 2040039)) (lf 3293515))) (node (node (node (lf 1368199) (lf 83571943604235) (lf 1368199) (lf 1368199)) (node (lf 10994736874783047434250) (lf 9371864818334892130348) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14966972615) (lf 134700241240086) (lf 14966972615) (lf 14966972615)) (node (lf 991349) (lf 882806692369694746) (lf 991349) (lf 991349))) (node (node (lf 5436219409) (lf 12214919222) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 8043645207327418089526) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825608357357961242) (lf 16443179070) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162371) (lf 101166076264484) (lf 3162371) (lf 3162371))) (node (node (lf 828750302635278484) (lf 1116976278524985368) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 141300197695665) (lf 8265060189303468556360) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746397716005191840) (lf 8191075021639542636556) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3309867) (lf 8191327243009885143088) (lf 3309867) (lf 3309867))) (node (node (lf 15101075617) (lf 1008911876090232872) (lf 15101075617) (lf 15101075617)) (node (lf 48933703852101) (lf 139653681234026) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411962059) (lf 882786896194338836) (lf 131407411962059) (lf 131407411962059)) (lf 3440987))) (node (node (node (lf 1155211) (lf 981868287690473483) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786292772) (lf 8634103141776224976940) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1794259) (lf 1103475377931894816) (lf 1794259) (lf 1794259)) (node (lf 2089207) (lf 8781388857392947822624) (lf 2089207) (lf 2089207))) (node (node (lf 14161191059) (lf 13422911560) (lf 14161191059) (lf 14161191059)) (node (lf 11437260579116744491030) (lf 9150503894947532996662) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510321741) (lf 1103492972534120516) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 8191246171619522560036) (lf 3293449) (lf 3293449))) (node (node (lf 14698143899) (lf 9150449835259330035736) (lf 14698143899) (lf 14698143899)) (node (lf 13624729795) (lf 8634103157169387765832) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 891813890684928012) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 972886383511928902) (lf 3522869) (lf 3522869))) (node (node (lf 8338730055520019054755) (lf 15435874344) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416455883) (lf 8634112177562782056544) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438324327) (lf 7969714098252183502870) (lf 69826438324327) (lf 69826438324327)) (lf 3391845))))) (node (node (node (node (node (lf 548869) (lf 3359079) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 1026940568519524392) (lf 55528357437477) (lf 55528357437477)) (node (lf 129206509461699) (lf 9371981942711529554020) (lf 129206509461699) (lf 129206509461699)) (node (lf 13503584176538181550126) (lf 738672807629848598) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9887652990688889487364) (lf 1116976279532273688) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 864791188308672564) (lf 95119232770189) (lf 95119232770189)) (node (lf 14967054547) (lf 1103490771094913056) (lf 14967054547) (lf 14967054547)) (node (lf 2039929) (lf 828759099197227040) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 1026930675263766600) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 126456051843126) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843421) (lf 1103492972668338246) (lf 1843421) (lf 1843421)) (node (lf 3260685) (lf 1071946878650286116) (lf 3260685) (lf 3260685))) (node (node (lf 14832328853) (lf 8486403077401597247512) (lf 14832328853) (lf 14832328853)) (node (lf 8338874188302428700867) (lf 123158993305676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 909804095509348364) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522871) (lf 118759604551760) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 981879282806980652) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162573) (lf 134699570298892) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248936113) (lf 882806692101259286) (lf 17248936113) (lf 17248936113))) (node (node (lf 647215) (lf 123154362794024) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 1035940071326974004) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568621060294) (lf 1103503965503078436) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1711434936395595868) (lf 891800692518862880) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10671562903) (lf 15436144742) (lf 10671562903) (lf 10671562903)) (node (lf 105565532897432) (lf 9371999931821271629878) (lf 105565532897432) (lf 105565532897432)) (node (lf 17114587355) (lf 5903624713299868942348) (lf 17114587355) (lf 17114587355)) (node (lf 3277079) (lf 1071957877524906022) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 864785690750451752) (lf 2080595991) (lf 2080595991)) (node (lf 1026932878649893058) (lf 8634103159368411021388) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040911015) (lf 7969669061156398088212) (lf 16040911015) (lf 16040911015)) (node (lf 3342661) (lf 8781541999571487998020) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981531652230) (lf 8043681230626878980140) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6376005711) (lf 134700107169812) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 909809593470238742) (lf 2007267) (lf 2007267))) (node (node (lf 7600842271574581133446) (lf 1116987273641295883) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11215908654132681342992) (lf 1053965465221333044) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14564270233) (lf 1103490771766001706) (lf 14564270233) (lf 14564270233)) (node (lf 140204243271902) (lf 8191102056431446442020) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 5972959257) (lf 1053965467436007520) (lf 5972959257) (lf 5972959257)) (node (lf 69823216672799) (lf 8412697187890150195264) (lf 69823216672799) (lf 69823216672799)) (node (lf 12986944728738332016672) (lf 7453160222693544607756) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211559) (lf 101166881423408) (lf 3211559) (lf 3211559))) (node (node (lf 10625756950164884619280) (lf 136347495333928) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13893165251) (lf 128657893703776) (lf 13893165251) (lf 13893165251)) (node (lf 16711983305) (lf 8781397857995132813332) (lf 16711983305) (lf 16711983305)) (lf 3178833))) (node (node (node (lf 4899282961) (lf 83571943735320) (lf 4899282961) (lf 4899282961)) (node (lf 11745452195) (lf 128654404042796) (lf 11745452195) (lf 11745452195)) (node (lf 53331750412361) (lf 1103500666028621846) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 909811792090742810) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 1116992772475125814) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 7527172402059630149686) (lf 12282388643) (lf 12282388643)) (node (lf 122610379350171) (lf 134704671424600) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293443) (lf 909817289648881700) (lf 3293443) (lf 3293443))) (node (node (lf 972878685320454292) (lf 8412490000317058220056) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 140750441808032) (lf 123158724870216) (lf 140750441808032) (lf 140750441808032)) (node (lf 7181475939) (lf 7453223273088327909388) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 12348686398) (lf 3457325) (lf 3457325))) (node (node (lf 2617548835) (lf 1117002666804314152) (lf 2617548835) (lf 2617548835)) (node (lf 119310502125765) (lf 8634103167064992415834) (lf 119310502125765) (lf 119310502125765)) (node (lf 130857656139946) (lf 8781541973183208931348) (lf 130857656139946) (lf 130857656139946)) (lf 3244383)))) (node (node (node (node (lf 286739) (lf 3539303) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 1035951066443415592) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634004080183119200394) (lf 16443179131) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943791) (lf 828753600967917590) (lf 16040943791) (lf 16040943791))) (node (node (lf 13758505101) (lf 9060122664) (lf 13758505101) (lf 13758505101)) (node (lf 96768634470540) (lf 981890277923356724) (lf 96768634470540) (lf 96768634470540)) (node (lf 16577716441) (lf 1103512761327796256) (lf 16577716441) (lf 16577716441)) (node (lf 206716307144792) (lf 891813892027105312) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10268876947) (lf 1117002667811340360) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669463) (lf 8265123229802647207990) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825498701915) (lf 1103512763877933126) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211535) (lf 828755801064947750) (lf 3211535) (lf 3211535))) (node (node (lf 14832377997) (lf 112160387203096) (lf 14832377997) (lf 14832377997)) (node (lf 55530505183301) (lf 136353133035596) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369543845) (lf 891789697402585100) (lf 15369543845) (lf 15369543845)) (node (lf 3277119) (lf 1071975470918910040) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 1116987273641361452) (lf 56628540137507) (lf 56628540137507)) (node (lf 100344827939107644646129676) (lf 1103464382010146836) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958547) (lf 972878684648833046) (lf 958547) (lf 958547))) (node (node (lf 1302673) (lf 126453166161960) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 15033172020) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568620961942) (lf 134702523793446) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 17181868252) (lf 909815091028377632) (lf 17181868252) (lf 17181868252))) (node (node (lf 12282224791) (lf 15704342539) (lf 12282224791) (lf 12282224791)) (node (lf 1116998273120780440) (lf 112163071557696) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 9371954918371161129118) (lf 6493920523659648335884) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195163) (lf 7305793449980110340134) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 981879282806915112) (lf 6375596055) (lf 6375596055)) (node (lf 1026932878448541828) (lf 9150621000632472748108) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 127008828350631) (lf 720657308400746516) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260743) (lf 8191327254005001420868) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (node (lf 3288670247) (lf 112161729380396) (lf 3288670247) (lf 3288670247)) (node (lf 7449731147) (lf 1103512760522489876) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 8191327228716233981974) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 119852807651339) (lf 3288473613) (lf 3288473613)) (node (lf 12953460911) (lf 1053967664244621364) (lf 12953460911) (lf 12953460911)) (node (lf 1794139) (lf 134701986070576) (lf 1794139) (lf 1794139)) (node (lf 17249067201) (lf 7305703376888051138596) (lf 17249067201) (lf 17249067201))) (node (node (lf 101715631349911) (lf 1144042956669141003) (lf 101715631349911) (lf 101715631349911)) (node (lf 11732696719070564040734) (lf 8634085138372831739968) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 141302345490649) (lf 828747003226963980) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326247) (lf 999900284157935664) (lf 3326247) (lf 3326247))) (node (node (lf 12953329823) (lf 981884780365135912) (lf 12953329823) (lf 12953329823)) (node (lf 1646665) (lf 128658162139236) (lf 1646665) (lf 1646665)) (node (lf 61030211084363) (lf 891813891221798932) (lf 61030211084363) (lf 61030211084363)) (lf 3293521))) (node (node (node (lf 1188989886728896516) (lf 864774700399067160) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 1417261) (lf 8412697176895033917484) (lf 1417261) (lf 1417261)) (node (lf 12396576851988690042896) (lf 1103472078994309146) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800679) (lf 828752502127362080) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812127763) (lf 12885426187) (lf 1812127763) (lf 1812127763)) (node (lf 29140480991253) (lf 8412616117599299239990) (lf 29140480991253) (lf 29140480991253)) (node (lf 999920078253867210) (lf 134703462531134) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3449251) (lf 1071946878650138660) (lf 3449251) (lf 3449251))) (node (node (lf 10404368998033136959498) (lf 1026904284635496472) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5033730115) (lf 136352864600136) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 828753600296828940) (lf 15369789635) (lf 15369789635)) (node (lf 3244337) (lf 909834889216999492) (lf 3244337) (lf 3244337))) (node (node (lf 11476967587) (lf 1026932871938015272) (lf 11476967587) (lf 11476967587)) (node (lf 118760746303684) (lf 9150639022727563657306) (lf 118760746303684) (lf 118760746303684)) (node (lf 7315742821) (lf 1071938082557263892) (lf 7315742821) (lf 7315742821)) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3457387) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 1117018059967332392) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 1103469879031496716) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 7969741119849947774998) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552835717) (lf 100059182333963) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 13422362676) (lf 3288719403) (lf 3288719403)) (node (lf 16577667223) (lf 134702523777060) (lf 16577667223) (lf 16577667223)) (node (lf 17249018041) (lf 999900283084193824) (lf 17249018041) (lf 17249018041))) (node (node (lf 30238247673875) (lf 1144026463994478603) (lf 30238247673875) (lf 30238247673875)) (node (lf 1107986675685277846) (lf 8486511180285328752694) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12913288357932668928030) (lf 134704670638160) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3326223) (lf 7969786164642314584102) (lf 3326223) (lf 3326223))) (node (node (lf 120957017735308) (lf 126454038577176) (lf 120957017735308) (lf 120957017735308)) (node (lf 97926681079912863791333380) (lf 8634058123372137234508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 56631493189671) (lf 8191264172823892541452) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375425) (lf 972886377069330494) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109426215) (lf 8043600165833586163756) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 120960038027460) (lf 1103475377126588436) (lf 120960038027460) (lf 120960038027460)) (node (lf 974899) (lf 82468741300246) (lf 974899) (lf 974899))) (node (node (lf 1433739) (lf 136348770959400) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 16643981364) (lf 1450033) (lf 1450033)) (node (lf 53332287234073) (lf 1103490771497566246) (lf 53332287234073) (lf 53332287234073)) (node (lf 14093884496544902529086) (lf 8781623044573571514400) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1677910037) (lf 17046757502) (lf 1677910037) (lf 1677910037)) (node (lf 1458330) (lf 9150503900445091135552) (lf 1458330) (lf 1458330)) (node (lf 53332690018385) (lf 7305577262904345001996) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178785) (lf 7969885243834116915238) (lf 3178785) (lf 3178785))) (node (node (lf 14966595743) (lf 1116987273641295912) (lf 14966595743) (lf 14966595743)) (node (lf 56630151028807) (lf 123159932829786) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892581) (lf 7305649324896429572116) (lf 1892581) (lf 1892581)) (node (lf 3162443) (lf 1071975465952673872) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (node (lf 10994466657705893576714) (lf 8486421102795223040044) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198023) (lf 1103475377260806166) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 7453250302382673575962) (lf 1728691) (lf 1728691))) (node (node (lf 663569) (lf 136347495333899) (lf 663569) (lf 663569)) (node (lf 12953460881) (lf 1117021358502264884) (lf 12953460881) (lf 12953460881)) (node (lf 52232909840411) (lf 134701986218032) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105569) (lf 882806693040783396) (lf 2105569) (lf 2105569))) (node (node (lf 119307817394325) (lf 10200875032) (lf 119307817394325) (lf 119307817394325)) (node (lf 175926223028256) (lf 9371972915721065496640) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345441441) (lf 7305631306099873546252) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195179) (lf 891809488611885104) (lf 3195179) (lf 3195179))) (node (node (lf 15100813465) (lf 1053942375476805672) (lf 15100813465) (lf 15100813465)) (node (lf 48933703852103) (lf 136354877866086) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288176133265261412394) (lf 891794094777942036) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3277145))) (node (node (node (lf 221195) (lf 10201653272) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 8412724198492798189612) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 1103500666297057306) (lf 1728595) (lf 1728595)) (node (lf 2040055) (lf 738678305187987488) (lf 2040055) (lf 2040055))) (node (node (lf 10134659219) (lf 1116998269764829248) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461588500) (lf 8043699250522946633782) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1810525) (lf 134705073340478) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 7453376408669798318116) (lf 3211529) (lf 3211529))) (node (node (lf 1269907) (lf 8412535036313332006936) (lf 1269907) (lf 1269907)) (node (lf 13624713411) (lf 8634058121173113978952) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 7453277316283856453644) (lf 15772442819) (lf 15772442819)) (node (lf 3424565) (lf 1071964475802632260) (lf 3424565) (lf 3424565))) (node (node (lf 12013854883) (lf 14630469672) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 8634103170363527299168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693613) (lf 720658407912374294) (lf 7315693613) (lf 7315693613)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3260783) (lf 1597573) (lf 1597573)) (node (lf 125355399856260) (lf 819749693805723692) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 134702523580428) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485231) (lf 828759098526138390) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 385041) (lf 1105960) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 1117002666804314164) (lf 3154468903) (lf 3154468903)) (node (lf 16577716423) (lf 1103490771363348516) (lf 16577716423) (lf 16577716423)) (node (lf 1007723) (lf 972865486348337184) (lf 1007723) (lf 1007723))) (node (node (lf 1252030385236410391) (lf 15033171979) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 106115288719513) (lf 8634103147273783115830) (lf 106115288719513) (lf 106115288719513)) (node (lf 17114603743) (lf 1103512765085892696) (lf 17114603743) (lf 17114603743)) (node (lf 3277077) (lf 909828290939273254) (lf 3277077) (lf 3277077))) (node (node (lf 2214846491) (lf 8412697165899917639704) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 8634085144969901506636) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400238163494748198) (lf 6124994653782087483412) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3547567) (lf 999917870841004094) (lf 3547567) (lf 3547567)))) (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (node (lf 127005875364007) (lf 8265006130714777223212) (lf 127005875364007) (lf 127005875364007)) (node (lf 120960037978252) (lf 1103489670777962516) (lf 120960037978252) (lf 120960037978252)) (node (lf 811059) (lf 7453376400973216923670) (lf 811059) (lf 811059))) (node (node (lf 1695879) (lf 11543830572) (lf 1695879) (lf 1695879)) (node (lf 35737416605713) (lf 1053962166686400564) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101272265) (lf 1103503965637296166) (lf 15101272265) (lf 15101272265)) (node (lf 1153061708850118878) (lf 7305658340891777351716) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 5972893719) (lf 1053962168901124186) (lf 5972893719) (lf 5972893719)) (node (lf 69823350956087) (lf 126456722931776) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332287299617) (lf 8191020978444014092300) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326241) (lf 8781623047872106397734) (lf 3326241) (lf 3326241))) (node (node (lf 999887088878043286) (lf 426024) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1468229558850871362) (lf 136354072559706) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1892553) (lf 747678906165018644) (lf 1892553) (lf 1892553)) (lf 3375437))) (node (node (node (lf 1630343) (lf 9060024331) (lf 1630343) (lf 1630343)) (node (lf 11745468587) (lf 119858310889516) (lf 11745468587) (lf 11745468587)) (node (lf 16040714439) (lf 1103489670912180246) (lf 16040714439) (lf 16040714439)) (node (lf 958565) (lf 891813891624452122) (lf 958565) (lf 958565))) (node (node (lf 10805715085) (lf 12214255627) (lf 10805715085) (lf 10805715085)) (node (lf 3557187603) (lf 8265006136212335362102) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825608357357895706) (lf 134703329247300) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3187075) (lf 972878685588357156) (lf 3187075) (lf 3187075))) (node (node (lf 972865490711134356) (lf 774702702281457688) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 141300197695649) (lf 8412634141893413404744) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214564941984) (lf 6125057699778824273932) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326251) (lf 8781623053369664536624) (lf 3326251) (lf 3326251))) (node (node (lf 106113677861009) (lf 1026926274868150312) (lf 106113677861009) (lf 106113677861009)) (node (lf 5436416069) (lf 139654620758136) (lf 5436416069) (lf 5436416069)) (node (lf 131407411962027) (lf 7453376399873705295892) (lf 131407411962027) (lf 131407411962027)) (lf 3473755))) (node (node (node (lf 1269899) (lf 1008889888475185176) (lf 1269899) (lf 1269899)) (node (lf 11068532857727317475340) (lf 9150611975841031946284) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728707) (lf 1103478676466827296) (lf 1728707) (lf 1728707)) (node (lf 17114783927) (lf 828753601639006240) (lf 17114783927) (lf 17114783927))) (node (node (lf 10403111059) (lf 981894678989979720) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 9371864823832450269238) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305051) (lf 134703328395332) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 8191264186018032074788) (lf 3326217) (lf 3326217))) (node (node (lf 10805797013) (lf 7527172385566955733016) (lf 10805797013) (lf 10805797013)) (node (lf 14161600707) (lf 9150611991234194735176) (lf 14161600707) (lf 14161600707)) (node (lf 59930162274341) (lf 909828289194442764) (lf 59930162274341) (lf 59930162274341)) (node (lf 3359031) (lf 999907981276201030) (lf 3359031) (lf 3359031))) (node (node (lf 1351717) (lf 15704342568) (lf 1351717) (lf 1351717)) (node (lf 129206509478091) (lf 9150621011627589025888) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826438291535) (lf 8781370837496880168982) (lf 69826438291535) (lf 69826438291535)) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p37086 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44ee38980a8a27303ac0b547458e8a022a38fc8210e3d1eb61ec846e8e2302a4388882f0f5a442a886c7a90de91c36054910d0e191bb603d86ed222544de002806aa0930a7c8245135828e071a899c7ab0f7321043dc513181020aac063441181061042897c0a90e1a20fc37a806f000a088a896c2d5018d41968328720a25702a43868711107e20bc37a87ad225301b4893c007077110560418414a24b1f1c239512380ba0ab4063512187be11b288fd09b0395446e0d480772235447617d874ca23703bc17d907aa213442420a5119882e11ba88bc03901151c560548715222b1fac4118606a227110c1b9911187b20eea887c08d0525441e88380a8a21b20fc3e3846ea2170f641de5109804e031a883c711220b426403747178e2e02a2881c6b3069d44060a684cca1ff04ec08e50fd848e0b6417c835106913f7629d8fdca1f742643e550f98e1a02a287bc5b7043543d613782c48447088c11a482b908e20ac32150f385320b22878c24d007a01aa877d0990edd43b609d80d3049e0a643a650eb86a60b22874c53b08e5439e3598606a0af0264148474da1061fac3a68233001e001482b50838dfa1ca484150e58276047a1a6c6b306991e3e410878ea1c742043985067802a02a483386e0a1c31fac3ae47a5905e1e9286fc21b043e43760f7828e8f671e543d947458e8a02a286dc04f050e43660f782188e1f1c3c0545069815241a40b54fdd815211cc7ee870ca1af42dc1ac50d581c20b62869d09b03894346169828ea18704ec86150cf82aa0cc2866c0cb010e01b4865d0990e094326077811aa0870174821425780f2095a863c7512153197485447518ea220e2862c2bd06b1430e06981a1038a046c840873aa183014c0f682d3043142fe34c8330a17b1f443ca870a8e131d743f58708a177038414482d8a173041c0ca50b7906a1e6a374c6e90fa142d60278198a1670ab412050b18d1642be3538833108e21123a8c8270ea2094a856c7792157209c3a85043855a410a854c6690d15429e42a87db908e1f6a852c50b095520d641b8834a1471c5405450a18cc204d417950318aca3f32428c85310a240c238dc71b10821bda84fc4610a5d1d5e05490670ead1d5641f8754a12719743369092a13b07ac2cc82388e9320bc3a4509b8e76426641786f8a08f093c82350978276071284ac66121270bc4817868aa08f00ec035470390821c0a7e8d04705891bce32186a71fa220a235cc6f30d71424632e86f3206141e642087568e8b1c3441f87008ddb1ecc374c0a90dda1c5a36fc7450e9a1b7c37486f50f6241e2847c711015141e683c806ea11b0db4845c0a907761c44844c82f0f59421e3a687eb0f6142160f58234a10701ac001811a8edb021c161870310821db283fd07f015141f683e80a8a10320bc392507f8e4a20bc388507d8e263fd408d507b81521c44371c6e30e4a04823b8c6e90ee141e600383baa0ef20fc3905075807a034c09d907380d6411605490450de91cce4108732a0a7414c3a25071834e046a837c83f0e891cbe420872e8f5320fc3d4506d81521c44835c6e30f5a0ee2834c72f20cf210438750658dbe418e39b81c6a0c302bc16c505f81521c4482ec6e30e4a047282dc0f70261416639388210e95415e08d806b20ab1c84829c83f0de9414639c904f90821c6a7f6c0831fd94136374874ca0972154409c8471025088e3a680a90dd21c5210dc21b003a088a824c1eb0465411e054876b208b20fc386504383da0902820c669205a1ada81fc033043140f633786b70de72144379884390861a9a81dc3b309593efe3348fbe8f0f1b2c30886c08de31bc43c3503983ee07e432c502d90a21bcc816503782520c6281ac08f087d40ce3358688a06319a480f502f90661dd642387748ddf20d4377879b06a940b64188688a05719e433186d506421a6a814cfef0069409e0f79025809e0872811c6710d7140860e183568f2f1e5c3bfc8530efd407e34e86b8a03b214442987729fe30bcc3bbc6a71fe21dda416c82d0c85406e33a86c08fb3214c3ec501981c60b6280bc6ef0f060c0280ac33706720bac1365013906e1dda808c367201f0b5c16780c6a01b00bc018857aa01707ec159826ca013191c7ea5007856209b2802c835106e1fca801c671067e0bfa800c01b00620ea27ffc1f103de0cea7edc37d1fb53ff6041845706fa1052163c29b058e0d2c3b58789907e1e227fdc05f0d020f327fcc007000611141eb83b9023a3fde3d78ff590421c9a2d4c3cd0b4216a432c40b9817202fc01a4ff38d4e1ffc7f8c83710913fbe0f881f30cb112a634084a900be115c1e64fed88b210527f5c69902b613327f4c50508753f9e326865309553f9622184708a8b143c2a24fe382ae13323f1c83f0fc53f86282843e9fbf198c33a869a9fbb20fc3e34fdb8106115c20644af895e193c2544fd98d4e0d5442288470f311a3633684b90d19058624d848702c13f5e3248fd58a121aba7e9c4db0d4e1f647e8c85310853f3e35085f107e6175a7e6c65d0d16160c7e5c8330ffb211c3fe4fc98d4213ec2fc8fc784fa1a9c3b3882710953f1632485050d5d3f0e35084fb07e613827e0c4f909b93efe34586b710623ef642988509f771974336868c9f431974346863705e13e667d08f990b323cb27dcc1f505620922344c65d0d11) (ReplayFast.packedGroup 6 0x1e4902520b906a2052904d0af0d11481e41a8688a40b159c2ec52038db61aba900c7b121124134847800b046947fe03e80df018d47f628084f4a33307148cc80869fc3104420a83771fc147ee029821ea3f31c0c3d551f7877647d6886806ea3e70104066808723e3211c8f7d0770e0147b6332821ea3d715cc2f251e9a1461e441a451e78a0e066a8f2c03f07aa0eec8f1d10d00d94786292856188fa13ba2adc5610d56156a8efc35323bb068c82d51db835a0bec08d51d98b1e0eba8ebc47d09fe146427751d5826212440b351d381a20114211808aa3a306348be51cf807202223b7c5790edd473628f855886ff0e041bf86588eaf01e415087570e2e004c834c7b30771416603c82a120d11d5e03c82a10ead3d9682982348e4b0bec3929059046538ae7158f64a3970d8435751c9878a265a8e3c6150d7d47160f390f120a608ca8e1c76704f9470636c83649dff3bfc22e8ef6a37f0fa41e651bd888e1fda8ddc67d0d9a147c36151b980720f7c211806d236f432c04451b587c601b48d9c6ff0fa211ca8d8c1bd026146be31486ae8c4f189c35751ad8c1617a28d5c4f90fa546a6224870ca287016c8a151a78d9e1b028d2c2a10e5a1d548d1800f04b9468e0d4816aa3430b9419d519f8a7e11b28cec36d0771466e30680c6a3331c0c39c51978ada17aa8cad04f0215457e01c80cb22bd464e2118088a32341dc8b8518f8066087a8c6c2f10eea1e641aa518b8a7e071a8c4c5c30435458e8b186f4a30f00cc1d551278fee1c5c37a87b3224d461637d873d038d449e893806ea0c71fdc83150e3823a438c0b751838fd6181238fc71f0dc91b8e3ac81a701de1b8a8c0c025043145fe0c786aea2fb155c357517b88be45e61ba83cca2ef03541f1911aa2eb0db41dd51738cfa1afa8b8c1a701de04728b7c041010d45b61ba83e9075945ae0d3811ca2d3163c1d6516786a20ca28b2c5310999458e83b8840a2c30dd41d6515f810e1c2412c51518ed60b128a5c6a722731e741ab437b86f60de432c513783561fda890c6970651446e224846e9fbf1b247ef51178d9a19f428f86bea22313ec40b50ff831a1aba87ec8450fea15023b6c0cf008609dc3b650f988521f1442250ed8e8e43ae38180868e971d2c7fa8120a1d31a5c35750e7827641c2866c68506390c6e342831486270c4c328831aa10f421c1dd509181de048283ac05d21f9410622a90e68edb01d43b6474580ea1d1235cc69d0d7116a602f85a88f5b03743d646ed88961bb2811c1a120e912a625484aa9f83035c8904fbf888e43a2429c29b21d5213e152911a909b1a74848484b80ea4332424c69d1f7d211e0d091509083068487f483f834243b241bc445222120be03a9116905b014c10c48298d3a4102413c69d2045176e34f85da8baf1a7c2eb45d98d3e17622eac69f0ba9174e34f85d289c71a8427144df8d42137a26dc6a109b5161632f85848b0f197c2c3416b80ee05aa045c0750115096603c825882df01dc0b7408780ea021a1fbc07b07ed0fd603d83f4811301d404442f58cc20bd2179c66105e50bde33082f685e31984178425d80f209721fcc07b07f11a2e32e868a8d6b1a7435a44e18d42138226ec6a109b920963508fc08d1f197434746b78d3a1ada35dc69d0d75096e03c825a82db01dc0b645898cbe16222c0c65f0b01160e32f85829047053c8a54819906e20b2405c83710151e0e41b87828fff20dc3ff4817908e20a23e0c8470f811d8e42387628e3b20bc38e47f7907e43e236ec83f0db91ede41f88188f3f20fc3db479d8f3e1e723bec79f0ef91da63cf87688ea71e7c3a947f58fee1fd23f0c7f70fc11f163fb87c49023209c40b480d904e20323e1c8270f851ed641387b49003209c400464390a6190a403c85310211e56429880688f71e5423d48218f2a20923f6c7950fd91f463ca87d08f4f1e543d347eb8fd6208a375c8210dd51fa641087e88faf20843eb473d90421cf2370c8410dc11e8e42087a28e8721043a146a7909e1a9a422c84d0d4d20a642286a68fab212c35347d390921a9a321c8290c8511ee3ea847a8dd71f4c23d40158dd60052373c6e700291b9637280148dc31b8400a46dd8dba005282dc0d320b541c60779070a1a7067c3c650b380ba42ca805c0812015401e0409006881b020c206409b80fa026a120c05d0481103e041840e8827020c209424980ba0922122c05d0489090e02e8242848f0174123426d810209b21e6c05f079904c602d81308b2319942c8469b8cc61a6a7dcc05d1f71432636686aea107016c0da814f0261416e869806aa08f06d402d814920b51e3603b91388edf15dc01a46f98df220bc3b782c88ecf1de43aec8270ecd1d6e06a90468e4f188c35742c3853603641a982c28e4b06a417d90c88e4306a406a80790536432439087270e4a20fc410882f0dea1d743ad878d04b60af41a4475d80f2420c3f5875d226e09728aed0810f19456e297915988fa13d28abc60b22ab1b2c36247918fd61e42715cf1f05f638aa3a6c1ad0e991cb641f872ca2a701d406782770086021a8a8c0e9026a046a8a7c2091f9945362e48328a29701740da830b026145260f69147856a451602e85a70485450e0da80c6a28300cc1d7513f82460412389c3c5095902a6054871310421fa428a47578eae097289ec2b30c41)) (q (ReplayFast.packedGroup 6 0x4eb69d38321064a4eb49d885c1276b21dc9d9c91d096e23e29d8c89f124e4ebe11588dca75b4e9c1908325270a016c01180171c92044c6f58137275716f444153a98f460e52441c867110621b29d3d38525264e9605f80bb00be016c96986c90a5e19dc9d1c47d09594e8605d80ad00b604cc9d1813f028e4e846fa53a3826602ec056805b1c5e04ec74a93a183c64e7e36a92d29b5b36b409d81411b4136b66d681371be91d2e3a58238a73b008c00b8112a73704dc7164899914e070c44c5267a4ce1fba9ccc4f70d5d4e5e19f8827272b0d549c9c79d10b54e46281817b0329240e4818871038623aa9c7c13b028236929c2c6992709220e1158882918b14241d448bb85060b62454c8a91176081410488c4a71b140c357538b80ba016c9c4c2e506394e162629384a70f017c02d8e2902763a3a9c2c05f00ba009c00b80250b860eb410f8f7b1e423dc476e83d5049a226a9c1c24f049a3b329c0c8db045624229bfc24f10cd4df602d8e2d02763a4a9bdc017004a087a9bcc5c3043d4dde02e805b062509762e8825ca2531bec3d783d922514dd6003806ca6e70a6411146df8dbe08d29b8c2e5066d4dbe1b683d307714db60f3936b854e08d29b4c46d220b44143e5536781720f329b2c45f07994d8e2d692bca38f1b2c8e35361818602cc0a881e2a6bf10cc9aec37708194d6e33f86c0a6b30a74067908ea6af40e412047bd87ee180c3f587bca6ab3f5404d510383620aa48815091834e42429a9c1af21454d4623f83850cb14d3e2758fdaa69b0a7c11c534b835a04829a4c2590ebe208430148ad915a180a9a3c1c3216e1a3a9a2d3410cb14d0e25f8558a683116c2ee8385081d4cfe3ea88110ba5234e40887de91534cfc454820511a54cfe1078207111d4cf602e82430056031a99dc8330ffa160299cc6110cf61afa99bc5f908514cd63428658a65b17d499653338ace1602998c5070abd4cbe33f92f0a65b0e3c2c0532b880a10f2401c5650bea160421487c510054ca634284a6a64f13e428784daa64b026414753238bee081c15e8280a6430cfc1ab4f819eee0f547c0531f9e360f5478e4753900a1d4c129531d9e1e3c7c2e88f26a6371f4c98cd01305e13d967b2806e9c3f387c78882fb1e8d1e1e33d8786a62f10747b85315840e1622989c08300fe140c279531189824b4a97fc50525fd4c3e03e8029003201fc0898198a61b142421d530b85e61df441e8688a61301f400c80810056087c14853078b064c164008778a6070b7417952fb80fa01fc97d5301820e066246ac66d0d1522b63f590a29127224c102820f1159224e449820711a94bfe041807d08754bf62b38582a5f7141c0ee8196a5f301f4014801900fe044c0c952f783aa0cb297ac07d01020a42979c03900d54bc636786c2a5df142c26e52ed89924bae36892d2a5d347b414852e78faa20042c052e590221752971c29125c30064015821ea437486c2ea52d7a5ae1a2a868c07d0102434296fc083010246b296cc66d25b1405e80b8856a5bb4b5c18052cb8efa4b2a96dc37324ed4b66180868925af1bc441e5159810601fc8ac52d5807201b4865882ea5a719dc34d52d185a60da2967c60b0c554b3633b84c90daa1a6a965c83d0d154b2615881f504854b1e82a811aa58b0ab495e52c380a2026a960c9fb13d60e3c4f0503d8d3a17cc2fe903ca57f01e414b90a2a57b07b412146dd83ce1b728dfc375237d4aee071835b05b14ae62cc83bca56f103c20a850124514ad603d844d0fed4ace15281b1211d4ac606a80d71da14abe09f811ea55b14dc28b52ab81c20a1404d52a98b9a09b2953c66f0d6d4a9607192a3836e031a950cf7307be3e1a94fc2ab0bca09b2428c85110614a767e5868aa527016c949529b8ace161a94cc41d083234d28f1d1e307714a5e69e813f1a454a56193869aa527017c257529188be1afa8fac0df1a750c1622283d923ea0ef217ec2fd0c6e0c12947c039083a0222946c4d707e94a2e02981128e1307ac043870904ad4a2605881e2a50f49f438252858e060222941c7f510894a06024810aa4ff179c7fe527d8e3a042a38dc3e10e3601b293dc0e901de349238dc71b021549e61768034a4ef1b8437b50eba1d61bda93ac0570b1e087a939c057006915d62ba86830cb149c614b81e904e2096292fc45724bd41fe0d0907f023d49be070809aa4db404c3cd50ffa1fe0d92935c2e5066949a628480990335499e7de86b4a4cb15942c152638f2a1fea930c6d50d5d497e1be83cca4bb1ffc40a43b181320a4a1d3c3a7003e0ec292dc6630da21aba92cc05108660ddc1d4525785ba1df417852558a1e494e27c8542a41b17bc90652518a020264927c17b03314936094924b8d0a12c2924c685062d491e36b8562a48b0b7419f8300a4871f5440885d8a4831f7491fc8350d1548f63428129062d48ee132833aa4731b5c35752378ada179291ac1dd06c948ce2859220a40f143c26f47f3a40e1fca918c47d2443140c910522f8cd21a22916c6d90d5d48ae0e18548a45311f4278512d859a44b2913c6450d5d489633286aea4471924357522182f613c290fc6170c2a07442af521d8c2e031a85bd0b706ad07460ed81d1018d486e40887d4a43309942f352178d4e18c434452158a4e1b0a909c2650669484630586c0a41f07bc136520d80f6) (q (ReplayFast.packedGroup 6 0x1a24443446b9e924dec1e78119274e11aa9bdc46726f60f6c9dc868f106620ec41e87750fea1e742a393c503fe0bdc46553c580ba4edc70bc0d300ba016c7248f391e0604ec0d0803d20b6385c1aa93c3854a447270bc05d1e72016c7248e17107d4ee69bd83db07aa3d24233811900ba00947d593b92777163c8fd53b991664ede781824d1e714e962cc8f38a6f704649db846700be3ec28b4d22d22d145ae3ba82f69e93119c7a4805f1bc13d262338f48a2d302ec05693a49e930f3c1ea8ddd00ba370c6be8dbb049a227a754c027002e19941d68c3e88d7119c6e8846b1e92055c7544f4988ce3e1c08c93b69d530f3c08c84cc88d70f3c08c805b08d604cc25b84cd1d513bde713813b1d193aa6717813b1d293a6e7bd8e6b87aa3dc2235c467079e017402d846b07aa3c847168e931ee2034c0d08d7d1dba43c437a9077023e0bec7b34d8b9e36093c7a44d7d804e005c8b4446b80be3dea233c3cf0232017c02e805b004e005c23583d908ce3c7471483e311323df46be8dcf099a3f8c1d681331d1e163c0d08ed921e21bd483b811f05f63d8a6bec46700be0f6444c805b1c5211a42358107026e03a46c586f50dee41dc3818e6b1afa3a6c0ae818122d6397a74dc3d900be119c02d8e29026e21da735c03b0111362e02f805b1c5204dc02e8f1d21e23b64430c58f26f5119e1ef83e307b20f3c08c84670266362c43093a72771218608c80bb015a078c0c6835f244a2182734cf93109e39a26c5c46702660f8c1ec83cf0232017c02d8d8b026e13347214d8b87b2119c1f18133079e046402f84cd1bc5359602f805b1bf204dc6d8486180be009c00b84cd075a3e92233c3df07c60f64233846908d60f3c02f805d00b6009c00b80251d5221dc43083ad1f4a249c71d8f2f02b603a475188410e463fd438186fb21e21d6c7788f531aca0872430cd8b079e009c00b88610751362e1ef83e300be017402d8017004a3e944938e3b1e5e056c0748ea310821c8c7fa87030df643c43ad8ef11ea608646b2c26f051220bc6c5486187c60f3c3328119017a02b402f805d00b6163c735815b10c2384c7408dc1007603a442087231fea1c0c37d806b270a359418f82d904de18a44178d71086a1aba6b2c32906ba3f52430c15b0b1e017c02d88611bf2381412690f10dea38d40d182a510be1fda430c15b0afa017c74d886104de4f0c8788e731b6e03a442087230e0620bc6b28ee524b24eec03d8ef6a787017c37a86f720ee1d0c08e811f0012000c00780e90fee36dc113821290c302f4056805f27861bd48788e731b6e1d6c76782d9063e218477253c380be41dc08e811f01d2375e17d8dd69d37056c02f81ad03423a6a735c05f00ba016c7218f371bc6057c77d803b01d243c437a86f720ee1c0c08e81a71cd606040448d90a78319a435a4867849a219a9dfc4050bc93aa61ef83e307b211ac1e78ea910ed4ef636586aea7770bec152907e9d53017c013801702b205547d28ea9075a016c02f8e430342017479b858f1df643c437a9077023e0bec7cb53b7896a24ca9d8c6cb1fa94eae04c843ea74f056426653a582b6078a1fac37307e9218617d82a510c241fa9d0c83327031dd41785379841e17dc2c45315817602b409981e311054a1e9438088a3f3044c44151f7802600148fb4e09882e0eba2e0c5f72629046608c88770992170208cc5c10d324ddc08c492780be0f641ef8dda9107016c6d64119910616f49d841178232045c833489987b20f7c7b648838b821a6402e813300b6008c00b8e0f026e044c6de48818dea1ea41dc486ba3f202222e0c8812702170443885c31c11170644c902b2702249c2e385c11c12220c4354e09a6f22264493805d002e00949d0821f1c123714762835b2747094478b4e09849a093c704835b1da54de644093a291334e04440892711324edc05d80ad03c6005c0128dc5049a4de47044899817602b40f1805b0046005c43388991bfa04dc9d24881a702249c44093a72056017c02e805b07b2390c79b93ab1f2e01a444ac2fb11294e9e05d80ad00be017400b802503c60f649dc8f37274e219a9dcc05f00b60f64721813b1d514e960898db2a703249c4409293274a0c8c9c0889ea76743c437a82310fed4e0602f805d002e00949c083d91e6e4e9e2e1824d043e3bea9c0c5c300ba005c012821f27023b142e488c90412241a8c6c2dd231947961b691e4924f1724493538580be017475f82511e25249e44083e311f1220602f805d274e22041919385113e249c79a83db0b9223e29d7c05f00b612b278ac05d1d86094478a53a38b92226a493d3af0b7a249a9c0c5bd0b924e029c2d3a711020c8c9c293a2a75b4c1417853a380ba3ce400b80250b86087c9d1824d1e054e8e70b88949d0b43bc1624e1780b6392417d8f9a9103220443b488f817e02ec02f805b274614ba440c5c311024e9c19380bb015a078c33b9385002e009410f8e171d0a382402e805b049a229c44788990a8e37f43f881370eea0bcc16d831c9c13016c704813b1cf13a162e493b29c2f005c0118dc50226367a6e2c05d00b6385c09d8e8491034e9c9c2805d00b6008c00b8325275a4ee470b85c310d604dc0898dc490d721ac433805d002e009410f888104123b129dcc023002e044c6cf8876a76f17244384d9f80ba016c09f81451b3d) (ReplayFast.packedGroup 6 0x3a9a6efc05f190e355a6b2c05f190e02b400b809b1aaf14248d748c580be016c6fc80e900ba3a040838d6500760f3c01380171aae01d406588c50e0a021c044826f082e36ec73990f103ce1bdc370838b07523a8a462c05f1aae032c02e8e81020e35941e7909921e239cc6be8ea307be3a9a432c0630e12017c02d8df901d2041c6b2805d1d021d6c37b904f0076042a384c063079e017c02e805b01a6050438488c5014a06847098e411c420f7c432875b1c761bfc3e88027002e377c1d448c580c6050402f805d00b6231479a8e411eae36c60748dda918b018c0a080d300760f3c02f805d07be21940e3873b213201ac6e588c50eb635f479748c580be35f47a948658a6236c2384c3cf00c61c241ef88c51bde03a46f0835103420504069805f020e02f40568027002e0b64312862924d20ea49dd8f931f4e1abc15282fb0892141c83e8db110c9231602f83cf00ba009c00b8cb7118a3cba6f7c05f00b6009c00b8c611c76231646291ae9bc3050401d805f0342430c82d82fb049a3e4c6be8ee48e13018c02e805f1e6a18947d982a700b6017c720805d1e6a0504069803b002e00946ee90f11df2086413782890506363c3848f449bbb03a48b14ddba2c61d6a6ebc5010875373e07488409b974f6402f9385049a3b3a6e4c0e920b9370e28392389b83017c00b802523da327a6ddc017230136c629d84669b5301e40f586e09b4b01046d1c0cd01113126020810a8e3b042c38e8730988b0104066928691130be408f40f199c21aba031c06307be03c49f0805f1ef64f2c6f0487f85f620fa2a7c67d111111ae13b808a80c703c403193e108d6017c7b68ddb19f6153c43f91d11d4521fe02f8f6d1bb6056402d8e3b027621da2a7c05f1f46111c06b815900b638ec2a78ea50a7604ec43f454f80be0174797805b1c7605fc73443b790721a3a1aec4770cb103c61ec83d500c64f8402f854f1bb9018e1e78027002e0ea46e793e10046005c9e48da908d6368c2288dcf079e4f349f084b300ba016c34c8da51b86312462281af06ba34ec21a84331bd20dcc8d78dcb00f60a6412780d527ba423c0998063211203c41df800f045e41ea1aec3cf279a105c01c80cb076e372c2848db106ba1aba6d8c05d1b8602f405682d90c4a09bc6f782a70e890ede065803900ba370c00b8025049e0a641db87451b7609bc2c7821c9b530f646d1cdcf079e4f84235805f26fa37846d185310a763fac6d84da380be372402d8da3035e111c06b805d1b820f3c01380171b524e1c84787170e921f446eb83ab1bbf105c2384dd78b1e36dc12681e71bae08ca6d4c05f079e36a46d893a700be016c6d1813b1b9206bc06b805d1b82105c9d98d370866377c95a86f51afa43c46db53b380be016c6d18dc9035e111c06b80750e2e1f442384da9899e017c6e4805b1b4606bc22380d71b5202a26f3c1e7046536a602f807500ee34dc0c08da89b93017402f8dc105320a9c6e486251bcd4e1e05f805f00ea01ec69b935f1bbd4df66e793cb27c13a3e02f805b0ca619342584dcfa7c211ac1e7805d00b6373c2288e8f1ba238b479081af1afa4f4476e937d1d2600f412680d300d61bd43d49077023e2104004801127660efa747c3d91b9f4f84235805f1b9e3dec9e88e8f0a764e1a9e8c15727394e1e02f938727a23a3a9f1c027002e23129f0c46b27bf142c949502f8d1640bc17953dd81aa093c14c87f720be1bd4001806aa78b4f141ed83d91f0d4f167be83e31ef54eee684886787be33ea235c3cf278a11ac43383d907aa0f6c9dd93d31f554eee43393c508d64eea9edc1eb04454eee1e783d507b648e4493d3cd1a01219e49393c508d61b5c1e7805f00b600946f293db07c20f8c7d18f7b1c824f4c9dd813f0ac63be40aa8866a7b7017c1e78fb11a160f7c7d293d30d5d421614f90849d7f09348e24d71a7b2035402f805d1d7e35c401e8277105e432c03553d9856e093c9c253d7a7a648e29eac85121514f4e01380170a0a0ea21dbc29903ce09dc3a2808b076e1c143a48234a6e7092c9b953cfa5964c0a9e6c027002e19941d64f3b82f64dc2725c67f271511ae493846b07be0e2402f854f8046005c9e48e9a88d74f14493846b079e017c01380171c96152c2a793cd02b23cec9e753d1879e034c02f805d00b60f647148f1d034235f49dc8ed8a79f22647b853cda73a249a752cea307b23a92725ce4b273a05640ab8e969c97017c01180171c963dfc9e4c1590225392e9e483cf07b2392a9e5c15927393eb601380171e7748941d64e4b81a6017402d8fad1c963cec0d08d7d27723c129e4c023002e04cc08953c7849a3b72754cea91e054f16235891c9bdb20cc3ba93029bcb017c02e8f3707c63cd26f1cefb07c63be2493c46b1bda017c6f08de300be249c02e8dc1079e35f47548db69bc737b402f8de107c6378c06b89271bca016c6d1805d1b8211ac1e785511b62068409d8d7d1b6e4ee68c290f0a74f249c1e7937b804e005c1d44ded88d637b41ea83d91bba4dec4308dbaa6f701746e18ea9849a229a6f6c3cf07aa0f6c1ec8ded1d52009c00b8ddd1bd60ea42a78fd49e931a24321883088d714c4235459b8f5e42247fa908f001204722cbc5670bde160a08bc6530c9a12b2078c2990e1e428c9b986e1209a166c2cb80f101e608cc32181171062)))) (q (q (ReplayFast.packedGroup 6 0xc62709d05500d9381e1ad8d8e9c0b050401d91de858709c416146dfa3ee1b7a6fdc1eb269937e633e847d0a4e129a6f9cb850bf2297a2adc0e30ab5372e01c8dca9bdf0f8c29f84729bcb079c15282329bc70a0c6f0c58f03de08723a2c0d108921d126adc6691ab5377e36c862a9bbb16949b24ddb83ea401a6e5c0cb21d601aa6d8c1a7027641948734da388b213ac2974d918aee100c2f24d8f81c6370c0f14d7d803e044a6b9c1ed04913596132828a9a93075436783649a8b1934323865320720ab412146f387ba108c022844506da4dbc9d487aa8b0317d42c044358cd6159499d868a885713f4215435f85ba1bca116c5650d1620cc3fe882b0d461602078c59926d5018e02d80f1045a018c1ed83d91c91018e116835f01e2351403183cf004e005c6b983cf07aa0f642848d4900b645a46fd4063845a03c40318107038235f46b88d7d079e363c21a8d649b1f0f3c1ea8d490282034c1ec805b00ba359470a8433235e391c711807b08960a643ad86f50fee068c71b4d7d879e009c00b8d73875235926b8c5090335352602d93cd18bd35161e780f1045a35949e993cd00b6018c08380bd00ba009c00b802500760f6470a8d451bf64e3c06983ad075235f42be84171c0e09340f390f10dea1bdc3cf87030e86368c1098d4904de46bc92c8e231c8e09c4225837307ee4aa470d4d45a7a635126b2c05b07aa0f6471e422d80c604dc11688769ab740b435a4d5783ce4dca6a2c5571f5925269418548924f192432284b0914f068445348f784321642471c509087923160d0888781d221868ca872302391fe60669198845b03c41ec83d500c600ec3fc835f02b604cc1e7805d110e08b446280d311c63cc46ee806b235e218478a48e381a60f3c1ea83d9110e36c447b8ddd21e2238a47bc3cf07aa0f6444380e910c246bc6ed8f5491c746bc76848c5879e0f541ec8887007603a402f805d1d4a3a0c4718d5b10c2231473b48e391c6218473b48e380ba3a0c01d81e726f610cc8d78eaf1d1601ec1b992770eb523160f3824d00ea032c87886f520ee41bc36e811d076a028c11a422d80c603c41af87f907b20f5401d815b026603a41e7805f00ba009c00b822d1d4a3a0c21a8d7d0752356c73b843100ea032c87881e725b63aba116c0f107b2018c07483cf045a10d44208027002e0ea420b80d3007601743918ff50e061bec6d1806b1ae609346be8d68845b142407883d507b2017479881a101a6018c01d80e9017e009c281840d1f5201ec22583731082417c391872b0dc21ecc11683be910f4f3467f47f980c6041c02d87f9118a0f3c3fc80f107b20f6c1ea8fab27a6249c0318887235e3d6a443c05d1e7204dc9bf47f9a7be03c44718949079e0f6c1ea892700c604dc1ec80e906be041c02e805b0232221c0af81c10a8e1fe43ce8f391f56351447b93e3235e3d6c3ad86f520ee476c1ab4d4580ba3ce41ad8f5b049e22ca4a4c94927be0462471c0f107b20f541ed83cf00be016c7d584af0a1635f46a2868f107620f43fa879d11c5351602e8f391afa3aa2471c05d1e723c0c1268e170a8d23160eb815e914f036482f487383061aba42ec65706390d7e031835f01e2016c1ec939a86bf0d7c06a80f107b23d2c1af80cb01e20f641e7805f1d3633946c091af086b009c00b843507510d7e07883d900be01741af8e9b1e4243c44308edc86bf1bdc1af885d00c603c41ec83cf0e0600ec01380170752105c21980891b01217603180f107b2016c71680e900ba3c8437a803b079e3e0c03d83730dba35f476e473581d20472384c1af02390d7e07883d507b23dc2078c05f06be03c4233c8991ef503c61af805f0e121cd423385570aaa03c2233c35f00c6016c02f8e29026e03a42338f7f035e04741af805f079e018c02d8e29026e3dec06b805d1e3a3fd437d90f11afa3b62233c35f00be016c7148f7b00ba3c74285846710ba0bec18988e290bb017c7b1473580be4f141afc70900be229c39a835f1eb20f8c7ab435f8e6a0f3c46293cd0e12018c02f80d510ba04dc4398de5049e0a644308de3238a0be49bd84350d5e0d7c890487390ba04dc06a803b079e017c6f2824f0eb61bdc381874310c2378c4398d8f07c63642439c1e7004e005c0448277082e084c2be83aa90bb017c02d8e4307c6390239ac8c500c61c24453805f00b61a644308dcb10ba04dc0328e211c0a38d44398d450e6a06040758df290e7016c02f805d026e384c0ad803b03ce0a643b6887306a21c143a4823305f20caa39ac05b00be017470982991c8202b400b81811aae37cc39a873300ee06a43b8913b08860b1471f826f0866026a6abc05b00be06048d18df290e709dc043485d80c61c24453805f118a21846e5815b0076016c6ab80d700d61bd483b885d26fe388407491db1ea1217602f8861114e00ec02e8f1300b6017c02e8e1301ae056c42e8dcb00d61bd4794829b035a1fdc232844310e635c42198f329aaf1c2402f815b114e017479a937f1ead231638483cf00be22747f5805f0e1222749dd855522f9229e1e7805f114e4f349dd48a79aae0d6c453869902b60cc2453c3cf00be009c00b83a9113b22741f183e11f4522767d283df1f6121960d693c28e13018c02f805d0e123a044328e89118a35946ef82891ce6093402f8c87235e227428388a708d2) (ReplayFast.packedGroup 6 0x50fe15e934ca87b1e742e985fb124618aa2ebc5f30cd21a24419883d10261e741ac82b70c5617ec2e985d70c7e09c49bd543b841226b2a1cc207137d3e8655c8bdd14d62f4c5ef820f0b2e2014400877d10723e82a1bc69d0cd24fcaa1ac1c3129150ce13c8354a7974f2c7dd53a1841e0b749d08688a44705ec911543188fa50be3428129095550b60e08358a85719d435f54298ce6197c8584587a75a161aa13c66b0d1550963309372a84717ec31554219712507457a541f8cba42c2a0ec20f28370b741784eaf8a063abaa0cc4772651505e3ea88112829503e2f7940ea81700cc00f940aa81b0314059940ca82b15a42fe85d2a82717cc2f88a22a447488c2785257a4ae1a9aa08d4110bee17d452c541194fa17e45d3540f8be617c452a540d85b24fe2a05c38506ee23daa04c5910b8a0ea2a03c05b096150162f885ef1669500e2f885ef15493a2e2598e8b094d50062f885ef17394ffe2f885ef175116062c08fcb245d4ff634184a7096204a42df84cca7f717f489053f988b618aa401c46910054fde3288336a7eb19fc36153f38cc2482299cc5f1267115d61728574a7e30df422b840ea27344e442d53ef8bde205a9f6cb01067e2f029f5c16909bd4fa65568ab1151a2a245578ab7156a2ae428785ef27cf0cfc42653e583660ce29f1c69f0ace17bc9f0cff30b054f2e16e93a0a67f17bc83251218d3e159c2f7933e8a8b48c42a28261270d1516918854507e2448449793cb12491fce3f98542a7bf19f432c53d9902a1ffc99953d38cba197c56850e78d92439a9e8c06312214f36031890e91d7018c47551b9867e46e29e4c063121535f60188d7ca78b199404c850922573d14357862922554df604c850924d2065c083816905e61904270524187423d12491c2b706b11516918912104c214247fe825507e24e1c921938f0a8a4a0c9be93c5279219a49e58b3d074649045e143a38cd2026428483f10a1e0e8c344883310761f6c3fa8f590a8605a40e081968747248c04184b509722da44ca8e4107463d129e5c66104aa37c29e4c66107e237c45e953c58a12496c33083f11be22f42902c5ef24094f0e0948e40a6fb09849c3866104aa0fc46f88bb8a5074e3c8ca4545a4624e3c2848099248609849c3925b224209541f88bbd17ba2f6c8ca86690cc2142420b92830a8a2f1c920d2610dae07042ac862b09661dee15b90d70d111516334850f24823d6499381690c8206640cb810703820bcc3b9877b0eea3ef43fa87990a8615141ac84b501ba4f0a1d1c37707464df29e1d01f0d6a0aa41a191a8a7770cc464b53b38c820bc29d5c671067e1ada9d3c1cd018d4e6e1c49332a71f116c20a83771e8944861309121270f142433286af013248b436b8f45073e4e1c05f8414a70f1424041839f074a105401a80b3018605dc0cc8197021e078a890c25507e24482789c6810b6918be33f86c68c5b3c4c316862f0bb24e1646984e09e27210c8b487d91e25469e8d38856a6ff04a4257537d824a00d29bdd3a10d1d4dce34e9180a6df1944253536b8cd248fe91f8814a6d320cc3475359a0260bda7c0c5fd1f014d367a58e870a763d3a9a3c3830062198c33b84b126a20b9409853398ad245a2920c66924814cae33e91c6a62300d417684810cb14b6e33a91c6a5a312cc25752cd825a4ae62408104a55b30042878beea5530374386529b8966129a943c5ef0ace453a941cb411be22cf23f7c7d90fdd49de00f821ea4c31b5c2af52438d96489c361520b88b6377a6fcc3c51bf1481e3319260a00b4014347485190a21a228fbc5690bfa176a8f6c1ef0b2147661f683aca3ab015c21f51c5874610fa6f6cded1f7546e685b8fbaa34f20d485451a38cba2ada8ccc1b3018d46561698ddea3270e9421f5181902e20cc85451698d3e490a464c0631191458e9059032a26b19a47e6512b8b1e0a4a894c06311f144865588ab521d7197c6f850e78cea1b0a84ec1ef043d322e64585370a7e32326f8c69f0bde42726f5cdb31bd614ec6f8509d8ace490a832c69d20bb19a49045059a15e1a3a645cc8b0a763472816c32919cd406e06b93688f7b113c3de500b89724d1a803c05723b13efe0de91d49f6706a482c4def81ae37ba6d8c0d31b613eb606b91289f5301d49ac4803871e200a7d3c0dd05913e9606991349f47111c956430581ae0c12624c2a1069d1c9615287248f5b11243d646ed81ae1bb2235c0eb1891010e021846a9f2714049954f6388a64ae27adc0d123253d6627c92069eaf03448dc4f558542095a7a9c0db1f7d214e06c88529ea30a8c84e484b8072212a424c65d1091151627c85448ac3140c2b04de380ae378a6d1c1bb1b453d1628493aa9e731b649684f358bde4a6a799c33f104d20be065882e8d1b19743464f318d9e4d6a6a2c5a31a891b4e36993109e5f1b2c99c4f29864a4b322efc5df20153c56364901a9d533aa404d801d003e09b4062840e8dbf166436f4f138c7a1382757c17b09e2195c19d4ea9816202cc1368033081d3a8e23082b3018d3a6e34e87d49d17194419a4e89841e09fa740c1dd266139a60f682409c8f0b9418a4e438a324d0a720c4c7095d38fe10385f724c938f615682469c7700bc00d821e9c6b44ac000800d23c538a633e91a69c4307b41224e1b8fee385e00683b89c2b482c34443198cae)) (q (ReplayFast.packedGroup 6 0x48fc5dd45d7961a2c1c5808b030aeb143c82545458db22ab455c94031d022abc287904b28a22aca1d1d47b074510d6377868a874748c41f883a328e610d459c8b45167613e42878545270e16dc51d8b3f0be6412a2a2c3f1165e17c42db904b167d10d61d19473246215d41d1843507e216dc2a28bbf17be2f245eb84f90a1e4e1c82585f314d11516330854524620fc42eb86a51c2a13e49b58bc49c2b1a943348bb71776412ca0a85331c29175e330869f24623ff41f893870bae17cc40b9437108a210c42a84b30fc2201ca0a8bc51776143c9938f3308ee4ca458345d78cd229845328a5f0a1e518c42a88570fb6204c41a932723ee1a2423b8e8a8a8b1a7c9188bc1179613e49c38a6b0be616dc5ec866b216110d61f88413070a0ddc2db85c50b2251cc0ff8435177e2f7c5e48b8f17ae143c2f8904a886b198434f8435215220cc3ba87db05e219042a285f122224faa2a2cb85264e2e1a21ac69f17822f2c5c88bd916e213e42f8866b096a4fca1d1c57524620fc41d186d70a8a10d45a28b430cd2175c282855909663f5432586891066204c902939b84aa0cd22ebcb390cc20fc459784fb27f651f459f44358a8a48c41d1857507e210d45ef85d70a0a49849cd8bd703ae266c2df8b6f00d228029cdc5ef0bfa5054a24881514d21ffc9cd8f448baf2f7c5df866107e22e3c27d91210bfa518221ac5750a8a159c2f7923107461b5c1f885d70a0a49842ac81c1096610d43348689106620f4409943ca7d317ec7d0c2b70c5510d61d186d7246215d42a285d70a0a156425992610bde3e84357843517b23d140eb83770b7e0eb4501833100ae082464b4435886a4f0e1c48f448baf17bc36b83f10822175c334923f278651f427b92610ab2206e0e084b30d1220f43ce881b06b14f0e5dd8b8b09f6509291fc6690bde48fca0a45d78bde198434f8bc1172213ec3e9947d106a1606a138bd88a8b48c41d186d70aea1a7c1f88bd317a22cf433485450b0214149308559038212cc2eb868914c620f43ce809906b23f8440dc2b727f116065dc8661171213ec8c045458dae1a942f885f31712298c2828544874715d491883a30b022d145a18b3b0cd248c459c84f90bde198434f90b08b0317bc330869f1ffa0fc42c08bbf17be2f2428784f9209621144218bd70fc23ef49938f3308ee4ff458545818ace17bc7fe83f10b024f0c40d8bcb0cd246367e6820913f1206e2b385ef0cc21a7c27c916922420a8c8c0881aa2070cfc8c6481b8cc221143f088170f321f4c8098593216218d440d84db0a1a181a40dc81f0f1e206c39786350c6e19b426d84e105e6440c8698356a787159c2f78bc10cd24a767e6820913ed458e2f7929d266516062f786610d3e16049f48bd9178a19a428784f927e6213425c84b5067e265c5b593c3160d16062f78bb717822eec2c085fd209614cc89043a3a46215d48b1869f1ffa2ee45e98bd1167a2f0c28784f928b62f34a4285f314c60e8c0199482a90b19a433093f30d7212e425a833f132a2da49e18b04a9072ee427c8ffd07463d1400e85bf0759516e9188bb907e2412ca3185f310aa216c53187750fb61e749bed45b26fa520615b942ca2c70fc48b154518d0251da8b1d1630bde51445df8bdf1792143c27c904b28c351f45eb54518bde51449f5946128fb19842f7869f0faa20042df93e326660824960546189f613e45c353eb970a2edc9f58bc0a8a317bc330932b27d22f645c58bc527d713f4a1253e98bde1a7c335868b1066204c40b941509f22f2a995cb85176e2f045dd84fd27f5458e5dc8bd317a22f0c5c484f928c115d655b932b0dae15d48b18f2f156615a41f885ef284e20cc40985d30bf645522bad32b0dae15d48b1d47d156115d655b8ab924624cac36b85750a0a49842ac81c10966458c7f0809928dd458e54693f9056e435e86b922e8b0317bc8b194148aeb159c55c923126562adc8d18aad1ffa0fc420884131542030c018838309f64fec55985750d0251422bac6d70aea1ab42df8559152e12cc1c78580a65748c49959231155a2abc27c83f11572143c9f49481270e28942f993eaa9030fc455085f127d716dc8258ab2a7d32abc9188aad1572143c27c91a30d3e0fc455885ef1be24fa4422825505ca1f849f5833ca09750548259462a657490c995547f8bee205aa3ec66528e151ee36592310d8a490c22d8410934f083c10489a6a68f0e0c9a352438a12490a81ac50920694cae9958410a8f33fcc9995477848216d29a3d3470992129a8f6c57123d951763be945ca8eb17d4a1254738cca370aa38c5070d5d51be20a8fe1003e037c9aa818128db192c19b546b8ffe1e6aa34c5670412160aa33c0570759476628385588a8b15142ac8f4501320ddc148805723b15196284922ca6d74daca0a54638bfa19bc35a54618be250929c3d231270e151404c821505213d2616e8f48a8bf081c7e6545d8c6e0bc2a2dc545264951662f894369d170954745540da816503420a5457841e4f8aa2ac5050ab140c65338ab5179e2f545848bdb041e19cc8185453840a27eaa28c4b1094e130c098544f85ca49ac33c83211bb60c524dcc2091371513633c83210629512e10289fea89317cc2b3820f0ba649742cb5447961628d45828b070be6159c1079442a88b1594a21c66b1f99510616e86730c85) (q (ReplayFast.packedGroup 6 0x52827f8c6611fe14fde9fb92f0a6171984179930b0efa404c318883d0fa62f847dd94a2a6171984179930b20262f843e994a58d421a7c5f75217907a485aa51c4fd09f22bdaa50c6cf202a0ce4a4fc2b30d815276172867f270f4e1c18e549b821641440e353bd8cca4ef2a41c3f3290543f625b90fca933199417585710cb12ed65da85f10be629725daca850bf22ed2a4bc469266d50d625b9434a92b198427e9064a927524c2f885f314b5524e54185f9176552460ec8366a91f1a14723548d85b60bc29cad3950d6d522e10282f0a91305a412a862ca90f030480a54858cca3f52a41c4f90d3e210c3ec87d510223d6499381690c7a17649acc25506711d969ac8764a8fb1a743508bf0a60319843e987d520261d7417a827f010a4c02a3dc205283551be33693f2a8d313e45de542b8d9250aaa30c6690cda2c9aa2dd0a928a33f34419863f2701512631b93aca4af083c92b543d89fa13e45cb5425950a17dc6055421a60a4992a06c5f71fb1500e27e84f9172926c6107820913612f865f084fb09f22e825f0cbe109fa2e629fec32d06c94fee2878f329fb3083c7ec538f841e08244db53879bb60cd2858c66d21614dfe56184f915954df632e90589d031b647404b9ba6fa13e427e8b9aa6fb2e8c27d8be2a65711a42a052db89f213f459849af841e26ba94dc6d71fa94a0e19c825522d1482e32e9208a18f195419a50319f961a2226dc10726050e8e1028a0c870b0cfc7dd91b9106214d47de882683f707ec1d183850b862f6a1c2d231070a0e8c26d940b082a03140fd8a670b6e2f543328ab5206251ec916920b17ba10c415b8d6b13fe49ac10290c704562c22818c1fb24620e8c2db8bd50cd6136c5de8ffd07e22d04a0686d70d962f1c5ee850f20622c24921c33f27a940c6172881b106a1a2425984b926fe266240dc7dd1eb21dee0b4833689b70e8c1c2923103f62ef49c3947309f22f1a1d1c3850bae07ec5e78ab50cc248c45de86a107e20e8c533820f0bee136c36c947b1d022f745e384f90fa6211480987e127664c9a26dc1fb179e0e8c53385f7156a2f6c9188b4109b62f743658f2f27ea40c226dca670bee2ef4350866909b613dc27c8bc70dae49842ac881b28dd136e334866121610e8e0fd8bdb070a48c45de92430a124a0c5ee8b410cd20e8c27c8bc70dae49842ac81c109664e3c3bd862a874707ec1c2924317ba19a4345883d0f3a20cc3ed877503f62ad4918838525062d045de83f126f90e16918841309b6502c0fd8b8d09b6299c2fc8ab524622ef427d8413070a0e0c3508bcf041e0e8c5ed854516123f663309256874707ec26d8a67156a2e342fc9231177a13ec35083a289b748c40fd8bbd171a13ec2098377070a0e0c208845b0d422ad41f88fd9179e170c2db859117b62f540ff866b0d1620cc3ba87db28360bc458486410c5e136c5ee94730a1e2f1a7ecd195168219842fa83a317b61b4496d85450c562f7458482b71d7b0cfc7ec43a38cc21f4c41a942717aa3cbc8548bdc83f70e8c0fd85d78cc61b447ea43a383f648c41f884110826116c96d8033003e16f42e185d70b92465411083a30822104c1c1837708b60e142de8545018a00cc12485c9232a09b433085c323da4b6c368869f07e23af4995936b0ad219bca0a904b102a0cd416d8e8125354dae5dd84fb17154a6e40c84d125353af65e98b9114d62c345b88bd914060e3c107822b1d794cae330869f2656505c9b553eb9786298471f89f8a6d719845e6945714c94cae3308bd328ae29aa2ebd231082207ec2098383070a175a94dd32b1771200e5e084fb1721175e2a285bd25b61b4433183f10d5e4fe427b82b70b920e8c283866123da1a7c2eb88030fa63f64809833f28362f4c1048a0290072cbc59f8b3d1652200c59d51ed8be217bc5c445458cc60b9433c865887472ae45588aa128062acc54b9415071e4f620fdd23107461b640fd86651faa1512888d013283535ae8f6826c8aeb2ab455c8a25155e2acc2f985748a8b1044209845b232a502a0fdc3a30db248c42a28d6b0cc24a0c74081fb177e2f445348bc90ddf13e4a2b41fba4621b6494181fb08b6105401986ef05660cd43258fd48ddf09b4935911109ee48b432586eea223198434f91108ddf09b419a41fba4621b649418e8128f63ff41f88ddf056e0b3c0fd86a509ee48b48048fd70c96191494d86ef06694cfe58084f916051bbe12a8ddb0dde16d441988d50bad4a6e93582550dde20cc94d868ea47f297c27c8a6083f7198434f81fb22234444336868b10661ff491f85f3102d48fe53189ad1c2b17bca3446ef90261d8c9028a6313f617cc102827c83f71a7c7fe83f124d64dc412a826d1bb605a40fd8fd50c8a16d43778e150be618b26b5c3a328f61b6491883f1155a468c55b8ab9156217bc7408aaf09f2143c8258ab30b7e2a5c25a933e8a8b0e8ca3d92311ffa0fc42088413018a116c019801f070a0ddc8ca826d24d615146b58bbf17a22e3c27d919514d23a2e33094569ad71b6474083f1018a116c93585450166465404d82211ad619b422d926b018a0fc4a2891951d153bd610794529ad72c145868af516022c0c51a820f0a1e3c1477a84231ad544463308b0528ae28d2745c661281e1a7c34588330eea1bbc70a9111284138565318a6b247e2992377cbb91782) (ReplayFast.packedGroup 6 0x84a6586630bbe1b246f88a9d28f22ad49ac86390c762bc41c7938d14e6083c2c353598cbe198c2ef9358a8f3197c3508ab526b31f4c80987ff15f60e3c9bc8a6695f72964a0e8afa953b197c54e86a126ce2dda6f8c0212996198c2ef8df126b20e3c34f865f28f143e61c789a71e6937c601085c91be2197c87c9457148943e69b38a989be31a7c32f94cb0cc6177c6f8935908d20e3c1f990f8a6b31a7c32f87d320262a8457a941d149d37c634f865f2996198c2ef88430fa6404ca6783f31f8637c40b4935893cb1f4c809941b040a279252acaf914aa53343e94af1a6ce2e5a54ecaf11496495c54e54cf94862b9ca0e8a94a99b27bc809947aa997503ca0854c98cbe4f8a7e1c7d9100e3f0aa63c4ab095a117429754c5832a065ca61c04d022552f625b8b6e9ad725b454b84b71ad552be2fd8f14a7bf11fc9ef54ad88fe0f041c354ab88b21042a4ec47f0cb115d655a83f30b7a15d2a49c051033150ae5b2899108d250d257bca5115ee506c10289ec9f870fcc7e184df0c7a142c2e985fb285540fe281925a9777015c81f83a8885f297c5dd8b3927da40f2010c5c3004109d613a842e8bbf1b24172949d24d64fd478a85df09364f7a15dc2bf057644eaa09c2bd272d11ae27e8aa080430084a09846a981b1a7434f8c0ca82705ec2819231066e195c27a940b266f1164207530b9542520c55c50af85ba3fc25f0c129293911ae2e2846a976b0c7c91e4a2d8a161b0a317c1c306b111ae2358ab708d600843178aaf295228b411d94af234642bc7dd8a8888d718bc010846a929305cc0c1901088d72f845da94b51bb6198442287c528262c2c5df8b6f17b629a449a8b8f05ba11a41f99337085a0e441c58949096e080633086a70efa3fc4178820104ea18b4075871f08d525265df94b50cc2376c4228b8f17b60fcc3e2842d010a2c2c16e86a70efa25240e0941b261609d4083862d02d2064aa09cbb5296a376c33088171066504c25a88d515d1504e3308817106651bc81990b18b6e2c1a5f0cbb5296a376c3308bc921622c0a5dacbb50bf217c45334bb5971a17cc527462f80422ed411d8be126e249ac0b4862f0a1635ae5508a97155a2ad4a598aae97c32ed40108be0945b504ca558a2c97c32a845568ab507e616dc2ba4bb580422ed45f0462f8c5e0acc6b55489832a066406f809aa19b04a48664be1a94a2f84a498bbf17b62e3c1f9944ba6e252249354d6b9ad609b4a1fc01d00660ea25dacbb524d61994a61949c976b4dc4010816924d60954a1f94b505ca52b4a258bb4a95b52d433094ad1bb62e445e094bd17b9530e33f82e50d964fd49ad85df2983126c32c543fa96a376c5c38bb7178e50fca5ec3f30c5952d6a5a84fd09f22e12a5acb8709f62edaa56d065096a2d645b2948316d952665ac84fd16cd51f634f947ca42f485c3be82f10c7618dc904544b8cd219848549373106620c441a8df30eea1f6c7de943f0a1e206c26e86b50c82173c178944b14cd50fe5c385f1178d501e2878a3c90e3016c98a806302ba21c29b3c5272461008601091938a124ef26edc6a10d3e2ef24d0c509012a464a4becbcb096a2dc24b4c2eb066923de16e866d05fd008601085090cca48b20b0c655066d008647b839f074a05840104581a15216020fec1fd167525764fb84f913f1008619b833900420baca56487f857a0d5211dcab7155e12d454b41fd896a2ca20b0c17302f601fca4288f7074a0e841cf85090cca162c311862903fa368c297843b017e06140c0927902c20ca4198868502521964243815e82c301fc0b9817b0a5e02fc93c845d0882058432c8ddb091e128c43f816712b9058624d848702c208ec4aecdad280e266a11dce2f1b5a3a547c38f4d1f1e3df40d080d907b20a7471a41fda90a188c284866511ee163c2c5807f074a0e841cf81fb0876023c0c2818104760ca419882e50d0a04a432c815f0912118c6ed82e502e601fc0fe91291d4108eea4288f7074214240fd843b0302061431486230b1e162c0bb817300fe0e941cf936709664a4c0b392791d4225746d6813104761a1424e94988477023c0b9807f08c652f411d81fc92bb501c4d0897d12ba50fc4b45407932612d44c053678a1210ec0c0808f290a18a42db862302e601fca5a8ddb26ce194419a94ad03fa118c24984a510fd4d9e0bb807f29324d9ca038ea0a96b142421d8181011e18a4311817300fe195c6ed8335295a07f4231849d091221fa47bc509298210fc03e8095086e502ca5a833b0caa0bac47b54c18a1253046d18436a98314240fd8436a90f02d4a4354bf80c621c2a5ec08f24b2118c063402180fe00847cf4ddb80ba376c133d279066907f601281fd04ce031aa5dc4f9177d52b6a568ea0a97301fc7cf54b780fe0cda3a6ce2f1e463d346e98f69054a0bec09b80d50e9921fe7178f231e9a3a5443f8f68964b19a4336866b164952d66b580bd04ce3a82a59c3f308d21fbaa58c41108b2116ca1554af8d421a7c55f47ef89f215043f784de9d1f02ec2978e8ea95b02f413654ab8bf22aa2a54c4fd09f22a8a7cfc3370672020493c4f9d80fe020419c4ea1a4f200d40bb83369d3b3a747ce853f1d413a7629c85371d393a7e74f8f9b0a763e7a93cc2eb24f1529e03f807d03313cae74f8f9f1e56528e0d293b8a9430ce419b80810ca2))))) (q (q (q (ReplayFast.packedGroup 6 0x1944176922109ea45642928529202a02f40588391085e103c9f8801f2912026c0cb815715dd2a0e2fb85ef15051bbe32f8201133e2f2454d8a6917b62e5455b8b9b16164dc40bd86ef177d2e6e107865f181a0b745cd8aa9177d2e6e16e817b0a060cdc19c864b04aa37c427e9465171d2e561008bc9156e2e6c5df84f917292e6e100899f181a2f7c55b8b4317b6159c534817b17364dc45854b9b841e197ca0e82dd0ce235ac3b986430a1611dc9104b9594d23a2c5ed499f933e00845e18b95133e00845cd936713c92e6e5318bcf0be61a7c32e87d3106a2ac45cd8b0517c2265425c868e973719745e7869f14c617cc3e9901328a6506a5cac99f040200845e8499f933e2f1c2b38a9b14c22e54557820f0f0e510c5e24b95933e08045e44b758cbe41625a3c0dd08dd2b6636586c0876f20041db499fa6ce08040108ad91bb62a6c32f899f247e205c41994270f0e29924cfcddb15362d1c27c895328d2083c2ef8b0117c2264425c899f26d12d1e6ed8a9b0cbe2d1c5f0926b04aa210c4038b570bf6175455a8999041e12e490b4b578d964d6a5a3ca9b168e2a245848787288d2d1e32f87d3202650a4a0e878715652c9e9ec85d4963f081c525ca4b0d1d2bee06e829d1fa12b669b38ddb153608045348bdb177e2adc10784f90cbe1f4c3ea90130ffe1d74a0d8f3516160e24935944b04aa0fc41f98e89171e02144714acf8cda3d22554c4f926352a6e2fb85ef14cd2a1612a827c94af1a24525cfcb25f9292630b900f137352440634201937208040108bc2937308045e385d7207e0804530865f0d3e17bca5a87d510022e1c557820f0b923cd41c78b66936b02546b847bf81064422217c50302f6100452492788723078ca62420180420e445e78391004210bc36a82010cc626d481f8ab117a619845dc94830bae2e221c8c42f289e1b541008663004240fca3e89b914960e443df8a570bae50f252bc65f289e1f4c8098b09283a299a1c8c3910ed313dc92d43918bde197c3e98769290617bc2eb83908ed3297c3b48b00949740fc52b8a4b1569295e2eb94a8949717bc4dc903f0cbe292ca4185d71541292e51394c9040e27024dcc201207e51f432f8021085e513c4dc8a4b284a2fc45428b2709f2495a525c5ef0cbe1a6c3e98b0d05ba4c642bac20f0ae926e632f8ad914624dfc4e4820727c526d67ea940e935f08244d747bf9faa50423b4c20f22211a6e27c8bc08aeb26e4518442f8402008454d947d0bae532c21794030aea1a6c5e9850f0ed21efc5678a7d0cc2205c42a8f33163e0b9419a8255142a081415e8fc88f7f143c1f99483209619842de8acc8ed3143c5d38aa50cc2205c42a94630b7a2e9234dc6772806532c5f58a6f17ce2e5455d86610da217245ba84690f7e13242de869b17ca0c8c81e833f162115d65aa8b57166a2d1ca418661152110be01085d72996080454d947d0cbe10bc27c901d0faa20042ba87692906172455a8a57149626d41c782090b11295e2e490f916d91da627c865f0d4e1df43b48a571552296457d82e5066a27c412a8b9a94af143c27c865f102e2154a3190fd0b7a295a87ec65f09f2515c32f930a8aeb10bc27c865f04022a6ca3e80210bae532c3ea8801172215d456c8a850b922e0c87cc38f26f115d61008a6b085e08042eb8021299613e454d865f28fa1f544008b910b9215d45b8820f071e3cd280ec0210402175c217865f29962d14597948316812e6e10782bd04f92d2ea468336957f0b6c19b442f9536297c54d820128fa175c01094cb203a13f432f87d5100210bc55f820f0b922ddc1c78588885f2a6c100947d0bae0084a658b4b1736407427e865f0da2172487c84c90b7a4b4c191842ea1f313f432f947d285540765cb8a51154652d47454b4b8cbe4b6c5478b31169617243ea8b2b100243e25cdc65f17362fc453a94571585209631a88249f87499c2a14df1841e4c026b5cf330ecb4074a0d45d58ace175213fc20f0eca09fa578c20f04fe295497e4a9b82f6140c54d867722b248c423e852509ea0cdc9f8840f05da007c80a94890162044c04d84c9032e2bbe0a484ac9537140c0bd9159246211f4294850b23fa0464200833724f2025480a8a492512065a35cc66f0d7129563b488049493044404a81988403198c3648fd50401279627c8bb8933f1ff4330820f102e4bf4a34495389f22ab23e2c20712a51efe4cf8be70d3e50d22efd41b260a4bf22c3d3ad25f910b6350869f17cd10a63ea856725c90e2e115859c8403198c2ef86750042532c2e4820129424bc40b4817b1e2a142c2fd8f29296a0e2c55a8661171a2db44cc8ddb08d243f21c5d4b529960e2c5588429132a2e245dc84b7296510a6330869f16be2dd47e188428717197c34f838b1ad60e44234838f0852297c92b8b0088530fcc7e187bf08510e4632f8af524ae293a1c5c65f16ca2d641f9912084030084a6586630bbe161c1008acf174e29f458f84fd07161a849b38be6871719843e990132836081450a42018b0e1724010820126ce500a100c6630bbe1a7c4f294cb15622cf4524820126ce2ee2100c6610d3e11a4a1a88450f8a210c1f98fc3085210b403b839107161a7c5318b0505ba0802524c661299629524f2d4cb15362d7c5248aef0cc213f44f245878d92198c9cc8586953b4c1c17845878b92) (ReplayFast.packedGroup 6 0x499a41fce311e4a3a5c799883ea54f060407f815c965720cc41d87db0fea3d642a08b2b08d22cc28d3c9cf0a1e27424bec97d17bd2ffe094942f095e11fc1e64bed95922b0428791a68d771aec9538bed0a1e2ffa980c127037d40de3429036a5fb35ec98b8f6ea5cb4b943478bdea5cb20ec3fa8b7117224cac5e552db81324c32189c12906254a766e58d82a49b493426641fd83fa2d0a591c66f16453d2e7b48f4d06a63a52743d3831e2139667888e591d0e3d2c7668f47269a06a406d93b8a513015408952679dc23c947bf8f89007a4e0c1825257a1fa2d0a80bc67127560cfc80b52238f06215a90fc0fb01fa196290bc0b30186078a8fec1d3274d47360cb81570331472628184eea38711fc1c347658eca4eaa8d8c22b2005469e55c90fd156d46362878bbea303284c1158bfea2d302340cb5159890a13c253cca7921fa200a888c56d04ca179c33286230c4a1abc147910983120ce287ed1a7278143e6132926a90530cfc41450b98a0e480a849c017004e017c1d783ee947b0d5c51e43fb84ea12cc01085070dae3f542b185590c960e4419b818108763f841fd8feca0bb0cfc424504b948a12ec4b2503d96da12ec4cc501d895a46c42535015a95607ea7a4c567265922f603188bc94af095452b4ba582f613d252bc3f10bb107462ac85630a4207422e9c5670ba514ce6e1802084eb09d45d28a5715362f7453386690a662ad25cac1d71505295e2b385ef174a09d452b8a6b172a289252bc2750ace17bc7a4827514ae2ae27ecc50b26613d2610783b689bb19f426e4f358d3a1a7c5ee4f2f867e0d5213ac0210a0e09d432592389d17132c9234df18a3e3cba5f8c20f28752a0e25f924684eb2a0c5f88021299629a45c78bdb155229e45548bbf07e6159c34f865f1be22dbc1c787d522d220043e182751e6937c65548bbf07e6197c28384bf15e22f7c89085fd0b7e2f5a578c6cd23992aa628c923095072fc41c88bdb14d22a0c0108ab7155202149cd8af097e300845f0c50724b52e968dd802096eb50e45124b198efa4eca563c173290d295652a828095533fa40fd84591fc129e65df84fb171d267e0b983368b830e3c2e0492d8c2e1b02377c5210d8913763668507243e1afa1c2d49f0669026e36685070a36488a010c3850042026c5e14201870a008404d8bf70d3e29dc2f9820117f2267c5fd80bd8cba460204dc021070a2f3c05e84fd125a192c04d8385004229e205ec021013624b432584dd0dde19741c2899f17a602f45dc948314f351945c440bd933e008404d892d0c96137417282ed0ca20b6c32b86ef0d3e0e140bd8503246213d4285948707e202f425984b509722ac45ba81d521723fc205ec021070a1bbc4cf892d17a648c4285850322b219a434486570a0605ec27a82ed10761fd42a181c106724054a628197017a2e9253ac6d906cd24b61c2802114ea267c377865d070a00845e98a630be64dca26ed465281d026e37783850042267c49682e501361a7c4f284dc925b24b41c2802114eb0e444f2492d933e1bbc1c28021072229d449686850d3e29e425c899502524e1a53cc65d20ba19745698a81242e081450c4a758d3e137626e892d8be6298a26ec65d102e21545828bd3167a4fec5dc43858402137416d82e5070a24b45638c0114f22c641079092925b2aa4377899f070a2f2c33485670bde4632217d3cb16050e161c284dd05ca195c4cf86ef14ea12e44cc8ab5153624c45848bdd125a299c34e8fd909ee51a427e817b09ea10bc5c64a7589ba0b943778385133e51845f08a7497d7140c9164be196124e845334ba5885e3aa253ac38515691a6e2878bea870b2aa453a83850dde159c2f784dd05ca192c4cf869b14d62e56334914f13591a6e2b385ef0d3e1a6c334914f139a3f64a3294b48d371a6c7ec8b0c95531bbc4cf8aa91449295e3348a57137d0da636c900f06d12dd60988981133a12b482591c895532ae43348df094eb1374281864b245a0e1626e809b0dde17bc172899f16ea2aa41c284f914d6143c51d93e714690e161c28a7495532dd44cf84dd01361bbc2f7869f05ca0b6c32f820f15520e1434d8ba496eb137404d8953133e1bbc2f782e5155a2ae45468a890a1e4f9a469c5d311a6137a565d4490b05137656584dd16ea29e410785f70dde267c601866928b52dd626e8acb133e1bbc5e585ef0ace19a44d88fcc9597137456384dd14522dd4565866917e2270a565c4dd133e2b2a5bac4dd04022b2226ecbe109f22dd47458b950a1e299c350865f0bee1372745c6ef16ea2f8427c85ef0ace2e54334850f229e26b42f786a10cbe137610787d3108a404c3f0833705e205a432084dc9d131f4439f4df197e226fa3bdc8330fb61dec26e4a578bde081c52b4bf18ace17bca2f4beb8db220ec3fa854303824ff25bacab50bde2dd45f084f90d42197c1008b950476143c40b885528c62f9e2df8ab296eb2ad45f086ef09f21a842f78b7490a319a442843b7876e160a5f0c6ef172a0e445568a5f0cd217dc5de856725392e9e33485f70a67083ca2d438594be1a741078ba5070a4cfc59c85331ad52e962fb8fd916012e6e2f78a56870b13e499f838516712e56377899f07221a6c32e8a6b17ba515c55c46ef840200843778bd095df09541b382b723860bc21c8c17b066d026e281817b0cae)) (q (ReplayFast.packedGroup 6 0x416a1f2c31f02660d44259815307ca2f7c5e5868f169e20c43bf8ab9161a221c0d888f713ae303459149d785520d2c30288210f2523de0d8872915ee1e44154834a910f0b7447b92d9035e221c39a8daf0a763762443c72915ee1fac153860487cb04cc1f28bc90d3a19a434488330fb62c0c4eb888709be29b45c985f92411221e1a386b31a960bec4438dc69a97352c7268e0b1bfe38646a1c0d12771275e9ea89d7035e221c6d78d331b6a36fc5f6c0cd2771275e6a18df71c22380c71b80d12945221e0d7888687cb04cc1a883e514d2286c6fe8bed231a3c3410289d69bfb1acc3da87f10f821f6c26f8b79292e2e6250dca1b0a1e2b045bc8a0b173208142348ee894373bb47968f99049a286a1f2c13306a219a4344883b106a1fd440d83e50f6a43f40d88af71646047c606c73505f6371a591ce4d0a7637fa57bd0811fea1cec5918eb31f5a3ab23dac2a90d66150c2a081a301b6071439d87370e7a42043da811d00121fda3dacfad1c890f9655688490cd21a24418877f10721ed441987750d3a0f949048a518bf22bda1f2ca3714a2291c53888f708d216641f24baf8ada179c2f5860d1663502c2064ad785a60a4a56ac137028237f20b0cad502c21994916818928ca063c56b4b2381a6071256bc6d9066e0d9c32a82d301c24b0c2c84ad582c21994916818921b60ce2509ca7b1426081456449738ba20962438c3830819108658184b515d10c165a1833f16150586182936f0cca370c0b08871050e10840c0833890e319946e1830526de024c03e85910caa15bc2b8833702f605dc7474421847625f425991110132468c0ff828724d60ca419c817302f605dc0c2930b296a499c81e813121524dcc6d688330be21dd4a0d897282c30584210483f8a1e2cc20b0c30526de060441f81610b2120fe0c0828706711086182936f012619946e185b700fa10842c886530caa15bc2b8883f10e20a149648ad5254e3d3a56ac65526360ca2438c28b067618a40c486ae907f024c137883f1d2a3e1c95080d310e206440c286af067639943148623259201dc0cf8f4d1f1e3a1c14e84491fa121c674a81671ba605044c0483f80fa0cc4194883f021e44a401a483f9c0a057c02d803488430c149b79111012619946e1807d042a0a1c2c68421099a49ac19493a110e10bd65ef883f0a1612344b588550eea0bd454f8ad51f022b5a4b5d01f104e2c8a41fcc0d03f61584a5a8b43156e0bd47f887730eea3ef43cc86bb06aa20fc95685fd0be22eba438c87126b6057401a84951f7e122c0fd8386921317f44844421850e02649d393991ee63a547c392a102ce374c0a0897f130a25ac4c5898d084252529d3c2872743061419c539b9e9a093c7915399a4d60ca29b7c6651b8600842b68591009e086486d8fff0bce062439351a38cc2468a9aac181030a059a96ec45d07994aae18e832882e305c40ca81b5020949363b9877d0efe20f48548b0b248b19c49224a3f93b60814a038a3ea393272415e8a3095bf2b742878ade9d1f02e474780349f1b140c8e44f699ed23e343598f8ea39312140bc91c9266e13d28e4c503239213c42078179017144260ba84f0a02f1aac28193f908213df63328f678e4e48da7a7c0351cb3018c743889a860b16dc18249d79ab628021bcc8350d122f7a182c6651b860c14010856d24b217ac91b85fb0c1a014486d86230c4a1c9c8df948526aa140c0c8818f03120ea405783790a5e3d3c19b92c905b6194417289d71d0e12c408a8e5914053d3e1bc833106520b94926837b061e057a72cd1a7202e276a182d1110cca163c1824dd58cd24b7491749d79baa3d3a4eac191031e059a182c0510132396418292ab221246ba182c05101320ea41bc8375004e023492c8dc300fa0a2c315825f25921aac4eb837b1ece4dbc7438685060a07f44be833702e64c2c063926708c6142c4ea43059e463df47c78f871dbe166401e8304a6df0cc4880d0cd06513d9e046807d091e118c4cf80c693af2e94964865105ca0ccc1948e8714063d9c5f181fd094e142c50089d5a7aa43f419f89d50bfa275a7b3c4b31ece065488084b10a1628046ad89fd0bfa27fa7b3c4cd096652d40e081510962142c500922f1ab620ec3fa8543141e17f45084e5980a202641d4837906ea00cc6e185fb0c4a1c9c98b828b0a0606440c78189227a118472c936f066d396625984cd249a04cc1948e591d0e375450191a713b60cfc4148f6713bb279c509846913e5276e4ee850f13b54e0e01d806c8f7b17443de52a7899a049408792a702093a1e74393831d71094e1028252a70f1a141bd531ba19a1332904c65d164a4822173c2e726354dfe1848658a6f31a1409494c7095a030c1e65369892e3dae24586589d2f03a48614e058246057a6eacee11baa3a5c7b58e871c094d6e092815ca6b302c405986209ebf3c2c7af8f3f1f6e037475f532ba096499a743c2511d0d4c6e1748034a633018c44d5317856a090a986c98109722d9a985c181030a057c0b3812906514c1e0e184fd1f2311a42a44e319e4a3dfc7188f90a60b04c425752e58662280c791824d1dbd499e4cd94bd17912f8e7c38f851e463da47be8f8f1cca0a9c2cc81a90dd92e8e9cb8b0a969f25f49724b4d969e17f45a64ae597460fcc5f14ae395ca17f45714f8b9f161acc7b34e318b32) (q (ReplayFast.packedGroup 6 0x66c0cc83330382078c86686690d3a52d4347883d0f3a20cc3ba8835085e206c5cc8a3714a246e486289ba946f28dc19f8a3c973319a434e94b5151a294451d49db8b22502402a819b03320ccc0e081e3219a0ca47438e31234e46e44ed4b93815602dc16c4b4b9b360c5256ac2e7157d05e60bc9158957f11f499a4a4d818a2e4a51fc2ab055e179a35dc1cd040319948d741cd8a0e1aec4be81c50402060c3558a4d004207f40e08ad50b6e18ac2fd860f147e499c9e681d3039a3e740634a3f896642a487e8d5d107a142c3ce8bff265643144fc84b513c11aee51f82010306071428385030d562e640e085b717be18ac2fd8b430d764dc418246bba2721aea526d01905560ce251fc507004208040c185090a0e140c27b86ab038a2ebc134901915aa2cc491b85fb0b6e1a3c41e879d03824b2451f8a4d03fe2d2c1ac91c9157e4dea5a5c68f107a1e7487e8829066e0b6c172937b234e431450f4a4d8d1e20f43ce883b0fea07045a58a03179643142a48a5d08d229325a5d0fd10520cdc17283291d0e469a51fc68f10661dd45a29257151a28fc5a5420189ee141c10085b70a0614246d38baf25923624a474da789ee141c10085030a122ebc13486ab17322b540b08daf181a369c0298173032536be0e284f70a06141c28486ab173208042db8ad5166248dc2fd8dbf175e36240b08dae9b7f468c0fe897d0476357434e830514d22c2c35d82dd10aa216c3ba88170f3a50cc1784dafa592141c2818daf1d0e280a6d7cdaf060a29a46d9cf471af209dc76a4daf9ab6142c6ad8daf1052469c581934d0a1e0af451b4daf951a2b7c51f93ca9b4f2ebc0408c0d002e03940634d899b120b9427b85070402140c2db8509175e4b240e28d9ba19a0cc26c4c1c506511fbe5e48bbf0a1e1fba6aed05d0841352e9e888eb279a018c424833f11b5350e0609060981b43645d74b99838a140c28484f70a0e08045cc8baf05560b6405990d9003e10343129236973315b42c88625246e179c1bb82ab081a2e4e05982d8838b19946e181c496c701147ad41c58db219940e286ae96270b4c1b14aefa7362802561cf231e9a093c50141c5838a07540c181cf0a062b0a56ac60d27f248da561d371099a0cdc32b865105da04c4a634a6d9b063e1c7b992a108462d8a4b5c1b901fe04c23dac6250bcd071636c81c505a60d9a187d18d1b323ebc7ab8fb4838b0c3c0b081c512fa1ed4933865d265613dc100856d0a12140c36c8baf21b207bc029819306660d9c31290a926e64a7c41a85f91be60fc440d8b868f6b12cc27b82010ada142428181ff0db208ec5d790d903de014c2db819302be05a4199811502520d9c312929f07e213845348b0b05ba2bbc17885f90ee62e645d087d91eb1138657b8bec838b071427b82010ada1424281830f03fe1b640b091a325f22ebc12a90d903de005c02b8053032605a4199836506ce252419682b70c4a4a7c1f884571b4613843da8bc089c3468c26684e1179246346f58fb51b323ebc75a81411ead138691788330fb625ac5db941909c125ae9178835103637cc9b941c589ee08042b685090a060c3c0ff86d902c2468c5d78255010243640f7801700ae014c2db819302d20ccc1b2836712920c7c15b862508824a7c1f884571b4607145ef87b515864f2c58947b597223f2453541c5863e04cc1a88a6d17922efc2878f590fde2c2c3f087db10b21fc44b58543068e036c0e287390e061ed46f58d991f5e108c6d247b5979204cc0a98bbf0a1e3d6458587e10fb619c442c87f10d6a1ed44b54a6d8d3a0c7c334922f106620d43ba8a6d085f10bc5574a6d9036297c5568a5194a2482a187c6d90cca0c3c3574a1386ee00d2187c16115ae13dc2818509061e07540ec818313ae073c2db820126e215b45d7859101024b2413490010262284c26692371fb6502c2068459095d284e30686251cb2031a4ebd371065923de209856f0f830ddc2c8430f8db20c3c1b243e5803a00cca04430fa346142428184f702c22b5c2db86d906a2199410085cd0ada16441c48baf25920f94266832d05ca4dc40b4818706ce189491b83f11fb6502c6d183a9081a00dc220830f12fa499c995932921522bdc23b883326e61f6c2fc84e117250c3e19684cd061e2f2c2668e9f14062d3c0d889d71e16093479f430f85ca23dc3e08887061e196423b8a13106642a45e44a138fb613845db488795aa36cc09d8da68f830b943e08bbf0a1e1fbc5b78469171d1f068548833106a1f0440d8b8516ca525c52f43e58b6e058456b85030a1213dc1008baf259215b42c883890b9a1b641a88133063e0d9c312923707e23f6ca0583a9081a00dc02a844108b2064c0b4833307ca057c08a888712fa08ec5368bed161629a45d08a1305ba17e45774bed8cd2108485482dd10621dfc1818b2393f208ac5e24a6d9d3a29b457b8b0b14d20d1c1a28b231aba3aac75880d107b638d2591c53f1e0a081482d4af7a15212d441a881b16c929b629c86b30a6e3aca443c8f717be2c9434488310efe2f2c55c8b0d1d3e0b745a783030362275c78588871d6d23de47b8a6d15ee06c40d18eb495ef2bdc3598d991e123ad479e8d431f692bde7858eb71e7e2fb46cd4a6d9b123bac7cd80d11e5523de74f88f71e123ad479e824d23b923de28886b31e163adc79f8887849a) (ReplayFast.packedGroup 6 0x54435781610c520a3c040825f085e05ec9188391239a065c2928651111e47f2217c1cd222240540a8842f086a05840e286650d5e085c10a84d90c520a3c9648313164a097c0ff8dc30b1a1a2c41987750a82020423193d10f822d12231d2c906262c9434587f90102118c3e0cea108fe0e1c1e391fd032e3d2c19984930cb1118ea5a808111d63a8423f8387078e47f40cb833308c513662c7842e886b073433286af038a058419482e50c520a3c96490cc885f054433281cd0d5e0584314829287cb15c41f241518a060734888901502a222f40b0842f042e085426c828f258a0c4c21a81cd02c20a3c10a8217107e4f443e044358a0e140c32a856f086a52dc747483f839a05841478215042e44440e2858d0f821fe60318d4b12124f223e0c7c1005a52e23e0cea108fe0e1c1e3912d0ef705cc19c45418476506c21044d9885e073488886ab0506163480b88bd25920c4c10a821702a2071431580810bf644f422f8d4b23863a82217c151039a141c28181610522164404082610ade10d42178e8e88c720d42318b3b1672206c287877b09b220ec3fa8541165610645974463a5fa2cba21ac6550ca605dc0878379824a04120a8c58f117a071428381cd02c20a4414992c9056e0c4c592815103fa25f4210833f086905460e2850702a222f40e6816105224b241898b250d1620f43ce82930c4a0b5415b837506ee009c888850309ee0de45a28b4f0a160d6423181c1226205cc9804379a5920c4c59282b706f210d419f8a8915ea51645844379a5920c4c592868b1066204c12a8b3f165e2ce45a083f323ed054645e81c50a0e04cc0e6826f02c219941d4821702220a4414992c9056e05444be8b4506ba0c4c59283790f360d640e0819302ba0ccc24b848b0b1619620a8c161039a0ea410b8293056e0a4496488bd038a141c334815103fa10d4189841b867e10820a8c1cd02c20ea410b82912592097c1498111006e005c00c91110a06104c45e81c50a0e13dc8d1826f0b160c4c15b86650c4a05421aec7c11dbd0546099815106ba106c3e0d29d049a3c8a20dd22f10761fd44188fbd08363ccc58185430382064c0ae833326d1106e41e879d0a16294420d8659066650b40c9441b8912122c51e435d9d72358476d8edd1dc60a9c20e874506863b520a8d00106ba142c0a88f6886bb48bc41d87f50266356c9ea8b4d15c60d1c2a181c10ff205747df8d8482a348bc2858adf14a20d7419981931f1605447159065083620fc599435d86ba1f02528c497092628f60ae846323f922f60e2832905ca199451e81cd038a0ca445e816114a202e60e68215042e44440e2832905ca52dc355866515ee120405c926b227a286a57bc1290d0a0b9428385030cb24de4747815902ee0412528c2e5052216444d092c90c9a016c18e4a3d8ade27a250dc2830c5527a6342949c93430b94a5b82910b220984329842f006a05dc087913e8fdf1fbc19448bd838a0ca433282e5270e07340e2832902c20ea410b829125921fbe17290cc8f832cec59c850f0ef507362db81cc8e4f263c270c4b9170d0e7e3078a3f0c5507363328dc303990d0655684fb15410c3e27d8b2e839b0c3c0e68161068210fc4be83410042073418781c502c20e941cf8f7d0106497c27093cd24ce49e451b92d1024a284c135833489c342a441e879d09c2065c0e088bd1f3d138604180210966368c949927913d20cd21a0c30f039a0584270817b068225f2270c0210ada066427085911ffe20b2270c02100aa3df4a0583a8868300842b681cd0cca1abc18781c502c22ebc96484e1068216440fe823b24ce188c0ff8c0d246e014c92f8b310332116419992d1219a0454585924d28350d060b081c5039a0c3c27080210ada199435782011776499c5348623246e497c598834108b2066c9688129029e0c146d944e180422ebc964856d0cca1abc27085910c46303491b805307e2497c5988199033602cc06184590666078c11d92d115ee433408a8bec89c300845d7856d0cca1abc5dd823b0c4648dc1f8925f16620d0405980c308b206640cd92d10666078c08a812909c10c3ea39830e8d7718242f3430f861e0082254cbc909fa2e3a217c11100b10c3e2178bdf085e0734187856d279a0584a428623087626842f38d91010649e41358a37006a05dc0cc819701ee03f47f184a8861f073410085b70ada10bc0e281610cca1abc31185e7246e502c18786bb0683164402a87c0861f497c1f892c90332066c0b48da302f60ccc2068bc9242e29a4099834117760c3c98d8feb060a1fbc7b08f571af10d065a18a1b060a0cfc1a0931b0e4e3d7a45ec8eb117a431498c47278d661c9a509c083142528de6d183368f831f04a04442f885e0082393cf091b3209dc7ae442f839a0584217843b085e15b40e686650e4e179c4d08403010644a44f4c26b1d4110be0e6842f28163df2217c1cd0cca10bc7b346bb80a64362217c42f166215b40e681610cca1c9c2f386bb21b2014c92749db89fa2cba35dc1cd02c21644a048055249d10be2db925f07e20714347883d0f3a20ec3fa856d039a058405980c30c1a102422c85e7296a4b242178b4517961aec6068053033607045358b91218a3e444f446bb907a1e742c8940900aa280c0cd81c1218a29aa217c56d0bce071435d81cd02c2276c0ff8c0d00a6)))) (q (q (ReplayFast.packedGroup 6 0x3a7635691fd018e03840cd43d380920f4a74ac683063918f646983f31f9e18f49c248d38be20fcc27d88d2871719cc1c54e8fa15a094a732c1b703664fda1c1c38309d2105272cc20f1595393600e91869c8b0824565437988c20de22b0c4050ac138de33e852d0d8538c60dd83369c5f11f44384e2b8a0213ba70cc53b03911db61a9829b0ed9384624593569c17143c9e04e0581d20684a4d4e038ae61aea6ffc60923d537f63568194846f0a9411b46df88a61b7a412c0cb00dd13662fd84d90d822f7a35ac50f1f7a1f6441286b4938f4e4c99049b7942e271c10789b695a308141038ad0943f287c54582051471287e1048207143d24362e8890c9b7f00f46df4df7807a01b26fac24704860c3481c4df381de05ba6f5c45909d64d726ecc4cf1ba711649ae4dc783ea45126dfc25100d536ce01c806c9b5f01e403b8d4c95f7112413b8afa9b4f1e9c3854d9b81b6462a6ccc1f5056209026c4c00d0026088a6bcc3d7233d35861bb93369abb0ad41234d4b82520592565cd4b0c662b2a6a5d4510d15312606a8e8500dd2b3e3308ace981b110c237422180ae0882604c67d0d7e149c5f6c45908192fae4b284b914c11f9628a816f0e5e1f925f1d3f90c1a17925ddc40b09dd2b7e2b3880110222b7c2c14bb385a629d25d7c057142510a632f8428974b30245d1c5f517652e66134825f00412d3e81c8244969b16b48df41cd807603ac069816f039a01b2599c1af0e692cc6225837307712cae29c81a51f491c6e01d871a824306bc09043d386da0f4c1ca48f9a3e23692475c56d0bcd225618f937690f7182c2f3486f81aa01ba436c57324311a6e32b83368a9f19dc34d88ed0cfa153c49984b30d0a4a4c2858937248623722a7c54f0cee24ca2a7c69b0046005c343854f10da21bc342832b02264c52436c69b0a9e21b4285805f00b63904475454f90da24740318b2b112a153c285805f00b62cc472088f88a9f21ec287854e912b1a14333891d0d1220f43ce86870d3602ec056805d00b604cc0e1902103c60d641958e7f1bea093c44a4b2b965621b2598c05f00b619f472089109657193c919486d90da1a6c32880bf0176017c02d867d16622cac4754b318d0a02ec436867d0cce1a244188fbd00c6194405f805f00b62cc459588da966302fc05d805f00b63ccc4888b2b9c820e44297486d8d0a1a6c43680ad0176078c3438023002e0cac8fc486d96561a6c4378851067e1a144364b2b8d0e1a6c342832b273a4c542a74b2587e2179247fc5e1081d23e628788fe8d3702fc33e80bb0d364a4c592852e8d3719dc49986670966247434480630cee19f43428b2512321a6c26388f88d3724dc27c869a964b19145f54af78cfa017c02d847d0a4e12c2577d2630b3d2b8e2f787fd1026499456fc5d503fe09541454ac38c1648da536d21904ca431a528c5b3262d28f62228fac93430a747d3492d83523122484c6cb1259238e04c88e28ba717bc2e948bd8a062e922eac5ef0ba920fe2f793328087033c02147f9819a45ba0bcc50302f11fbe33093d28f830ab483a435f8cc20d7a3abc1a90ead1c9e1549040845b197c116458d8b32421c078454187be00fc036452382763eb41ec8ff51082004400191e28903197ca3f42d185a20b2c063446389f61f4a21ac055075110be291855e884342dc345441b8c2a48721c3c521238d0de615792a486bb2db425a8bc68637374c09b8e2e861f143c413430580fa020c21e42f5a4f200d4087817709020de2100c30f1671073639786f6838b07748f341618bfa2aca0a8c421161502e62db81cd02c210d40a881c5017207340b086650d5e370c888842f042e0854314828f259208040bd8199251600c47c642018662405418294b5099a0cc42c782f482a302e428384cd038a140c27b8331039a058488890150402054414792c9060a0bd617a926715dd0c16266897d15850bd6266833123460bd481e93730be21c9a17acf851b064e6c7b9841f13d5054605c81cd02a244442819015038a141c266833104de058414192c50c4a0c1493382f4860b4b1415b81ff0c4a0bd411d81fd24d61084881897c85eb3d0c7c28f231b063e3c14f81eb0ba2457a0a8c201039a02e428384cd038a0cc4137816105221644964865505ea05449338a6c82a30cdc0c381508403073488880b9038a0584332858f20024a2428190150a0e13dc198826f05220a4c12a92c904be0bd42a092c90a0e05440c992170c42080217ac4cd12fa4b92100d2c90a0e13340a881931b1e485c0da81b7237e4b445f141518a0e13340c18333063625ac6d6835d0ff2106c0fe40b988c607340b080b9051e4b240a881c50fde0c4c5ef830514023d1c1278f188173080441f858d0c4a07140e682832222140c80a850702a22f7c9628215042e07fc3e082cd05aa4f340b080b906260c1445e802d08fe0e1c1e380c723fa05cc09381930676059408382db05e922f6a5c8ea081730714332832901720b944f4483f838a141c28187c1039a0adc0a893cd02c216442b78b4313422f7c5e48bbf0a1e2e8a3e0c58f039a05843e0842e8ff33b546bc85251b951f060e6911102c20544148825509ee140c2a0d1a317ae2e3c5df8bdb07e64ce2292c24d1e3113665eb85fd17b505460a8846382c2073421ac5090cca44aa217c201052505460e686651b86) (q (ReplayFast.packedGroup 6 0x3c60788cb50e12106465f8459197103c63a1803d049a079c10980f119f60e3445086e081e31c240788d051a42106422c8d148dbb00f40738123059a008c014912d1ffe04cc018801b005e319480a86f520ee405c1f58d090e12346422c85bf1a22090c03d83730dba32ea80bc4410cca198c1d68cff0c4a172c68d859323ca342422b845d0b5a344468c8cbb035e0a9c95a50158062006c33286631bee43c41e78cbb075a172c2d68cff20230f546844fff81ae034c644815b19c9048e099822d0cca38ec07382d3194a00f475882f90246319c7ff811b1fea1bec808806d01ae345a808c031003619941e783ad1a020f7c68b4fff835a33d2758c663205908b601180290c8a192416984b3021a30ec7588125045a44b261dc663066230ea7e7c0d723693f260868c3a9f6b42f42374faf8cca0a447d394669f5b4b2496282909f4f00cc00f92e89dbf014476f4f998d5a19941d3805708760ddc1d64f91887e308467d93f1105e107467e4f8fa0be166c7c6c01107713e2e71e8d991c053e164de89a713bd3e062fa8a4289cb2d642fa8816886310c42728dd284430eb401982209efb007401983ac972b141c5ca4f738a0e43227b4d0d1296e008432a8f46938f271c7994f67854241f27b0c65f22413d7e28387a29ebb1c148448b309eb702047a7c07f23413d1e04180810bd53cfe818883e9e7b1a947224f2d8102020c8cb4eb58a4e45ca72cc6ad0d52130c2b14ac5a19620ba514c3d9193d1e8e25f8af0897b0ffc2f2422d8956117425641d398ca318462f80d723c9058635483c3201e0d8a086c22d0966041c0868163097a04340b084b3020e191432481d31db612b41e187a28eb71ff438dd3810c7e16120e9c4bd021a12cc322864903a60f0c25646f98bea2b2a0e9c4bd096604343248645095a0f14354862b02c23b6c38d822d026600ec3eb806d0df2058411686450c960c7415a81d326791be611681330cc60ca46ae83510eb61be23ebc0d701aa335a3adc6f50dfa41dc3b88f2b18ca315462c80d7049e43ca37ccccf19660354127875b05321be225ec10d02c208b425981070c8a192476d84ad0956117425e87a30cc6199435485cb0b4a18aa3d1c6ad01c6529c322864b0cc60d6c89192aa8e3708b40b081d5021a0f3c11686630966191432484ad097a19942e585ad0c96440225ec4b3020e058a1ccc4a107dd04367568161045a053c01d8a290266041c7968ce501ae043466f8ac51d6904360b0822d029e00ec09984b30e3601b400880eb0dee1bec63987a3209e1f5c9aa83950732043425e8c1f0bea39644254f2d87c6339275accdf19ca035c03686ff0fa211cc220847308ea111c22184171e7a33a2562c14f00b604cc06b853700da33a437a84a10f5233845988ce308b23cb479f4a2982c2075c11649c38cda4b2ca0d49b993862b141038a289363015c8c783ac874726c41d18a76924304a40af44d98c7e0bc20b0c4b3045a041c0af805b02ce191433186491d6a3d1c490816109b204a41948ead024e129c4e68665160a08243318b0b0c8a192c35483671eb61b0458690a9174e20cc51a83350ffa09942cb8b0889b304a45444161896608b4083816702be3ad47a3892100b6191c322864b0cc6192417c83291d5a136455b8127094e142c4dc8ab921fa17ec19b83351b4636642f28f1302c22ad24dcc6a906ce199455889bf0c8a14ac36082d113723d6a26cc4b3045a041c0af81671d6a3d1c4908f4f0cc628043328bd10412049c17c8ead0652016c32486450966129c3318a0105f2191c32586a906ce3d6c3608337066a368c6cc85e51e2613645eb822b19813d6e332846105a2086c651853f18f13d3e259822d020e0be43318167065219b434588330eea506c5d98ef59dea19947a789ac9deb199477a492180b6045433286470c8a1aa4331864912422f245e18aaf024e04a4253832916060b7433692d7060608945918f1306ce11841688eb714c13d1e75a84b3045a041c0af805b022a059c33286a90cc60ecc7ad812702520ca47568f4717922f0c5578b030cda0b747ae83cb20213d765e28b230aca167c18186f1101d3d6e259822d020e12840af4eb589663ad27a7c20914c508b60a2822c9373081c51249978cca2f0c4fc8209155d08b61168663133508b64b6822d1e9d11ee16889b8845b255c104822d08f6265c2df86bb87c2260223dc64b288a17bc2fb899924262592116c957041211ec4cb866b045a190484a447b8966191c2df8981096a264c23d899d0cd22e9c8b189651332099435d4f4f8cca26527a6d10d16613ade2fb8e5883b73ad476d81db1d6d11ee3568af085df0ecc253401586e211ec00a422d8aca19ac345822d10660bbc3fe85849d6f1ab43548eb7018d3d2e1f083e319fd08d600982349e8f12cc6458c890a7214fc68c4f4388660eba796c45908663cb279fcf3f23f921ae0688b31083a21aa79fc6ad0332191432586a9070a368a79ecce31e5b1ab4332837726ba0ebc27594929e5706b439a4f0b8aca4b9a784c3e919bd3c1606b85409d3f00b474f44218cda1082775c52b238d3b8e25a8bc29dbf19948b04edb8c8a19240db81b509553ade28e93429d6b1ab435485629d672f1425c89969d6319143248127095606dc0af4ead8c9652da755c6450c924eba74fc6ad0cca0064041843b075d) (ReplayFast.packedGroup 6 0x199420b8cc51a0b015c1d74cc5882e04cc06b8c210832150461286f50c4a1ea432385e7185a4fc4224919d1845219e0e98171039a0a0c7d3866525c203bc07882d5059a0b4c1378d05198a108c4338c1d8cc63072662c0d70cc64b5441781330e160cc49458cc49a0b035c332866300ae0ebc20b92d5105e04cc38583312512331661d87d1026e11bc62d84412285074e0b881cd05063e9c33282d304de33140e98faf00ae0f3c1d78417184e303606592d483a7074c6064cf984de212a0e9c1cd050605c435686650cc60f3c2e586250b26380c36e8c27199210fc68d83d50546074c6844cc58cc608b2606c171181a309a660c6630662307a606c2d304de303260ec33119bd3036331884b045b04cc1988ce4839b05c4169826f183208b40e648678266212a392c663277508b60b88c19019601d414886ad0cca198c16a826f079e172c3128ca319520f7c1ec8449193a327c6e083a70b5a105c21d8c91105e115c1538701226206743fb417185121c940b8822d079e0f7c76f8c9c845b05c4392822d05120a143328093013218948b68c9d1926191c2f38ca927e21124650874586de219a0b8c6250e4a0a2464f83d9088a08b41428c9301de0b34654874513ce32842e8837302e2105c54fc7bd08dd05c633283a702e20fb42df8181031632941218c6f18660514648803b01d601b46d486f693cf014433289e68e8b0a241428c9319520a8c32385e70e4a327c1ec8445045a01e403e80ef059a0b4c64e803f06da219c6508745004e02fc7a2840e8e8b1d1422c92a490cf10645bf85d10f7b1f243dc83f68e8b329c64d866303621fdc37a88668e4b0a24651422d8512035c65140ef859a0b4c07780d3019631e485d8c1681df199433180ef045a0f3c31285cb0e4a0a2464e8ca31dbe28a2392c3cf0cca09bc36e8c9d194632a41d383e307b2105c6528c9f091a16b48b68ca719220a9c60c80370e8a069463c46dd879e1ab4323826f05063e642f38cff087e331468283d9054633ec7c885ad27e21c0465a8cfd0eaa07ac4b9422d81de03c433282cd05a609bc1168ca319fe322485d828300ae1b746138fa71c124b52116c0ef01e20b4c13787bd153e08b46428725184108b61418fa70cca198c169826f00ae0ebc20b8c0d182e08b496a4c0d8cca015c10f81ed004a0a0c07882d30dba19947d383af082e1ab433182d304de065c4258c1d183630343e58749183e18948b68329185a308c17c8f50981b3d4c2378c2b088206ec0914a9f983207360e6884a8f7b03bc3328289193a01443de89e786ee3d0a3dec0ef051232741428c9305a631e40e68ca108861ef40368003007630cc0c28c6f1f66326a3dec4430cca1bfc3e88def08de329420b838d87da0e9a077c2cd05a609bc1c4803f071a279c1448ca307be073403690990dfe1f2c07787b596fe3282077c2d305120734651828501e21f447a98ca708b203bc7a286470f6a1042077c4cf09d603bc63741cd8cc61ef2077c19f00da073437a86fb18661cb439e804d0226366c0b78ca501de053462949e784de0b4c166838d007e0e2407886ad087e279c6138c1907be0a0c36e8fa700da1bfc3e88f5318562a7c2308b7f184a1034275819696ff10646064a9f8c8e30b42f38449266e11bc20c8c2493cf03c4332866305a609bc4f383cf07be0f542e586251946346c68485930506332470182a303a74fc40e98d1093cf00fc33187251946474c382909910cf01b43dec13327751c9642586dd826605049458c3a871b00fc3318c79191242ec1ef8c1723a61c1484c806d045b04cc1988c8083a70dbc20f87bc82e3199400e91408247199416a912d226201f497140f18cc60b4c0788123021e0cc2092c62518ca31ac2248dee8247199471d8c97007a03c407b8c5b005e191432582cd04de048c09d8c8103160c5c66e8c1f0482032c0438caf0e0a093417d87491bc9048e07880f701f231cc3328e3b192e00bc1668c5b0c8a192c18b8cdd048232bc12681e70e4903c601180290d5a192c32482d5059a03c40b880c681e304940e982d30cc6048c19886651c76325c1168ce719ca035c0738031003600bc16680f0824b03fc6fe81b5004600a4896844105a6198c091833118e6339406b80e70d5a04920e9c2d30cc6048c1988c3b19ca035c07380290d5a0b5416681370282316c64080ff228631cc220812583320a146618fb319b9048e091864b0c921ab40b84123824a039c3328e3b0246008c014912d1ffe110409980310036074c6518c3318a600ec1c683cf00da1bd437f90770fa21c242378ca7082e11641d78ca1083232721c6c4410cca191432483ad193a0f7c2a086ff0fa211bc20c8ca108b2115c25841d381ce199409182cd004600a48968fff026608b4018801b005e1b74078c0f1075a110433286630c4a172c0e9838d0dea37dc878854107b232d42d68cfa871b198c33285cb0b26110483b87b7071a33041e585930c8e1914a3b82f90236028c0d781ad0c0e21444f383d910cd279e332866316fe279c1048a9e9983164c6828cc123ca16b4687438da0de41dc12691db26da33e20e9c59318d6317c0e985410b5a1bd462a906f049a4db2078c03d0882039c018801b005e1994166826f079e0fac03686f50dee1bfc83b906f0fa211bc20b83af0c4a16fc12180f118d6318462a859903a5))) (q (ReplayFast.packedGroup 6 0x27c05382a11bee11bc77441678966059c091845f0b660ad4123857f842214f67eb8e2e8a3b073c198446581aa035c711438d8e463fd483c86fb1bee027c06a80d704b23d020b3c05d016a048c1be85b3056a091c0978a51003a08b417c81ed03ca117c0e986210b9a497c2e483cf033a06dc0dd84991bea18941b383310266059c1c68c9518a6324c637872119350e363eb8df70dea1bec83b873d255e366c632416798fa059c63f827118f108f65f58a68845b0b9c9244211825e1a1425541e98a0644220e9c6cb1c6d0736284843682e305c46f4841f1a7505c621184191a71048e2d982b508be048c36586210bd607e4528412581ae44145bf4123856a16cc22f8a511c6e07e42f5862081eb14a47ed40f19f92339a077c12301ea198c1698331024a054c0778c5102b230c40748c83035a074c19482f9026618946448fff191e11240e640ef83a601e407a866305a60cc40928153026605c4077803d01a603c462e81a3054218946328c6b0892423c84c806d0a820f3c1ec8c5f1dbe3182078c0d301de074c0f482d30cc603d4198812502b204cc0b8826f034203c461e82a100f218946238c4f08921c3c8479079213209642a085d1187e279c62140f18342034c07781d303d201e4325864505a6198c07a8329066204940a9831d00ba0be4099817100fa00f4078866501d2211c3918ff50dc21bec1b5806d079e172c312823d0b5a00d4028821119e6346c6848453039908462a083d919f5074e325864505a6198c07a8329066204940a9831d02b2048c17c813302e20a14077803d0cca315c61b8c7d108e034c7fa86fb00da0f3c2e585ad19920f64663412582460b4c33180f506520be41988171050a03bc0e9821102be06140928c7118ae332c63e8db10a7e3322092c1710cc60b4c07a8331024603bc142832903a608440af818505f204cc13781e9024a059e6418c5102ce31b2092c1710cc60b4c07a8331024603bc142832903a608440af818505f2049462e8c7519ea36c429f8cf2824b03bc0f481710cc60b4c07a83310246057c0c2832905f204cc137812518ce31dc0b3c16720e1049607781e904de08b47aa875f0fa20492116c1a301de07a4169866301ea0ca417c826f02ce4aba108c2f90266052c1858c31186e30f461a80d305423afa0e9c12305a6198c07a83290662041c49041cd80f23d9a0b3c72320f23d52091c12302e103d60b880f502470a143258181067503d60b880ef01ea14c40e981331902048c0698ce518b6068404c81c72136059a091c05b01ea1ab40e9813302e20a1407786a9198632040f480d319ca157c0de81230882118422e8ceb19c207341ec86f51bed074e07a86ad0d52158c078817129860b4c6408c3b01de37f407a85310d5a1aa42af81bb0922316c0d081d300c6147409141d38282034c8c28df681eb05c407780f10cc60b4c64080d301ea530c61d8141021a339c26683cf19ca37dc0e986ff20ee1f441088f5319d108462488dcf18b5074e069803d0dea074c673814707c637da0e9c7c70dea034c33184cd079e01b47a9813b19d2124462d40f59902034c0778171050a330c0f4813301ea0934657862500ba33946758449039a1bd46fb8541079e0f640e98cde839b0a8c03c826f0eaa1fdc12c819d034a17440918ce908b2338a0b3c6651bee15041e783a719bd03d60998c8101a603bc0b88285198607a401e82b704de01ac37a86f70dfe1d5439687430fa2084c10881cd02ce041c0c28c731eaa067c82d83550f321dd417980f502d5059e6408c0f0cc6196c0b384b3045a337c2bf89971402339429e9058845b19941c641cd882e073466f89e719c63394221846f079e0f640e9cedf19c107363128ce519d60f7c88d417181de00f41698171039a035c0e9806d0dea41dc2328c1f1982198c194822d05f2304c36e815b02a6305c4238c148dbb08b4609810d185108b6331832905f233040a590cf182a08b460b446582e2074c67c422d8342047a0e9c1cd01ae05c4077803d0cc60b4c137813306623304043870521124264037824d195e18947d685ad19d6164c67084490779073633182d3045a05c4137884b184d05c607781ff052203c435686650cc60b4c13783cf0c4a172c2c98171184e346c0e68cbb00ba16b40fa8d991a120be41ea83db19fe345c1d384170876284c02a8c4719ca0cc4185815b18ca23e464441cd819600f412690ed26d905c63318665079e172c31280ef03fe0a4407882d304de035c1ef83e307b205c40e681d302660cc460e8ce719c24a2461d8495026e316a0e9c6630cca172c87881d30b5a36646858cfb19c20be41d38331061605640ad841718c2310447c8c8683a7198c6578cbd06620ca40ac815302b60be461a8c5523e631ea0e6c3d907c60f7c1e7866504de1bd437b87e30e0620bc20b846908ca10741d38cfd1a0233ec22b8fdb00be123409184cf1a06067428a41718b2633046168c23026616b460d824d21e2414c9b640ef8cca198c0b881cd03a603bc1e783df0c4a1b742e540ef83a6035c0b881cd05063e9c33292e101de0b341698867198204cc6628d0f1842150437f87d108de11042238445185637049524d0f82e207341418fa703a6219c1698cc1198a04cc06b866500ae087c0f68c1b0c4a30b4224916d08de308c3e58599211242649ba8836998b) (q (ReplayFast.packedGroup 6 0x31ee09d8a511b52034c0ce8c7b00d600249634c7b846a29440ce80d31c9e41ca528cc7b14a2348c06082351a8234c4704830b1cd129460608ecb05f231ec11a813b00d235046938e09036606dc0f692bd24f634fc52885931a6e04842288dfc9d97030412081ed18f608d47048d409bd3114c6a04c7b833a030476592bd04864b241238d291c1234b417c8c7b1a8201e41518d231bd234ec6938cc901ae06cc93d907c9d9706742c985a70b5a350469b84531d96348c0dc81bd036a34cc6928d3f1a4e0aa4359807701a61c52765c5a71a8216b469b84531d96030412081ed1a5234c476d85bd06513b6e69882511a5e0d6c6f48d269d9734dc6a08593033a0be408f872b0f660ef41df8067001a004483e8e4f855234ca724c0c1228938e669981f503ee38e469381b3067938e60fa8d2d03da3824694803d01a601ac37e87711c4b0b0c2d74e099a5209442d74dfd8e561ecc1de4235846a24b669e9297028e06d46934235846a24b469342358182304c09d8d231a6208d4695830b048e09042d5848b207108d6712813b1a46125469b80d3033a34cc15481b91a4a01dc8478749211237f47b183bf00d208d26fec5991c1124b671281b50366348c6928d33125a34ac6fe884e9c4b11547118d3f037a4a5a711c45308aa34dc70ec48d1a7d382624a8d36925b04ec693892d1bfb035c69d492d9a660aa40db8d3f0d6611540d98d2500ee0674060913b0e2e1e3c41086070b26091c96482f9125a34b26d4c2f91b3234b41518079018209040f68d29048e408c2298da89bd3034c699819d018237a417c8e691b32091c6948d2d0b5a169c69b8d4108a631f484c8df71beb0f6469d4de981a634cc0608c131b8e34a41288d2f0c4a35041548de91a6e16b412192c91a5a084403c8d3f08aa41fa6f4c19d0552114c2cd907f00f2003469683bf0b264b226e3c0d3018207b49b192bd1a6e164c2d38d4108a6479493a8d349b83366403c8d2c9b63035c8834da98b5a34da690c5932215346e15692c5048e31ec6944d1581c6450a1fbc44306de0fda687c2990b5d1d2e1bf83cc8b5f189469743c99a82112406e8593052a03141e283c91a4606b43908d2b056216bc69692bf0fd6180c30385d10d6634e469f927f091a343a390c1ad05f61c84847907b0e92003c11c47218012002c3a543c987921c82687c4a10a32348c2758d25034e49ec2678d3d0b7a147409990e2858b0d4c3fb8737061606fc6914271852e09c416249979a76111422389971a6d33e682a90e49993304c22284471a6e084469f4cc7826604ec0988d22998b349c2638d3d02be14fc2508d3f088e069428b4cc3888e3f72660c48d1a7931fe0d1829b0fed31f603c82a1211d31ee1268c779a620c2c6954c7586f649ca639c05d182636fc0358d29006e07b401f803506f634d2638c1ad18db34c41858d2298af18946a04c55852a0a5c14c829d1a5a34ac6e38d40989f0f6469780dd04a200f403786f50f52313c6958c0f18ad313e1ec8d2f01ba094401e806f0dfa1dc437a87a9189e164c62a8c579a82116c5988d3898ab34bc12880dd053a4b2416282711a59313e8898d3908b630ac6a04c43a3ea0f64128803d187531061ad8d30987b1acc7d14c3b81ae01ba61bc0dd08e520766078d2b03da037440e90890fd6114c6158593259234b495f8d33035a348c1228c2d861634c2615c3d91843114c1de4c1d9cd234a260dc2a326910e0e15582d904ca07ec22c8382982f01e49ed4c158922348a607c0dd054e093c36fc3d90dbd29766918997894234fa490c00100163d923a1cd23252e44721ddc4450e8620743db90890f8e0eec5a3836d082e265c69a4743853a037422286030c0e17343588921077642243e584730a62368c3a1492186d624847f649979ba62486275874291f31d7c698486784a234a2423cd310b1b054c1ed8d3c80c3114c2cc81eb00f20a9c2c683bb0f561ec4844904d1ea20be4030908f0ebf1d7c0a78d270f83068c699406181a601846938da901ce420a3afc96b0e8734940d48d328e430aa422483cd094212542c98d3f1a7a1acc0d886071f461fa440f46e387d23772370c87f24da522a2bfc6cb083618aa29ec3d507b23eaa28ed267261a12ec25a899288cb17dc2fa8a5c871b12e45e1409f8c46027a116c49309121962108c499093e40e20f4c5b31ab905d67dd8b20824715942cf409f8246117c04f84171fb638bc0b3c52903d1027e0b3805d016a048c1be85b3056a091c0978a51003a08b422f925f013e14f46fa83eb1995027e04f81230b66497c1f58174837f034c84b417582ce017405a812306fa16cc15a8247025e294400e822d08be15fc13785b3056a091c09782f914a207b40ce80af037612646fa8cf5194a31dc63382a104e2424466c915d0f81027e0b3805d016a048c1be85b3056a091c0978a51003a08b417c81e5013e06ec24684991bea332c67a8c7718ce1b8c7aa409f82ce017405a812306fa16cc15a8247025e294400e822d0d0a0be40f681f703ca117c0e986210bba173492f85c9079e06740ba81bf04221964244851d0266189404f8ecb1c3a0e3408f409f80f2027c08f8e491c72393c7128465088e0a6c386421187d63b6a0bac175024616cc92f8fdb0b660ad41238fd707d6084236ec4471f9d027e391872b1fea41e43e886fb04b2) (ReplayFast.packedGroup 6 0x35ce22e84571a7e34e403d86e88697035c0608d2106a2332492f845d1a7234fc03d8d330d6606c489d878f069531061e783eb1a7634f406b84491982166c62046e987d234d41f58d3d079e11d43744cf99e9a01ba664c05f018e00b41e64c738b2638f4964926a989f0a7484747c1888a0f448ba40059a6e34ac14c80d70882303c6a0845b08c234e469f807b06e60f648368029018206bc6918b310f621ecc82686ff00e200140998e228b630adc0f68c4f1a510a86150845f02e305c43f542a19112030499e42118182117410882ad11124cf2108c48d08ba304c69784a10422348c94b8dfd0dea41dc15042c581ae0ac415a8d331a5a35040d680791a1d0a8612282f9023e06b469941bf9a6206fc69782c31a7506fe150825500f231b43e080d300ba00a415b8c7304a234c4694830b058a07b46918441037e33e403685b11a6a015c6644cf9888201740148037007e34d4664ca13169a34e42258d36837f0d4c0df45b1879e0f541f085b11a6e387469e41bf8df61cf40df4c7398da1f0417c8d2f01aa00a469983531e9e34c4185830d060e348c6398cf9258d31b609d8c6c911338f40718d271a761cae69882c385f20c2c1838d230e5634ca124c0b1257a34a437e8771005234cc1618d230616208c12481a31a4d0b0e37a8d3301624af469486fd0ee241dc0d68889049303240588d7304923ee46648d2d23ea0b0c6934e39807a03242cd806f1a4e09440718d2e9c4b093c14c80d50052030484c874900e22e0c09992971c470be409847439a4606b43a14e139a7a0f6c7108d330616348c94b81ad1f1d38462b68590892f054c098848b092e4dfa704c2b50b4e4cf2371c3750dc531066208d269ae73ee46b98d2d1a5201e4150803d20e536260d292b4877f0c1c6984029805205dc6924101a40236241df40298052008c08081690062006c93c92b89bfb03542a08b4d1a690016002806e9707093c4b98005800a08ca5bdc1e31a4d2dde22c8d38820303fc0808336925b1f4461b471188ae1c4449647bda1f630da388c03f0dbb14dc36e46e98a6e111c06b87f70f8e3f0438884171fb6133c05441719826084469f81f703f208b469e85371a8207d469682a300f2112406b80330dd20f345a683cf1a6a05c493f847d207212946919297035e41142a04171889234e40b887110ba20dbc3de46e99a8234b4151807901ae115c1e18d390bda1744289c53708920f8c5bd911723ae2e0c5bb84730a261ba26e3c1a5198534862248d3a99f304ec0d0800320b51cae0d6813b0e5633e468dc0d7182601b41ec83e31a6e34f46a2822c8e5706b406b8001000e000c01e811b1a521cac84092c50f66164c41b8d370b663504687c4490552423a660cd2d00f21bd43fb8c159a621d7e69981ad1a461d7c184833492e7093c437484f888a035c8f2813b18291c8623684170b5e3f6a388c0d71a7205c4221846c8b5f133c28a459b81a6051c0364121824211d60d88d3282430f6406b8453054601e489d87f70e2e3fd437a87b308ea166c2cc8d2b258a38f469482f9007a01bc68d8d231f1a04822cdc0790546114c06b871088eb035c38b87b31a4104f61e8908c82570a8c4b940f58b360ee2060c0f5079e34ec06b884f1a6e030469580c307c60f7c69e8d35237e12342c985a5092a34fc6a08d230b620a9c3908d3281eb34ec09584471a7e213c69b8cc1018234ac69d812b088e34fc69981bd1a4606dc69381bb24f6213c69b84431a72035c29f813d23b61cac3e88475082e03d211ac2a50e4104ae6e38d271a76035c0608d2b025601dc00080091a4a06e46918d330276384c8ed412b818234ac11a8d411a1e08d46a08d3b01ae04ac0608d2b033a44bc12785ae846b34ec06b812b109e34dc0608d2b033a08d4153908f225e4264126854100da34a469a80371bcb163c8b64dc79a76035c09580c11a5606740da81b31a46349493d8d3300ee0a9417d912f20fa093c11a8c571a5d04ae2c9884f1a6e34ec0ce80c31b8e04ac1e6925f06ea34e403d92990e19371e0608da99a5631ee1528d328257164c4278d37018631ec095892da37e34d2095c92d1a760304695819d007e150409586f5045641dc3fb80770012349408d81b91a4531ee42783eb1a6d213e0608d2b109e348c69982a5033a06e469280771a7606d469380db037a34fc1ec8cc294a30f448ce484f9a76213c6938523888a036c291484f9a7611140608d2b0366349469980d7109d1c9e17d8de48b63114469b8455089a350469c837d1bb90cf624a8d22825724b40608d2b033a41cc03b8d2503721d0c69940c1867a0304609812b046a24b46a08d310616091c2d88e10825704ac19e81b51a4e034c0de8d3f1a6629440ce806b21321c9c6cc8d2d18fa1ca62238d3a8e4f30b419e412b867a030405d80b5182600f401f8d291a6a07b412182410d060c440958c74867b2944691833d1a821ca411a8da90e4d1fae2d682428e530cf46a08d2314a2067406082350e4e034c63d8d3d255e3fd437d807100d60f6c01e8d3726c634a219ece49067a348c09d8e388e4f349c69981b71a7e06cc69280c1067a090c1208e490b260be46a090710e521fac393433d9a4e06cc0fb81f5067931ee52880d3027631ec6a08e4903da07d46948d2d007a01ac37e87711c4a34ca63dc13b1c4631ec01e8dc71a51)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34b40408d3b000a34dc02f80610182079c0ad83cd018e34cc15983c882b734cc03080b71a560a6406a8125000a34dc22b8d3900f61c5c3f6824f08ba34fc95a876b1a76117c6a082c906a21acc4298fa30a2e34c46938d3d0a62056c90b41eb9a7604940028d3700c202dc6958299049e035403c81eb182e4afc847859321c242640df8d3506ea079c92f93651a7209746a041e780c202dc695824f1a7642640df8d35000a34dc1e783e71c4906fe01f83df187505c60d681b114b904ae01480c1026604c41848d30824b018405b8d2b05320354127812b024a04f63a18d32824b0494002848d1a6d04ae0028d37094204963948d3e800b34ec1d98061016e34ac14c824f01aa0304607800507b211146a081251a5a020415980c700b6348c095885f224d04960928d328257304c0d381a11a4a349c3118872824b02dc69581eb00f211141ec80610532093c06a9127088a0f6403080b71a560a64127812504661d3c83786f512e6001c8344125835a0b0a05bc06101aa049414a82b5056235046968d3300f234ec22480b71a6e0f641118d2903da207409585930c0e180c35985d11a7e34e493a83bb027a34d2095c06101aa049414a82b51a820ac46968d331a7602dc69b83d9044634a415b844900f2030471081bf1a4e34c4709815b1bbe18ac2ab81e2816f02dc69d8125056234b415a8d41018a018406a8b4d0b5a34d492f87451a7102de09282b51a82018469d82b11a5a01e46998295016e03541e782231a52087409582a11a6d04ae1e7844901aa05c42c98e21025607b402e8029006e00fc01a8d35073a087a0b8c17103cd08760308125052a0ac46968d3b00f20a8469b821d05050a862d686e9042234fa141cd3500c234c406a8125056a35041588d2d079e088c6948d3b08920ecc1b683ef050638841858d2320d60b12141c0290182304c2c985a3106e125c84482c51a45088e01e825100de1bf43b88270843b094469481ed24e904ae6389106824b34ec03080c11826049469b84450256164c2d385ab0b46350414e817103ce09446948d31103a39a418586070c0634cc1838d230b9a1acc32c81ad1a7e1bb469c845909d21efa0f3c0d5069600dc003803f007a20dc69a8d290f62163c0f6877121ea08720b8c6f50f5230aa095c1251a6e018406082430b624cf2092c5ad02e216b4060845f2679018669780611a76049469582ad0b5a0a82092cd3b1a5e018402f80c103ce049422484431a8234e41578083018d04966978c571a5e04ac0928d2d053e34ec06b822300f2423c3a48dfb05f21c5c3f68d3100c200a40608d3305f6348c0988153094234f461e8d3e8447049460a41e7824a34b414f8d3b01ae34bc030812b0882117422b845f1a7e34e46a084750ba201e44564125824a34c41268d291a76035c697806100be030489882ab1bc6117422b845f06b634d469f8d391a82349c69983df00f60a9c0d18cc2824b34ec06b8d2f00c2017c09580c1050644c4092844108ba115c22f8d291a7e34e46a081e700f60a9c23a8222850734c469d80d71a5e018402f812b018234b403c829f210a1d2482683830506031c220845d214611d469f42839a5a020c45782831a710e0e696807901ae0abc6a08d330ebe343a141c5a10b4a17b46a085d11161049669d8d2f00c2017c06091311bc6115c69a8d39024300fc1ef812480c30a0c69b812b018234ec06b83d9088a018469c911321121f2c0908d2d0102448c695862508de350494c82a70dbe378c1268d2885870be447c8d22824309540308d391a6e34ec1ec8283018204846958d45055a4cf470491230bda16fc4868d4082430954095829f182a1bb2030c2830182020c8918d2b1a7634dc3128d41054e1b7c1268d2900c20b4c6dd900e80c318946a08d3b0c52304c35782a70dbe093469482ab1a5a048469f8d31088a0f6406b812b018210c469a836d23ca018409992970a96213c5bd42ab855622ea141cd370256304c22082c3188218946a08d3b050634ac6a28fad183616ac2df85b70a2634e422c8d3f024234b41c183bf0cb1144e1ec80d7222642243e58b7f08de34d420b83a6850709bc22082a70dbe093469482831a5a04840f585128dbf035c36f4c4185a60b0a60dcd9920860a425bbc72b1a4d0b0e09586251a8234ec1ec80d7149a110401480c1183634ac5bb8d291a620d6c6938d330586068c6cc8cc71a5a37dc84c8c7c98370f6422082a71a620d6c6938d3303461bb469c84591a7e3d4c35991150f9d2dde87b92c48a27306c69f85d116ed0d2e1ec8c3a825734ec1a586251a8231cc69585991a6e164c620925f1a72113c03d805f054e00a40608c1301ae04ac155913105b2117414186291a7e34a4357824d03ce00f419e8d3d0a26423c8398749026608cc6c782f90bd3331c6934513834a06bc6938d230aaa4d8219ec3e30a6e46cc61d412b81ae0d2c3128d4118e634ac2cc8d370b26310492f8d39089e01ec1538d2d03d617443a28d3506ea46fc96e8a4d1a7e09bc2f4812b0a26438469e935306791d1622783df0e8931061e78c731a5618946a082a70182017c1f583e91a7634d46b99131188234b469f80790dd13106060805f226200fc69d80d70892128494b8cc100d90d2e6398d2b0b26030431282cf1a8234ec15385991a6e017c1a583e91a6a00fc6b991311881) (ReplayFast.packedGroup 6 0x5146d041e7a62e179a0adc6db246904f633186790daa40aca26831706c635147b5412b84f61d9c1784125a8f62aba08dc77728f5030619f887e816f09942f540a7a9762f22038c44703621fda030c0d9189d00a6355819a801f036c8de400b80fa02547504005801636a40028d270016029c699829b1a5e34ec395800e800b002c00280e318aa34ba005c061000a032400580711a6e00a408d91f5088e02dc69f8d2b091a04f2014c0c11a5e093c0148d2a82370304072800480530304697800b0052219a060c00b1a42315a05bc0711a6e111c2248d3f1a8216cc1084071888a34ea014c1ed000a02c412193630b4e37a469b400b80c2348c00280c9016634cc0d6800b1a5e038c69d8d27027600a469582fb1d7e02dc6944029801634bc0388d33001f410c694803d000a018469180e31a4e04ec69d81ad019242cc6cc81f71a5a31f484c8d1a801701c40058251049e056c69481ed1a55002e00280c900c2348c69981ad0016423c3a49081005234ac17d81e7001e4d2a014c071005200f469481ed000a02c4120402980e201846918d33035a0014064800b0fee1bd408d8d35016200a40609073198e349c734812b1a51046e01f8124801701c469980611a46001405880ad005201e403d8001001634b469c811b1a5207bc5d78d3502b6049437a906f03ce39a469541e785f608ca0adc0050162093c1208d2a824b00140648029018206fc03591f50bd1046e03880611a4634cc128811b1a560bec44b411b9b8201c669980711a5604940ad8d351a7600a403c8d2d03ea01ec69c8005015a2ebc694800905f20184691811b1a5e039409586f520ee4d2a095c005016604aa0adc1250012000417c80611a4606b400280c902b634bc0718d3b1a4e0f7c09d92c700d9056e09280771a4a01ec69c80791a5a002417c80611a4600140ad91f51a4e0d4c861415b83ce1ea40fa800501624b243f5815a83cf0f7c00280b318261f1c9648d310b461a0c1838659168e13b420b8870824b018469181ad000a032405887f7211e1bd48448d3b023604946978d35037e09446949363257a056e69b85930f8104960308d23035a001406487f70dea02cc05680ab0052304c08d8d2f01ca34c4183830d024a34a4095cc43169a34da092c1ed18e9046e00280e316ed02de05b87f7211e41f437a87490006003c2a0806d047234d41ec8593237e34da05bc0051a76018469180c900f20024696811b1bc63fd469a86fb0a8101c603082250d0a4e22030c005019200a4060806101c634ec69381250f52265c0388cc7028e31b469e8d2b092a34cc69b81a3054a0f6470d407182b634ac4cb8125000a01840718d27019234cc0d182a50fee01e4696815b1a5601c41268d29000a01840718d271a7603246f18d350a82189437f8d410fa2348405b8def1a7901c60ad8d2b025604a417c812520de1e24002806101c6349c69d80c900e221a482490991a5a34cc0d18237054a343c1a785930fee350435893590886178469c41718a76145a0adcc2d02570184002815b1a562224340812a82b7001403080e31a4e056c69b84a11a7e069469d8447092a34f429f83e30ab60494064817103d60f144f18aed120a079a0f5ca0f162e24a40f3c2270fed05c6002806101c6349c69d815b1a6e125469e853f0942156c69f81250192164c3888d391b1208a411889d082b704943d480611a760f647b18c56825704943d4800500c234ec0588c131112164c9ab849d1a6e265c8854125800a018460981251a562224340812b1a7a122c81c90b3024a31da095c00500c2049469588890d021bd40718d271a76032405680ab0052304c1f181471c7215046948d35208607b41888c74824b1f1c37a800500c2038c6938d3b019201c41268d291a6202dc69e83e3028e166c2a080371a6a378c2c78d2d22da0a7c69b84450ebe38d205bc00500c2038c6938d3b092a124469b8d3f07b23d4a038c00500c2038c6938d3b019201c469e8495092234dc69f8445034a31ec05b407187c6051c0384061824a34dc24a8d3d00c20f8c69d4061824a34dc2508d3f092a34f469780611a5600140648e250f9634ec223853708e5049609286f50f5237d469780611a560a64002824f20de00a469d80e5088a0ee4009823305f2420c69841259a5e0184695824f000a032401480c1024a04c4099884700e1049669780611a56093c00280c9015a02ac0148c1305f21a140928d3f0936124469e83db1c7201bc0388d29007e04ac7f78c751a69049614c824f000a114405b81a51a4e47d41ec834b1706001c834874e816f00140648d3b07b202da030c029018201846168130816f449c000834a80c300140588c130252018469b849d094a4d5a030c129026634bc00280c90162018437a8dbf1839018609481331a5e001406480b10f5234c42c68e691a5209446df82490b260ef422985a71a8100166998061000a05c469b40619a7604940028d3700be018405b8d2b0532093c06a8029018207ac696808102b634d401f83df037e441c49086f50dfa01ec005859320de1f8c3b88d3924be08cc22b82f9018e34cc15982fb1a8234c469189a10262420c19f8cc482b707ac69680811a7604940028d3700be018405b8d2b05320354060837502b6423c03d8d3908ae031c69982b30792001469b807b1a72115c8df415b83d6)) (q (ReplayFast.packedGroup 6 0x356c0bd886309fa0d141a389d70a820cdc70f864b23951a5e08b891d004a070401381d510ee12e4346883b0fea495491889188b8f017c02e805b0d0a21749254319a00a150a08cc0270d9e19f457b86c31232142c92940258046005c012811902260cb444188768233009c08b888f0d9e131c75586ae804b009c44a80170046044c17c802706a2016c00b80250db2489410f811911521abc6198c791d2e314a08ccbb3004d045e08b8505097e2c4a08bc02703ba2a0a031c3d51d4d009e18c8027217e018a056c4ff2471018e0318119022e009c18c80bb049e093445887251c0e02b208cc5c70232045c01380bb00ba32f46e28ec51b1e4e8a2e3c02700c64e7408c811700b6367c0a2813f049a3672031c02500c6005c2e3821e815b02b403185c5248e141484940ad80c6046448e80ad0972172449940ad91da046448e81c30176009c05681e3022e016c34b40638232045c0138063017602b402d889b03c6240c4598697910e371434b824d1cf122ce01393b49163046408b805d116204fc769824d1e2d22c602e805b1c020934706489b8a0e0c64013925b06611a5e01380232515046608c80270b9252fa2e3c5c702311a4e83786f512e516d622283b8899709e48a54119804e0cc418c4117822e22cc2e49318822f0c643438331004f045c01381191c96223a08ccb95022f009c172802700c6226c46481170412241c33281ff00ba016c18e864d0a9e4f5c2c841178632009c4648323279a018c44d805f00ba045c34185b7120e3cf4a64890b0c1216d208bc5cb1c9602e2013c0631162236c265890f1192018c44d83190d2e1a4c34c88ed00c6017c02d8027002e045c94984ad0a16046428f8fc5122235ac0ff82092812241a231c6a108c5223e2a7805f00b6131c4478e409627171484948b1a29a0c62265c8b10633303c43b84cb182644a402f805d00b6131c58981071196153c256831911ba19b49e74c13975224ca265d1290996304a0b2c05b098e0592609c05b03ae0592607c1332252016c0118017022607ac25f93148b6b15cc2da4ba98b9244a25bdc1d922d12dde135833a969b0154a494b4784ca0ce2593c3330cb12c5e7ce831a9627016c0b14aeda592391a56ccecd0d323b4a1ddc67f15b108de1dd823695b3217c01049b9883a20ba1d1c3a3137103d603f9198801b3e3c00680f490e301d403d8d5089d313a422c887094eb110c20e846d217a022a52dc36d08a6422a242c48514b529760eb85070329296e241803494ab11242394a51816e116c90c4a49809e087a518c265051d23fe22d88fe8103020475149c980ee44da45dc8bb1fcd15d62ba89c9040e08245184a2d8ca61792507c1b52382350a4f1c6c106f21b0a4e8c079052e423a1fac3f5134344cc59849978d9e0d9a118c5f7057a081c118494992922ea42fc8a7e929317dc2fa8a5a8a4f149c1ab49218bea117a3a7c5f50e9d1fc63f881c3145a150a486c45b0819241614c80dd1e0a093c742428d84864b24156828c91f317bc72248bba5ba045a456c8ad0e7522c63438328915f015c6f248ada10245c244ec0cb25e5225e5e185ef178d222659f85fd168121fe3058eb48f1314ac9484681833e1e221a6c1b106991676337859c84831a0412042c581ee0b12158c03f056121ce0d090e490db11245a343fb8afa0fea13ac57d04e90fd622583f490d310641fb4867888a294242fc6cb24210a1e1439026909f4bec7b4484d819636ca423c2d30515209601c8824906f19f4775481d80ea36ba03ec07d1d3d202e36c8a488e9b4e6c3a647ed8db22522316c6a10c59161e2f785868fd71b4494a47c186fa4d1a2efc5ef0bbd09fe2fb827e8f7f17bc59347b18b9a07ea3cbc05320511e2606681c68eef01441bb843307550d36154834c8c9f0acc2f0920e8633193c18c471583621acc38a453d913a0f6c29e47678a0a0e8421b475f8dae51523a7c65d0fa6482c3ff863326591d1686f82928e871e0c17f472b87d63772308c6111e611ca616990df15ad1c4e04680e48c73482c344863926751c4696483348ddb38fca3590c48dd34b245a546df8db6152a311c65d26e5183e0eb93308c0f197c2b285f51fe64cb22f6c565265917a636b91d88ba31b6458945b3874e0eb40288fe88b633a6409d8e328b571a04256459d8ad217f42ce45a38cbe2da22c6c6630cee38bc32c45838b8a02e22adc0550759155e07181e28a97141c2b1454188924aa229cce7f0276383a293c79705fd145e336941e86370c6c97845138a4e50c2276c20908bd13662938560894b202c1c544978cc21a7440b884d286e1e6429c835688df11142374045808a0e546d3808888bf19843ea86a710021df422f44758bee083c3fe877508bf13642c14431864613249694429a01e29d21e4c76f0bd50efe188843e8777074c20d439d8b4e35721c1c66b21290c6e367836506c60de4360431180aa35f41d6430d8c163cc2184cfdb07dd0b160a58e3702610b0e12891de85630f84155cb2b2136166a150c1431b364144940429f889a4a32148c34b088a2202141c197009a065212ec053216909262fa85f11815090626387128473182c11bc67d15b108ce2878fc2846329542c1422984ca0a42113c5ef0851088e304886c843b183c8cd42118c723f320fbc08308b24a8a0face2d026e37420f5c31b027e) (q (ReplayFast.packedGroup 6 0x78a12bc66d0d1220cc3fe8597107e204c2f787750d3e4fcca0e82568dcf1a7c9be45d38ba62cf2372ceb11b85174e2b385ef0cda14b64ec914f151913564d38f85040e2882151cb2f07e62ce212bc04b241a159c34f930304062b3c1b880ed0dce1b9487086eb09aa174c90282a304ad14ae296852a973717bc5cd4c7d83a22dc25cdcb9b0ace3cfc63dc1ff0712238a63bc4fd0a2d244606d891080b74c4c02d4a5581ba2952108c631042105c6223817098db036c6364c5781b6315a3c4c67d0f1121c603b887086431a7c90d413d864204f263ac0d122a108ce27c8232867b035c19e4541853a15023f2c1ab0fc91fb642787ec85230f6414842c3807a0b0a113c69f044d0846351821097070a645c14c7381b231fa007c1a5001d05c60d2817083b712fc0ed463d89f618f2638c661288131b62228d7898af069470c4c5598aa29a23e0c6770f81099e7ce826694af159c41f85971e920e240ff8aa111c7415c52b88e298ab291425a8a60989f0e3c4c74ba987222ea45ac4c43897626724f2c9e51785310625f86de987b27e427e89ea85130a249374c2d960612e44ba42c786a60b1a0dec2991891041632986550c9a04140de86c2985714b48b94c1d8cda19ac58e4bf7a8022fda60dc5f5171905f60be8c1b09e6195c7184c1b82fa13d21b4c32d106e08dc05781d906d1305e5c484fb177130564908bc2871b0e344ca446b88d62aba609cb0309fa2bd223fc03108fe4072607c1cf06cd1c5622a871495372a6c53185f3179d139616984e497774ef405c4baf8ee61dfc8014bad960213ec57a4ba989f62d925bec4bb13290d960ab815906c92d8627d8a5e96bf4b245af4b578c2e2d5a07ec0fd25112d7e12182ad0515079e96481e6962f4cdc0fd4b138d0e02e257bc5f107e6505a56fc5fb16ad2b562fa85ef17592b1e1728711219907860f08e8a95071ca4a48416788fa059a525c9af138126a605780b30a5d1c4e42e87128a3726a428d8b7c949304ec7164a138516292414749e381de350a4d4c51b0be22d7a4d0d32f08c23cc249bc31f1a9124ce230847a924313f45c4491d8d3a1a7c6054919a7564fa47974911826a3812487c6d70a0a158a485c5ef15bd241e04c8509032d240e36d81dd06cd1b7e0ee86de91fb0b9471848ed8cbe4b9a2d4c37f0b512376103944487070b741c1405f8cfa1b2c02f48c98cfa48522eac7fb100e1752295c52b018d22ce26b83f48ddf1b3c459441f883e1a5e34b841d083235ea34bcf6f084635fa20fcd811f06107c7b845c7a8364c0c0ff810724d252041d845a394962ad22a3c2771351150e7ce880b039e2ecc56344dd85ae1b3c26e44e59f3a1b3ca48823689bb1ca420d86ee83a31b2c5b485c70cc627840e88a9704123f5405d949912422d620e8c5c709ba12cc33a890911fa141c0e844dd8d9613743318fd509ca13745b485a3017652645ac85f50fa61ffc4f088c90a8513965f084dd8b462da45b788dd1066137420a80bb2932139226ecb6916de237441a88fd0b46151c47e8b590d2e118c26e8b6491bb40cc3c38b6a91b7198c9d848cb8bf60e2a464d2650103082454b4017802e020207ac01701e922fe00b8b168f2f005c3cb48b3802e278a18dc01706350f2600b83c883ef005c0fb4429802e10a210ec017043908de00b82368017005c00548b1802e2eba2bfc0170afd058600b816088f7005c23d41db802e076a454c0172621227e00b8e9c84cf005c13342d1802e0b4220dc01708350de600b83789137005c75042f5802e0bd244ac01723f9223e00b8a12910f005c56a42e7802e0b9a405c01710150da600b83689107005c93c487f802e3e7a3f6c0170fd921de00b913090c7005c952485d802e44b23b7c01723fd1ca600b900e818f005c0634035802e00d220ac0170cfa242441b86cb1faa4d9c284864b296e267c063808f206a10ec1bb885f0829017e305826500bd1aae404838a80bf017c35f46978d96146c355860b0d2e099490c805f0c9a1afa2a3c4dd2536151c322885f07f5137600b84dc8d9b130457841d1802e1b340e846ab8bee3e0228dc5f50bde2d8226ec51b09b91a5e28d91568d1b182c36580ef0c55171e3c385ca8a9f182c88b45478d963f5404c92db01de4fe49678fe08a8716f45b5405fa35a017c43d44858cd6507a1fcc40511790d1613290c7016d07ae4d083f8817702ec34e8b7082cb11848ad415f8d9621fa08cc017090a2eec01a41178cb202fe00b876e81774d9c3508b6480bf15dc5f6405b802e3abc91082610909009e3508fd2804b005c04c83b1059a0b542849269033203d496d83ff08b207ea00bcba9002e227a011c5f508c5005e8948017004e009408b81d50a9e017c02d84c702be12b40c3869a802f21dc00b81170a9e04cc9c5832c802f009435686ab0046005c05d81330226220c8bf93771266232c099805b002e008c08981eb0966009c46e8fbb10661dd4a3d88bf0b8a1ca205dc877004e07540b2405d9cde3b8429d8edc804b045c012805d1c96237202ec0bf01760174297817b26e2237202ec5c711b90096013802503aa21dc02e80250382045c48e89330d1a12e441d87f5023224da02ec933022e2474012802703aa21dc1e7868d097220c441d8fbd0fea1a5c33886b1004e07540e0891d017e02ec02e805b0a1614bc2a1901f0a8e) (ReplayFast.packedGroup 6 0x1a1c09c82f50fe504e61478015009619b434588330eea04e452e866d0d1620d432e846302f62ef2147c3a1002a012c12b866d0d1620cc3ba813910621dfc55a84d305ba251c2db8bfd14220a3c8d88c0289a70e8400a804b04ae19b434588330eea04e44188fbd0d0e24c414786eb17ba4fec5de43a180962e340258bc700961fcc27e866d283e376c9b38f3484af2d04025c68700960cac12b433383f611f47154257802a012c199804b04ae19b4345883d0f3a20cc3ba85c7156217bc345883310261ff42b3916318f6165a1b8c6870655095e12b804b002a0cce101802084af1a1c12b804b0657142434b4257809619b43458833167a1ff49e1883e8407130c10142018ad217f41c5404b84ae080402580150dae19b434588311f7a20d426181d70a0e2bc42ae850b0a323ccc32e8bc123da118c5c842f58cca3dcc5ca80b88403080412bc04b0d0e141c5dd804b172a0052100c04b002a501434f850703ae130c36b855d0a32080428b404b802a04cc02582570cda1a2c41a86870cba2e1c2f884630dd62eda12bc0150266095c02584b505ea17145ac42f58d3e17c463b404b8d3e0bd4a00851708d6012c5e142f58d3e47b428b846b0096248212bc021002a095c7dd88330eea1a7c33686870b8a2eec05c84f7241617c455089c3260607fc08392f5051d095e34f91ed0a2e11ac12b8c14851f20dc0e9867d12120a8c10b82150cca217444a80c705ea02342b793df03260ccc14742a3a5ea217488780c68407075c487410981ae01b200ac0151612005408489988273136c55a4109854612e425d801509662d045b68bc71ebe141c5ee833f084207049234015821200544ba4109854612ec00a868715b630b45748109027217cc2f8888f146904e67af8b0d0c4604e42dd8b06827342a44188fbd1066204c2fe941528c621241f884d323ae4fb2084c015054630b47af8b0d160a17bc3118b0515123cf44e64015802a0084a398109132a012c4b641098546005425986870042141c084813915e202e209cc68905460054336868b10623ef4010850702120cac2f9869f283e141c336868b10621dfc4198775054612cc5548af102720e843b38ffd07dd04e61018803260604e4922432b8966412c5788a6b275617f42dd8a6482130a8c33680150d122a6c01085070d3e12cca0f810906562bc4151866d0d1620f43ce88330eea0fec5e98ab12642050c981432b8dca3adc101caa109f62aa4556410997d6298c1fd8aa916c2293a025c66d0d1620cc3ba930313860b740844015802a25b437380150cda1a2c419877526060b74a0d8109132a19946e1804a8213011c345883310261a7c32e8567241a458c101882b01da0dc438f9280809725b4336868b107a1e7441987750d3e171c4c785f10a2e13f44c94015802a199415186e70cda1a2c41a88330eea20c43bf883d0f3a370c25c865d155e4c0c2e3813909c249142f8846317964d9c5db401585461b9c343832b002a12ec336868b10661dd40258a971b860434981404b8cda1a2c4188fbd1066204c0258ab115523d7c2f7856722c63f345568ab9071207fc79988e30a162a843d88dc307e6338a025c66d0d1620f43ce88310efe20cc3ba869f2606171c09c91ed248a145c5548f5f1005005625c866d0d1620f43ce88330eea1a7c32e838d155e225c48f856722c63f3416e93030b8e145c02582031056042427084fb00291b9e4bd8689854612e433689d9151a2cec943947316790a8e1518b0905462664373866d0d1220cc3ba82a3156a299ca3d89fe91972854a3d8a7c8dcf0a8c3738ab48fe7306c5e746e78dce19b4344883d0f3a20ec3fa88330eea0a8c2e387f328e617145e38b6d260e2e323f9c66d0d1220cc3ba82a3179e173c4ff46e785462d022e7c20928350a8e15185cf12aa1b9c4b088cb0fe625da465c5f3163d173e37382a30b9e1fce33285328b9f173c3478833107a1ff43ba879d0fe6287c2cb8a39151643140a082f68fe7274c4d28eb71375173e4e58a870b9e2b82373c7f305461a1c37385f1111f2bd4284888e8dcf1a1c15187f328e61b9c27b8c13111f49045dd47f38546273458285cf15111bae28186968b9f159c2f78209076d15267f681fa85471524a3982a2865f38f46ae862a8547152433285330cda1a2441d87f50a921a1c151832f03fe1a5c4e185090fe50cbe1518687065e15242db86eb07ca091434b84f70a0623dc336868910761fd441c880d0d3e1fcc9f985f113d62e2c2b4822b0716173c78f47f3954225b455793070b8a2a5a151c687065e152415185c5099a16dc710858f13b23c8c11592a116590a8e343832f0a9216dc37583e5048a1a5c28188f705451bae3328fd50c520ec235fc22b15250a8e4ec8b3f054608ac78f46978b8a2eea0dec24f0379174e7a2888f25b515262a48ab10a92174c3368689107a1e744188fbd10661dd4343869700421b5c48c8bd31be23d7c2e546978d3e171c35f86970dcb2aa460b46bf8d3e305434bd1ed28dd152613a85d304ae19b434488330ffa17bc4098687065e295c54b89bf0a9212fc37245498cda1a244198813173625b42358aaf0cda1a2441987fd10262e6c41f883b0fea20e440681c30fe615242858567246207ec34b8aa324aa2aac33e86cb0b7e1afc4658aa68d2f0e2420c8697240a3a44046825527ca)))) (q (q (ReplayFast.packedGroup 6 0xe1497889330d81056e52e81d502b61a1c19685d094bb2ecc0ad44bda51210fa0adc15b097a00824aacd910bce09ac01a4561822226d211ec687047a3adc0bec96d09722aba0b2c509080a4efc2b0817b02fa059225ec9550d0e1b648048f4714ee073c0ea81d9065a087425e8a5c94ef1424916864b0db20d8c19b82d702e61b648048f47043a12f4214415b92aa080c343832d02b5294e0199276908f211c44d49ed92d604c41768336933b139443d495592aa0b4c36c89818d0e0d8a4aac57d10f7086c124471f8bee21ea133c65f0bee083c7e3409784ca08a438f809704cd211e13582668b83211c2e08ad6928f382c5299326868b10141a24919935e2b2a475c6cb259d238e2c985ca8c7312d431c474f973a17e453b46398bea1d3c1c786389133313c4c0480b8aca2462403c57d113113fe36b84fe8e3f15dc38f47158d3e2bda30ac2a90e29150e06d8dc686cb1854405411991d604620e2c6df06ca0712124c249100e2684798830d0a85201e12486cf0d0e201c1698362900f201c01082390491201e8dd82488b83097c5d98e650ede18548ca43b78c32445a124c5c111c627b44a3861d12aa280c5c8820904922f742b38597076e3f343fd866d100e2c3479d926b05ca09545da85d9133a12e4572495593da18745e945c192aa1702528cc17283d27b652885c1128e255416986d9215220c47de88330ffa29d46b294b5151251d44e58b971c2a27b2544c7fd178e38544fc4a6799b209446524a518b82255416986d90c3a29d45e190a910623ef44e58bb8944b02dc528840c928f2ae42e08947215220cc3fe883905a6238c55a890b0bfa2acc2df8aa11e922a5a4e5d4231c15238e47185c0935b17ec536495583ba2eca4a3c61d1561238e1698d6484230844471941e8b83170454d89468b83251c30e85c1174e26b44aa8a928b8328944d690a910661ff42e08e3f17cd251e30e8bd3128e18743d886231e76305a4c7c6870b95251e30e8aa30c3a251c54d898e928f18744a38a67215220cc3ba8a89215220cc3ba8a6714c6272c5454947928e1874551ca03135b27ec4d68ba7137d263e5698b21131e2a024a3c9470c3a2f4c54dca6b1d6e2ae22e0c7fd08ea17024a3c61d215220cc3fe894715362e9c62085c19542170454b4a9ba15220cc3ba8b0528f62ac24a3d0a910661dd45318947152739145124a8b954a51ec57c4a89928e188a53ec207041228921b1c36725ee0d8a53ac17b28da4e32539ce891ea5299e60a8f3d08d5255630e87b0928f17dc4aa85f5128d0e0e1048382928f173c5114931928e24c252ec72906c523ae03f808309e513fe27f8e428c3b16dc2e288eb162618743438ac7066226ca52cc67f10bd295e0688a7494a717ec59249b38cfe2bb4935461d8b8a23ac589861d0c4a3cc2243c55f090e158a4d3c49d1d29187630e82930cca1b644d9461d934e18740104a3583aa0c7c6a549618d0a530492448eb92c223ac00a8a1189ca27ba4b0c961134e00824b0c9ef0c3a258470849ef8d0e160a4e5c5f90c45269e34389a6936745fc5d949a78cca3dcc2c148eb8d0e15b470885830d9623aa30ec6870ada384433286d90b064e3430585e5232a502c30e48eb8c1617941bb8c0889bb182c475442f8db610bc26e489d958a22724c7c2051385258630586cb1d6a25824bbc0c3260925d66218b7092c348dc3158a4d26b925562fa85f71465251e2fa85f7135524c64d985f913dd14962928ed491ef19fc47b831c92431894072841a8bab17542cb428989fa293a027c04f0511247e9ff8ba4923319cc1158aef1c7d21ee10386c48d57159c57186aa83f309146cc81f910f5243e3b38b6e91ef126c361434b807a0d2a30ec40d1ba61872261c51f09862ffa447c21d0bcd1196232888e91c718cc36248cb8bea17dc5294899a7fe2e8a447cbab0bf22a02424c69d0d422fca41fc65f1e15018e75283df00c5200e4b583368c7318c431c4743a13e12ba35bc6710d6e1d0c42b47f396d23b8c5e847b18f6217d42fb8a4e8ecf1d9c5e847b194c617e45c44767871e2e3a362c65f27c116c635985b08c3b1874362471f880617aa375c40923c1168625583eb096108d606d823484af095c50e422d8b4208b2373c03107591b9628483a68d2f063c1b346898ae216421cecd99073a23aa2e3d2c506c5146602b83aa8a2f3c8c09f8e0e89c336c488380cb1b01136e78e83d91e41134e9db824d07be3bca233c3a70a790b2614c82c887433b641ec8edc8443163c11042c981aa093c035c2c921de01aa19ec03b007200120e5c0d303950bd623388991cd5095e4f983f3141504e676e824d1e41012e1289072802b012c5848139002a095c34382f4851f111c19e4257802a04e41018015009604e412b84c303ae2eb427b85190dae157209cc139051e1a940258b05151239144e6437198f620fa147c25702730dc409c425780961a7c5828a890bde13b44e641398096304c09c869f00962bd42f8804b283e19ac85841398096304c02581390d3e1a1c32e87d3106a1a2c9be866b02a216fc58341398bde17c457c404b84ae51cc09c804b002a2ad412b82dd0cda40bc083868b10661dd441a81d72722232c32e8eb707f6296453994cb08c5095e0108139809619b412b868b106620f43ba879d0272171c55a413980962e3400a828f0096) (ReplayFast.packedGroup 6 0x1a1c28985891d6509f610286a5057a0b2c34594270c6e522c3bc90ab0eba094c13e82811bf600e43a342cb857a08143528833107a1d8c3ba87ed05010a2604a8c3d05120814235428988d652d41448f3b18250a2604a825f0ff230f415e94b50d4a51ec3bc875d02f62a1419c425f8952097c130c09504de207a12fc95d09ee097c90380a684bf05e404a820504de270c186933e812b168c04a80a709aa0cac13089e4812b05ec27b84d5051202544838b7b10062084165825f264920860fb92da900713dc91445a3812a13dc90344d5812a12a627b925b095252d479d815b1826305430e81ff138611aa04ac095296a3cec26a45898966144c6fc851c89ab0254a5a876909520a2400a817d82f62d1a04ac769051221240be80a7168602545858ab714ba05ec92885a317b505f641087690512212404c832b09ee002c984817d0b1207fc1d884d504c31a9413045898d4a2b2c2c4895282fb1a940be81791c8a200a0bec32b2612026427b817d03fe0ec426ac43b07fa059c42e417d8d4a2b2ca2284d502f916263478fcb0b1120863b48289109202540058b0b1686029c4248a5d02f6494455b8c010b47241c08385df03824c0c0ff877507621e6449140958ed220843b48289012a2122130c1791c8a257204ac2e50b4609844a893b126e203bc0bb80950761254604c84f7154e10ea2d1c6a520ae0cec0ff817b159605e22c4c6a50b1225442d144d588fa04a426a484990920cac79d89e490930cac5e889e514ba0052410cf3b014d0a2691f881f051116ee2dd80b8903f297401047f993b62cea04ac0950ba50466149828b012604623f6d48b05ee0b7c3ce90c5028231123f2c13711390cae2e1832a8f27098413583fa8f1f29dc2e9478b80422ecc0c1922c8e031a7475e44678b1e0e9a220c46703a110a62e181d087ff170c1d3434d80763f3a1a4c4eb17d908f632f823c861b0334010426781d6135c3f240cda4d603342f085e321f228bc10d830d0db209a412a82e5296e4dc409e85cd06a20be479d8173085211045f1845708b20ffc15b82491d0221244db80a70e020d341a48f0d1e0e099c73e434d9ce23bb477482678a762b2453d826717f10d26154878b103e1e3c1a4834d034639ea3c5c2a90c0a180c35985931dfa1c442cc8ec68e034aec0c18c97245910a6214860d83b2031a066c6d905ca52dc9b88173019a1834541821c819b49ac1728dff0e221b649b881771e7643e4517821b061a0954a5b813d0b9a0d4417c85e50c8e193480480bf0d5e370c18e8249006e06240c387ed030626dc4a4844106ce03347648f011dde35b473e82a514fd033615b8441109252d43f7835115a21e2c75d8d631ce23b9c15380cd0f263bb40d292b50e023f1c3fc47938942172c77487931dc91e2e1a882a90f160d241a681a31cf6354c73a84a10b9639dc7398793879e21aa3c5c2a908821e2c3c987910e06208430286030d662bb47608d5f1cda369420e8ec295db0aa422085991dfe01ec5768e7b094239ca576c1a32146036c0668d6895a336d46dc80051b560aa453fc07b034603348f44a2f861a04f42c149b7936e29fc568938f145d29fe50b8ad114fd2b96353945d283d209e33882ff2446209a571c22b28f60af474746cd8a0e1b32570c26505a6284e50982eb24252b3e5298a24867b0f6419e4ac59d9e0f6c7694aa98b86160a553c3372426368c0fd433d867a01b2443c8870261040e32c8fef020622c2552c2990496379a551c0f706f61e5a182c3051f0a2a441028a409537298ca298ab08b472b2c2d14a9382b60052465c21b0b8a232c01091890436251e11c80b89197141c8c48bbb04351d3e465874e8e2b13ec38a47db906620c43ed8fbd128d033e06789d088df110c20c8fc087a30f442374a89a0ee1ea42288f8d0e11292e01f806d1e0a034c7414a3197562be419f8b34938b4bd45c946e780361b9a4d9d351081925a632f8968935f357478a474781964a143a3499f9e3a114479245718bc2188210ac571042a1642174c2e9259925a633089c4847b198455841ed83da08f24afc787136525461c48f92900713e44fb47c5841253223a6ca4b135e081c51346278c4e2544104895e827b0b9409e456183aa15822bbc57711750a261448a608c4f083c3e244d58d0e08ec1208ab282cb05941fd43058afa135208cc26302310bee1308968847b4c5c962862a8033006401683ad0609002e0ad80150a12002c0cac099146203bc3138a6c8017056c00a86870afa002c194821b1b860654325872510060cd462d8d99195e337417d8a1f1376083c4d2400b82b61a1c00a857d06522a244cf85cb047a37fc1ff86091b22380c1358b991b323e74284800b1136133421f8b4d00aa2a2c4b5874d01c603d2544c57d0d0e056c00a8f9d1512172c4cfca77133d2a262b98e030c1237fc2018b9907fe22524cfc15b1f3a00544aac39b108d183e343857d0b95100e284899e832b1b5c30781d7172a4bfc2848dc3032a1584201864b0c8e25540478a8895170eb42ad89b4951338c410e40958a1202548ea4a778a1202548e244038a123fa421f91e70806156a52ec4d902c90fe659c84f9167505961fc865302c9267e2b0819512a905e64a98aae8233140c0bc81188737100c1cd8577295924ce28486cf244e22fa0cac177021e06521c2c6cf133e)) (q (ReplayFast.packedGroup 6 0x9cc3cf87d11d723c3c8bb920f1e4e17342f088691e3d079612d80ab0166003c05883f51cfe218c788817906f60794606437b84b602ac059800f01620fd473f886302e23c8c7908caf0a2e05146de80f70946128424d837b0f2e06fc78e425b815602cc00780b107ea39fc4318f1100ea142c0bc8f21019232b420b841d084a109c2118f1f1e360ddc6b08dd30692173472a825b1e4e112414e848f109a1bd43db87f70c0a180c0d486b8891f05c479180ab195e04cc28b81451b7a015424780f7017d096e20b800f1e42107478f84231e360ddc6b085cd015602cc05883f51cfe218c788837d1e1e0a5c139825b0eaa31d48038e86891f02bc055805501ee221a1fac03902e23c8c00781791e4214fc2cd81470dee1bec381873d0d0239542478f1b07ea105c20e849c891f05c4791803902f2166c37b840f8e062d8c79043f5819202220b8c4931ade3c840b88f1d001e05e405980af016202ac2888e7f0aa2218c20781bf07a23c6c1f6848f0b1e3c7c0e8852f099e0fd21e8cf2101920f443e5908910cd06fe7888eb9037e432c021448f86ee0fb42c79466881f02ac059800f016205c478e84930a2239fc4318d6f1e42105c20e84231e3e3c6c1bb848f2132103c0df448f882e003c2498d6f1e42107478f84231e360ddc1a48e551ac213a405580b3016205c478e85111cfe218c7888445195e123c24886591c1e17740d38fa91e4d14462448f2089ab395424ecdeb1e3d124e790800f02e23c7406f8e7f091312442918e0e84b31ea44334171891a003e79080b3195e3c9400785371e46004c78e809187d6124c24485a8802702bc05880b31e423c9429d8e7f0ede35bc01c80e31e2214dc791817901223c7c0b884170846004c78d8f2706ee0a7412c8c491d0e103e2c7826187da146212ccf2108463c6c78881e584de09dc1398eb91e1e015c6f0417181223c7c05780b101663c8429d8e7f0ede35bc03a80e31e22111c0bc817104de09dc1398eb91e1e193c9078f270b9a0a742a087ad0a22460c3e74171815e02c40598f210a7639fc3b78d6f088e05e40648fb5105d0246790853b1cfe038c78880af016202cc3b78d6f088e05e41b980911eba26e2048cf21083a05e406480b104de09dc1398eb91e1e483c2e68a9e801f3c84792844702f2024478e800f1ade0d2c73f80e31e2200e40678f1f083a136452b82b92035033e01c80e31e2205c4790844702f20324009846d20361f247438703105e09bc13982608027038c78880751e42111c0bc80c9016602bc0558caf082e108c1be93411e363c3c1bb935d052e103c2e680130eb241e487090990e1e4d4c42681bf0356383c09980571caa03fc443401384e60a5c12c927103ca004c75c88b120d6033c0d581af1caa03fc707437d882e108c47f83771e350d2e0d28f21088e05e406480b306961f2c3f3846d082e10742118f1f1e3616bc9ae434b838205e47909089213221340998539028236f407b886725123c6a0b8cf2706963c440718e7f02f23c841be8f530f961f1c24e87e30c0205c224ec179211230821bece7f00ea3c840bc8542869701d4790817901920a7426a8a54801f024478e800f1e4906fe743834b1d71003e790844702f2032423980df1cfe3c8422381790f961f1c84481bf1c2e003a0dfc0e11e220a6c78c40919e423c94223849d0baa3c7c1be85a31ade0384788829d052e0fe47938f0f0f9623fc84c80910866193c78d8e87037d168e7928f21088e168c38587d107f1168e792849d0baa3c7c79084470c2a3c4407185a28c2b0df40bc829d052e0fe47938f0f0f9623fc84c8417104a0ae441745a38baa3c7c0518f21088e05e406485a30dea1bfc3f187d10e41168e73f803902f2168a2eacf21088e05e430a87cb0f9242643d287b90baa3c4407080e31ade39fc01c85a3909a166c2d145d5853a0a5c79381791e421b8c78d803f083206fc1b78869072e09442ea461582f23c84064846d083a35bc0708c371e2112767908f25088e08b46b780df07f239fc7908179019212740a385a38a72162624a8f22893b1f2c3e39099001e000403643f982f23c840648472845b3c84792844702f2032403a83f91c1e06bc11643f99e423c942238179019202cc05880ab07f239fc68a8f110072136478f837d0b46272472a849d0f7a01ba24ec0391e2205e479080c901563a1c24e884d0dee1bfc38187d10b12022224ec0ff195e04cc4b58685092a12747918797028a36f22d1c1791e4203243e3846d0b1329542118f270a271b8c78d44d980ea3c8422381790192107423684d58f8e12a60388f1887f33c940d280751e42111c0bc80c9045b1fdc05487c7099e11b420b841d045905e6790817907c63c8a116cfdb1e3d05e626d80b3045a16940bc422d89b602cc65783f908d63c6c8df83750b2608b405584a91ade014444144a99e4e3c9406480750c2a3c62235c3df1e410fe624684da85970f841ed8f1b05131b8c78e427d89423c72130c64f1e1d097e248853882f33c8426d83df237e3c6a053c7c71bdd025604a826f00420a2405384d904bd029e12f84f702f20be414488db014e002c9de89e484bf0a240bc82f9012a09bc27b881f04be2794005925b014d097e14485d70b0505e60bc8261051105e6165895d014e097c1fc8289082e025413e81788597175c14442818966) (q (ReplayFast.packedGroup 6 0x3473f818b1b7a0514791818f195e45f2021c013001a39fc021818b1b79010e09b81450b12383a009c133195e010c78d80a71c1e02ac0618517026e36f4009837507ce156c7fd83cd0ad6487c944401380863c6c0538517001a39fc05581b31caa3c640db8f25014602d400980c31ade034478e84db01623c7c1bb83ed256e17343ab8f0f0bc23c9c8aa86b316e102c620e88b28157029c28b80a3014e383c0068e7f026632bc09b8dbd015647442ab40ab8146003473f8361014e383c657813721fe36f2053d48f001a39fc0da813313d9028e09980a71e4605146de8d7d001a39fc09980431e36029c79181451b7a145c823868500aa03dc1f18d6f0072028c1f48f1d10d63c7c04182e701fa020c78e8055195e129c3cb8117037e105c6b040a38146156a053c0a71c1e02ac24a84da815735bc01c8f1101563ae47439153219630ea055c0431e3602ac78f837700ae0fb42c7821b0756427499240ab9ade00e420e8443010d029e0218f1b001a39fc09b8dbd02fe39540d38d6f00720fb40538f1d09b6111405183a7082e021a053cf1100ea1b8c4578f271d723a1c57d40a39e2235bc2c78eb91d0e0a4c2a3408b81ee4a22043c0d11f6a0222021c3df1ade010c7ce800d1cfe004c21180d11f6a2d8a021cf111ade021c21187050f761f2c417804310da09bc1398eb91e4e3c3c0f7864f056609b478f85cd07ed021e788842300ea04cc8449099104a3a1c0438dbd00a6044c6de803101ee03e470785171caa069c2a08f270e56219c78e4087828a04dc7918e0f10ce125478e404584b21e82009c449088e3c9c1bc8f24801f108c022400d8382051c29c8f23092a07040a38f2304be05046de853901ee04cc00694c31add00364cf8f1d01ee4a240068f1b233a103c3d5400d81ee4a2424a931e8003003c6b780e11e220004792800d1cfe3c8429d844702f2004c496873e8027003c6b780e11e220004792800d1cfe3c8412d8c56801f0004792800d1cfe3c8429d844702f20324007846d0f921c0c8e7400f9e42108c78d80871e4202cc20b841d26ba3c7a006c0011e4a02cc05780b10ede038c6b78f11001e36f400987310116003472a81ab0f19022e0098705015e02c4059876f1ade00e40438f210192474c4dc808b1e363c7c20b935c8027003c6de80af016202cc3b78d6f00023c940bc90892132213409b81451c1e3c8c24a8f1d00262cc4067400f815e02c4059876f1ade00e40008f25001e194432b81791e4202ac65780fb02fe39540d580a3014e07c43cb836b043e08642be858f04de3c6c21191d31b4e0e5a053c0af016202cc3b78d6f00ea00e40718f111e420004792844702f203247438eb9104a138413b86f7053a0a5c3818f271e1e26e4045837d1e3d028e0718f11015e02c4059876f1ade05e4790805300aa3a1c75c8f1b104a09dc86591d2810f133c79080011e4a111c0bc80c9014e35bc06f8e7f01c63c44051853700263c8c78e8103092a383c0438df303ca3952043c03900ea1cc439990990e0e44ec41282b9010d07960718f1102f200340bf884b026e36f2081c00100263c747928f210a6e3c8c0d784951c1d028e06f8e7f014e35bc0008f250206028c11684d91e3a033e0678f1e82070324790817900023c9422385150fd21f3423940df80023c940d28f210a7607040538d6f0192037c0e3853916563c8c24a834b1e39037e0008f251e4205e453940a79e420004792844701c2037c7888e7f0a76069478c835318ae1cdc3f18514801b003c32a86510cae32bc13980a680033c840068f1b00023c1437a86fb0f5241dc39e88671e3a12342508f231c1e45c478c8e551e5606b46de810302fe39fa081c53f1f4900060068f1b1e42040c78e844503ca124479186f31e3200046b741e5801a3c6c79081031e3a02cc05780b10a721dbc6b7842307a1040e24684a10a2d0036790800d089211141448f26814f2c9c787400d801e1954328865702f23c8405980b1015632bc78c80011ade029c73f88631e220a6c0068f2303ca06a40d68e551c1e128478e827d109a1bd43d485b516620dac78f83490206105c0df427d828a05fc6de41e5807201d400781790192441c74381f124e9003678c80ab016602c40538e7f10c63c4414d80011ade00e403a800f02f2032424684911e3a383c0d6800d0e2e441c09b87b31d0e36f459881f101f622c478f40a79e32068c0008d6f02f23c8401c81711e4614fc052c59b0df61cf47d2400182f23c8406480e101be3c4473f8353034605c479180a50002029a0b8c48d09123c72052c53f028e447c2cd400f9e42003c0f28d6f014a3c6c0b88caf089211142218f271e3a3c7c24c849f08664d120b8c1e51ade05c479180df1cfe051c790853f1f9e029478d81e51ade037c73f800f1e4202ac657803b007a36f475c827d1e4e0dec78e85231c1e128c24d8aa286f70294289427d8006001c00081711e4607946b780df1cfe051c790853f01c23c440078179053a295445387cb1c1e422425083b91e39029e63980a6814b05c479181e51ade037c73f81471e4214fc0708f1102f2292c37d86ff0e7a1f441fc80a50396096e1a98f1883cb05c4791800f1e42079478d825b0a2e1bcc13e425b83ca3c6c12d80ab0166003c05883f51cfe218c78881711e4605e4790884d181a1bd437f826f04ee) (ReplayFast.packedGroup 6 0x434a021c5cd015636f40078d6f08b24d7c78d804900263954075800d04d23c3c0858719234a3c62009cf211e46003c6b780131e4a1164275935f1e3602ac6de80490086383c0c08e7f0a7e2442021c0131e4a003c6b780ab01fe0604a478fbe80273c840078d6f1e46003429b81811cfe069406d81c70e7e1f440218f1b00263d4a021c0db0a6e00340d281c70e7e1f441ee8f5280833c8c0558dbd0076003436e8f2080270f5c0218f1c8023123405a8f24801f3c8406880ab1b7a010400680e71e46004c78d83dd16c6003c382801124f9004e0738f231e4202ac6de804100263c7c20e844307c6021a009c0e71e463c840558dbd0082003400986dd1e49004e042804306ea02ac6de8041001a213400984171fb60d2426780cb1ca902160738f231e4203440558dbd008202140068f1d07ae11140438417083a3c7c1bb80e90692374c72a84cf01960cf2074cf211e3a1114791800d1e4a14dc7e740e79e4202ac6de8041001a3d5c78d80e7002610740448f1e81cf3c840068f571e36034426d8043091a3c7c792928f0e0a420405ac0ab1b7a003424a80b481c34964028843306ee17141d74089815636f400680890086123424a8f251c1e06bc39a8ff50df62132044cf2101a2136c78e8445015636f40208377001a28f403687330dea1bfc3d487d1077200440448e0f09223c940708e55035605aa070c3771e3a136c068800d015636f4020806d0dfe1f4422286f50f520ee400880891c1e06e42488f2500ea020c00080e108b6031c14a84a881c300340558dbd0082034403686f500ea3c9c78c82a900e102260068a3d1fea11148b887091caa3c9488c8348808703847928089079e497c02180e681bf06046b7404388ae105c2198f211ade034422380df0086383a06fc075015636f4006800101d206bc82f8735052a1c8c07a87031b4a39fa044c3cf015636f401d800d1caa03e420b84331e42010c6b780d11c1e037c04440f9a4be039e2db83a681c3123479183e31e41032e0558dbd01d61bd4396816f03523c62064cdcf1c1d02d65998e0e8167105c20e83a900a235ba058cf0521f611ba055ccaf1b86001a021cf2107c6162426d4013909a032c8db40079e42032479180131e360154003853f1cfe02c47078f21016602d478e400780263c6c79080070086038470780ab088a0fa478e40e180aa02c607b80e08157010c0598f1d0156069c05840b380263c6c1f48006815703247918f21000e0f3c0068ff901561bd408440ab8f5241dc1dc80110239010e7908e7f00863c940098f1b01923c8c00383cf001a039c6b781851caa067c6cd873b210202cc05540e781b6003401c884d0dee1bec381873d01124a3c340841709a902ce0218f2501923c8c790800d030a39540cf8d9b0e7a128451e8f1c808703247918f21000e010c0598e7e8087010c70780f700263c6c02a80e18292044a059c3cf14e62caa021cf2101923c8c00383cf001a06bc02190770166047473f80030555010e1e7804281670034059404381ae111c29b91248027032479180431e4a004c1588e7e8027004c79040dfa3de45c2021c00701920e2406f8e7f0732383c790800d00863c12059d0770165037e1c480c9000e037c1cc8e0e81bf068479080c91e4600346cd87390e062d8c6b78185115a3952064c007098e3c84064800d01be3c6c78286fb0e7a39fc06d8f571ade061472a819f038e14ec0b88f2481bf39fc06f808b1c1d037e00383e70a463c72064cf21000e0f3c0098f1b07ce3c8406b8f1d001a062c0bf8d6f1caa00e442686f50dee1cb43818089251e105c78f92890116039c70781a7151205bc6ec8f24802700340c580de800f004c0038f1b001a3c8406480df9eae35ba064c19124b5004e00980071e3600347f18e7f01a600fc06f806d0dfe1f440648f2081bf001c2358f1a819305c47a98f2480273c8c97580071e360f8400981d112fa041c06481fd01be054411d82dd175e4c0a06fd2eb1e460c4c28e40c9800e3c6c791801325d61fcc28e8a35195e056ca32890e80274bac791823b020e001c9758f1b1e460f846588013019231542f980df1196384206fc35d170103260038f1b1e460f84975851d04de00345dd884b13aa35ba021c17f0dea464472a40138a3a02547f890af05b640dc0a8400781923c74003801302ae053473f80df1c1d004e0709288800f032478e800d1e460f6c00984171e42111407c80d71cfe001c3d98042800f105c0648f1d001a2cc41dc8f1f000e496403691b71add03e622283db18da1f2c84490990772001c2cd401381923c741ed800d086a0ddc78f8013166235bc3d7818b030a1cf473f8e55033e366c79040e181923c7400680f701f2383c72a91711fea003451e8f2081bf148c79040cfa63a2622064c05522c20dd419583a8816b003451e85231fea39fc059d171016305fc72a40aba2e2383a053cf0508320dbc9d486f6814709dc44e40438dfe21340c58d6e80270f6c1b9844b11022132006cf2100863c742228013001a39fc0998001031606040c78dbd1caa03ac26d80d7026e051401d8e0f1e4606d405181e30156029c78d836d09223c9478c83b900ee1eac844872f211e343c0b782951e4e135c3b7845b1e3d02ae0d584911e49029e06b8077195e472c78c8f111f660a6c7878db11d0e163c14340a38026))))) (q (q (q (ReplayFast.packedGroup 6 0x261c335941f0be20cac4bf41a789ee2eec4c58b691e7a255a0cfc5f509fa13b20bcc239004102d605a8b16808b19c402241718ae615da0b7cf47111d05b611284d2809700f4025416b8db607120b1c3070e21015e02b822082af38dc1b2415189821b7a0a6c65d15c90526a398b68824b00f43498aa4823b192c909411ba3022c6a08bc4e51551042e04a87d282130b5429541038be2205a07fce3f24c6080207ec0950c4503ee3ba85ce816b02d42a440f98d92151417288f681eb03340ad40eb8cfe0b941c240e9930626241f9897e81cf29345f140e18aaa15342f440c98d0a2d2a05ac0c90dae02d440f40df943e26ec4d2820f13a503462ba8a1915020814569408b829a022a007c627001d033e35780cb8c960cd2064c50101921014065946d0d5d032e27581fa819314043578649117902d605a80991bad02d605a83fd09d6020c280832b0132241c0db885d0762097486f40b5868a0cca059c6e7026102ae71b847a814f08ac0004087955e021604280cb1785021606489f9041202140558663012a1b4404380a7178e161c2cb86410ff61f64357937127ea05a427380b2814f029c042408781562d9c2de8bc50da2198c04a8bcb0d3a181c043408593f2021453080ab1606033c0688b2305a602d41458d990b9200045b3832500d2264a06dcfb91c7a0a2a068c5bd0155033e05585bd01962f0c58189f9019e1e043ba85cf155d033e0658bc316762c0c55789f9178a0b7410485df23622f1c11c8bca8197170c05540b5816a04f405540b593f202d44c980c900d22d9a064c5c9015502d65818b231c4202ac1928000815727e40558bc3179202940058b870bea391455740ab97920cac30e81ff014a02ac58140b19766174419681df046d02965e4865d012a029c5e3869f014a2f2c33f937124d605a412a80b1283e4df442286330c6a19ac3f083210bf60a0436380b3a5de2eda058cbc7112e17c433293b1170d029605282e5014e2f1c5e480952152188c41c8897101a16dc5e2859d044a1a1456383310629029e04290f914c102965e4808514c243e436c80a509ca2f2a052cbc7012a188c44b85f10149021e7ea8b86810b02544fc8085178617dc103808704222f22043c0871676029c09e8b02814f02145e189f9155e081c2fb947b0ef220042de9265178902162e180851796021c59d80951792029c31185f3019a2f1a053c5b7014d02ae4e18aae814f27e45e48b03178a02aca13408584720212043c0871606029c5e4866d13f21a2c055c8330eea0492053c9f9057a021c581826f0b8616f45e18bc51646081c3a993ea8113198408d4087811227e40438bc714b22f2c34e8aaf040a0254053845f0b862f0a053c6d10bee17e45e180a5a90a2e1a044c087178e29645e580890bee2f0c2e286b1017102265e48087178e02543118a591795021e2e6808584de0082022c2bd00870cfc9ca4013a4ca20143be82f10c76117a008c3e31da1003e4b3896f040a256a006c63b153900060068f1b00860fa4000400d80020f3c0558dbd0076004478f800d014e3c82000c0011e3611ac0008f1b00223c7c00784191e41003e00680ab000236f478d80111e3e003c792836f0076004c73f83950f421e9c3cf86ff053e213406f8e54801f000478d804301560034250848d02c61aec79140018086004478f807b0dc63c9c79080d7008a00040078f2100223c7c02183751e460f8c0428f250a6e02cc5ae40859e423c8c1f1800100860dd40088f1f015600342508163016625fa000cf2101ae004478f80430dc63c9c2278375015636f401d80131cfe00340008417010a3c8c1f1806d0dfe1f44436846d1e2214dc79281b70942117496e816310ee47ac06740859e42035c0088f1f008601ec022c48d092a3c9470780b5035e42046878f18801f003c055853100223c7c02186e31e4e113c0098e7f1b7a32bc8bf81810aa639541338f248087136c79080d700223c7c78e8b310f661bfc0558dbd001a4e0a009c00d0026069479080db0a76071c39d80851e42011478d80870086004478f83750165021e0098f210a76036c0088f1f089a069400684711d12071a042cf1d09b6004478f8373211216d4790404580263c8429d80111e3e0034058404380263c8429d80db00223c7c22680ab1b7a0f3c0218f1b00920dbc20c846d0f961e941ca4043808a3c741e780131e4214ec0d280ab1b7a0f9c0218f22808b0f3c0098f21034a004478f800d06e6011478d83ed1e4616d43d7873d1b3501160088f1f06e6004c790853b01b6113420c846d0f9642242da404380760292009c0111e3e02ac6de8f2500263c8c021844b089e3c7479380450076166c37a907709420322022c2cb1e45010e0098f23015636f40068f210a7e0d32009cf25091a136c009404190a631cc3b540139e4a123478e80111e3e02ac6de84911662004c707400f801e35ba009cff71b9d004679080411e36003400886f51e0900460208f1b00261ea483b886700223c72020c01301c202246b740138026010479240138086004c0078d6f015636f400080491e3610cc9618b471ac1010e0558dbd00263954075800d0e3a010c26780ab1b7a004c72a80eb02d9010e22c80131caa003c6b78f23015636f4006800126be3c6c02480851cfe07dc0218ffd08223c747908417008a0f4a042c0eb0e3a) (ReplayFast.packedGroup 6 0x394c90f82510ada030a02ac07700f601d473081851afd0136004802124d609ac17286790cc601cc03b807526a2178c90f8035009a01540a18d4f1af605fc4b081fd1aaa36141588d828287198c1728337030e43a2061c07500f2222c448827f11550276368862b073e4352004c5d7013a030c0a1807500f621c492d8187030600140048d588143248478a40098b920024050807b00ea13242e18d951b260e9c1508d8c818740fc0cd82652956030a0cdd03f013a20740b981f32956099a0a1d03f013a050c0cd81f32961066e04e903f0286066c0f980c38826104406187c083e708a48888a6d26822b3a0cdc07700ea01e4a558da304ca35320a1c09d00ea07cc002903f00f601e46ba826504da09cc90b819b1ab213dc1348d97028621e2134c07700f601d403c8d930a76245449d8269128909ce04e807500f621c46c38173207e01cc2978d9724b6217449c81831aee35641a988f30a1e23d2136c8710cc601dc03d807500f21b248738f150a1617ec35781831ab2050c43e88750c7a22120a1c07b00ea04d40a18d47092236520f9c09d03e6087e438818724b507ce81f809d043e030c22c826704524444203805303e5087e2088229043e44448fd409d82a209b436486b1013209bc331809d014201dc03d807926ce017ca58917f1cae39441428e5b058e399a136c151207e24e42e18925010e246c03b807b1eb2143c3ef87e11022216490688ef125e3ccc91d82e511bd09a62f8862c84cf1f0420941518312496a095c26702a2235c13381dd1766099c48182b703ba1b6c03b807b00ea01e446388b5040a09ec09587610c820b6c3ec839112823f642714267810e099c49a891b09f201ec03b826909be3d64285867725e224e2134c6d50cc61f743ef87ff0f8609a449485c911f63f5448985ed0b862492134c01b04d2131447d42698daa198c03d80751faa244c234842b071e16e4492426782f6140ca36922c84bf070c92a40fd810e096c00580fd16b22bd425a8fbb10662bd455080fb13d503f612f825b152609642be81d1148a03f41118b6a84bf025431c425b84b6097c07e85bf04cd03f62fa8a9304b21974a13883501fa29ac0be84631781099e133825f04b62f6404a8087160e17d419f84971565099e12d815b168a056c334825f0bea16fc59f856502b614b212fc15b00162cbc043825b001609642df825f15fe2ec4a1388330eea2aac2e789f484bf002c5278a9315ea0cfc9ea850f02fa2e1212dc00b1526096c0afc15f00bd096e005825904b6288c51989c3041226aa12dc5bf010e096453285f504b61a849b38a5e84b713f42424259812a09642fb8eb70c462ae212cceb7012a17dc12c825b26f9096612c8833012a120412dc6a126ce2ab212cc0870afa12d40e8942717cd092e266851d19cd086641b821884774374149422d916e029c473422186522f5c20f89f3014e2bf210fc0330af208820f9c21f03e608861318220844f080455442218bce24342f5421990ba0a4a108c03d0521080610081d316ae20dc2c782a30402464c1088b570b1e0f94136926a842320dc0af935d158508062e18f5b16ae16dc100867f14b219941728533070a2d2a100c243257a1a220fed369249107c617d802083df159438f41e5865a0c6a0f1c67d25e238a430f852a83bf056c1c6413185a6086a00dc5d70b9216f400d925a805b0b74339877f0f2a31c4181859f08ee045481d401b805a4e7c192902b0cc6077c299801b1bba0f3492f80c30bca27b445d401b8cc6077c299850702f200b4098801b02ee21fa098c5070a061b5433b939f064a40ac80e865303c617943128c0f02621d0a0f1c677203a195c329858d146e25da0efc84f0a0e140c01686d50cee170c9cf83252056198c16984e515c200c460781df026212bc84f919483bf00bc00d900d115100c66ee9194805b1b5433b85c3273e0c948158663005a00c400f847f078e294c1c0925b03be14cc169869715ad077e92f86d507921794134862506ce52440e78cc8838f38ec94541c59f624e947db4007800e093477040e18cc6480c0708f38837f2fdca0085f5173d06e60a0800e8367106c36040a384a2028a0d5c7890e9506a634c80ac834f1b2416686170c5504f616e8d6b067e4e5c125882681ff165c55a40e9812a1f52056c50715e1011607f80ad01d22da405c804514b2262207fc957015a03a45b48045131225c419685b7073a029c4c340ad815a03a607f80e9131602ec4b6813d12c617dc3b4845e827b03fc074898b0da2198c02289890176088c357898709ee15942eb897f0bea1b12074c0e901ff06a44b640e98afa07444c690a910661ff43ba896d174e258c37c82f112fe18fc9e18584815b170c5b44045808a069c0d581d1131a17f40d94045815a26140d386d10cc61abc27b81ab03a22634022897916d217bc32f80bb044e205c421825510aa4eac4b882e5067605a435a903f130502b60d386d10cc61abc27b81ab16d21734056929b01d23d82022c1ab008a0b4c5b481a712ae04f44b886ab036501160d58b6903a226344ab81a712c6011409e897101fe06ce2de8986808b255c0d5896316d207444c685cd12f201144b883fb1e7625fc4c180e909f63d820d5c5c3034f069c4b641a98412255a0d3c98b034e06a405d81d116d2263405ec5ef017906a64c580bb0b6e)) (q (ReplayFast.packedGroup 6 0x19ac854868712fa07f62df8bd883f3021c04a81d3106e0804347868b0cd642a425a8c7d0b7e2f34559892b03f2217447589fd0f8a2f520fccbcd04b22992002c0052351010600280408097001402541f3800a418a0f4c00514b506e60028c7280c3001403041ab800a449a038c00500e106a600290728153001405441a7800a150a0cdc00520cd061e002910682ff001415d4151800a355a0a6c005114d050e00293dc8257001495940f9800a417a07ac0050e1903ae002871681c300143fb40b1800a423a057c005214502060028fd080ef0014811405f9b5a05744cd4011802202044f0401180be141c36b813300ee42a441980110d5e033439240778afa31f202fc60f03fe1b5c2be805f1c06182450d821a80bf04cc2be81d1002220cc85489750d1d00463fe859716d9003600686251e29003604880770d62017c2be800d151e289c10d874d00222702006c0af0aca024403b874d01c217dc93288050efa02c4075813325da003454e81a905ba0b7c17b8b0f15ba273c118819f188a1bb2075c0b100ee1d3405780e10bee4994402877d0afa086c0488327283a3b3456e82bd139d02c607584b31fbe0c8c358805f079e16f403b874d015e03842fb9265100a1df417882db016215f410d809103522ce407a82bd158903d64ac84b7140903ae03b8a5904e9038603b8a5e81631b2433a8663035502be2de8abd012201dc358805f0afa2d24538820f04362824008c2bd00222b62048c675015a22fa03bc8db00ee02bc0d48090815f01dc05680e080ef1b2433a857d106e4c240d38077112a074c38981b280ef15f4984883700ee02bc11b40778d6215f498485bd0d9219d40d9885d0546023447581ed14a6039411d857b03b203e403b40919fbe1ac402f83cf0afa0e9c41b84c9098201dc7ef866305ea0b9404840ad8d32006a03bcbc10cea01dc04a84b30d922ab4043899116022ce43f887750b9e27da03bc01b0fd50036351800c80bf2f0411c8bc100be01dc0e885c917d22fbca528f5f141617bc04a84ed158101de2e2842916f1017e343805f01d603d448080ad00ee02c2056ca99148e278410289c3015a2baa07ac05f0b8a03ae07a80eb114a24f496f88d111f224fa07ac93702b6281c58888d515760b7441987752916139453740eb8d9e03ac0ab8f3081d71a1c1b440c394be09645dc405f80be0cac02f81d10d0e030c075801481871a1c2df8a5903f2002c19480f480bf017c06180bb153207445238b5b28e618742fc8b7303fe13f40a640c38b8a030c00a86870b7e086c19481f901ea1d3412d8c971b8503d65888be5014e281a061ca590f0e532c061842d17ca19ac52840c39232289c8dd825880bf1a1c061805f01d749ac172867f0b7e1ba202fc05f0029030e0e8805f0185039e0758362815b46ec186409d83e2226a03dc9af014d01e618581e880ab2fd4506822b1629010e625813f185d0016002804310661a2c33589290b6e01e4002804310661a2c335892900f60edc02a85bf03a101e60028043106601e202ac00500aa010c419868f096a01ce34380a480ab010c419800511aa01540218833025623a202ac07b000a010c4199427125219ec42f404380e601ec87c807b015a07fc0398d6501ea05f4073805f00aa0adc04e85fb11be010c49c40f5812e01ea056c775015a2334a0d88de81cf001433688de815b01cc87c807a80f342a449c4075a1f2002a039c0ad00e607fc3b1805500ea01e4460827b057a2282056c76300aa01d449288c12646228204eca6d00f702b4002892f241a205441a90a900f6027449c407b80f601e404a90ea815b039c0568aa91295039e056800501ce205441a90a90d162534335817e81cf02b40738929124a001434385ba81cf01ec03c856923ee17644a685f10656245a056c0ad000a01541a880c384020052056c787125202b44198813000a01541a8801500f601e44a5856915be176a056c0050d1619ac3c38928813b001434784b301590156002809d01ce01540cd814280ab001407a8151013a23bc0ad80552152030c4a740f591de001407a80e7013a001411c90a912990546073800511de054404e88ef000a42a40cd8187018623620cdc005013a42a407388ef129a030e30880c2830f07fc104820f000a027485488ef1172170444540e7813a039c002417f8b6e24a2095c0050cd204aa0a8c15b013a050e472866d02571a2c00240e78b6e030ea138928813b23bc04e883310260014492920d01ea24ba04ec09d1422001204ec00501131a1ca3981790b0501dea39866526e228bc3c54073800a0cac30e40558b2e4974906404da6e2139c9fa400980be1b2c3468fd4800b24d40958be1207e246c00288cd11be013400488db010e13e435088c1122617e404488a0809b021c00488ef207e001402688df00aa24e2026c8c311c2233c02682dd0dc2228a02ac33f00ee01ec7ac90a7061d0136470833f128500160028009004249ac2f185e1013a0024010926b000a178c02a866305ca19e49a8903f009a09ac0398035018626d44d9802901cd030e0a89370800b4dc4026800900f601d406180051afe0c8c0a18d5902a3060c92d414380f601d446585c30372359a061c15126e10156026817705d10136004802124d609ac0268055105a0c8c5cc86790cc6087c083807700f60614a6190d51cb6) (q (ReplayFast.packedGroup 6 0x8dc16780bb0d5a198c26381e10c4a01545eb89b71922328c6548ca50236166429f8537193e31e465383c310c5015631286ad03c21994077821b0266056c0a4815103aa2a6c3328c9118f214fc02a41518cca086c54d8ca28293199410d8d17194a32f468f80d70892037c12680d1007a0a9c0d4834719e9045e08980bb01de0adc08b41198232004208ecce502330f6467041178cca198c10d83290b9600046728c97098e26dc06f803d049a0c1475880e7051e4e5c06841138176192c86640bb81764b2406784bf01de191c31285e700410416332830b0922325c6758cdd19d21acc06840cf8cca198c2e540bb855a091c121801d005e058c32580f1247a044a022c8170d4e215407d401193c22a5c00886d10cc63f5400885c316d2011405d84ed0bea2d6205cc65f0d4e1df440b88550f0219bc2b2835f27564c0c19f924522961c0407686010bfe04d40a640458ed200465b780450172033c0a4865d017615f4549809b1066205c008851a819f2a5c5b780cf022e2da2067d473017304645b4810516de01145b480cf017104660228b6f0cba02ec549809b106a02543e985ef16d902b604a8816808b251c5b48b6f008a02b4325811d02320e4452280bb15d22a5c5b284fb2819046600580bb15ce290c54a8ba92819045e79e89e0808b2dbc4a3811721f22912008cb690022080c0224117813620cc5b48475152d029e330941d2026029a082c201017102b65b4807b9b8603f2026c02d01ce1b345e8402d81ce2f44056805b00f601341938b05012a27ec558823d0cfa13242de8bcd04562b8c53188db02be2e245e785f10d3e15a40168842815b01ec07380ad17a101ee0738bd1009a16f458289fb01ce2f4403d8bcc809b039c5e886c90cc64fd452c8f150f0e142c5e785fb179a15a43579371009a05a45dc88d30a122e2207cc2eb16ed039e33e80e710be033a004c17d0011039e0738787158d039e04486870662257a067c089002902ae01a81f8812346ec11c86cf1f3a19f437780210122039a044c089022e02aa044c089015703e4082802101561a1c367899d0a121abc7eb90090c8a3ab449981e3065a076404785611ae2056416280cf0806211c25685e10c320e6c8bd81cc820b03e405586cf176607040ea81df0cfa1b0c28580950632021a07cd2fb03ba03e40828e810a420b444cb40f98d0e02ac43d810501f2445a082c1dd0a0e4bec367842f181d03e636781dd01f24bec74085210d7a031c0f2808f02d502ae99780ab039e3cc40ec801724d502ae08289371e62268436792f901f202aa082c9371e621b3c43d8509261e055a07cc2af06cd036e0d780f8806b2aa436588c90b8644445548201006a16dc7108117065200545eb822d0656163c0e9883710ba10442bf808d03f9017e10289bc80bb02d40fd93510cfa28da01ac32b044e170c08b83290b6e036c30e85c50b8616dca3980350002046c02e88b701720a4c36586251856086202ec00117ae08ac5798afd08d24f1a01ac0350c3a17142e185b728e6000408d80b91776400492c818f0322140c561805f1f7e017412689dd04ae3e0a01ac5c5023216dc2e1861d17ae085412281170b2215bc194822d0c9a02e40468bbb01261b2c0c48191006a04140d94119842a38442c8856f0b6e091430e85c3022e02d4110410b85664fe42b840fba7563ccc22a833f05ba1e743be86f106aa0d5ca0d900301b206940a840a78d4246aa02dc9d902162cf42e1805b15b627640858b3d04462cfc5a18329002a0e74053405b80b6276408582011679016e10f8b4300b62aa4114405b84622d14043825b0a16143c59c811903fe03ec59e821700b504661188087168a096c2878b390a16087c5a188f10232059c59e93c50c39059e1118b451682087c5a1865d0d3a08c404a8b3f284e4fbc41941198232140c0b386eb10b9096e10f8b43168a088c87e85fb14da222210fc9d90b862cf4085c25b01f72a341118b3f0aca08c404a821f15b603f45a1810b168203ec5a2869d0d8a17dc51d941b0ef220344ec89ad071503ee1118b3f151a03ec4ec410b8b2e1ffc2f7869f0cbe08c4085421f84462cfc2b28267168217bc10f94431685087e2e4821e84cf197c118809504462cfc4ec90f9147617dc71f88011d3629645a2423193b251cc59e823104b70824546423197c22d0c12d8adb013620cc3fe9473167a08c42cb90f91681096e5f08b4328e62cf41118b3f07062a32118d47304522f845a14229967a28ec2fb8223167e23744ec42238b7a2a345a1822928e62cf44ec8209046228ec3c38b45215220cc11187fd0b2e2d02118c5bd168608a4a398b3d151a2e9c6f88b4484531e1c1188b410b7a2d0c1118a3b04b208a2118cb45151a096c2db8b3d0ace16f411891351685096e2f78228846308244ec42298b6e2cf207dc56501f62024a57838a843f1b442188b2912f601a44ec42058d7e2a1a0fec015044107e62b681f9119616420fccac32816182c26e856d1e5a1b2c332867d18120e9413588a883af026c419865d102e188c3508bc083a312d404340af869e1e44057409b83a2026c345866b215207f20e8c68f013642a40fc897509661b5c0eb854a813707e4a39868f09661a2c33586670c6218cc1c3809b1be23d7c2a7851f098607443af8b7d09764dac44c8ad511d907e60fc868f0d16) (ReplayFast.packedGroup 6 0x19243eb811f01ae040403c83cf07b20f7c09683a70dc6105c2538d0d19a61334223853119de01c42384079800a004408d83eb07d2336468e8ce71a02111c03c803f197a047467a411b802200143228649094e0fb408d8ce119be33341b6803f052209441278c972292000208dc0050cc60cb4185811b19f633446818ced196a111414d81b1049e06aa08dc005007e046c6868cd319de32dc223811d83620a6c1278186823700fc002844510ce0db48448291023a046c66d824f197d04760028cb3049e333a08dc005036204ac058829b1955040600287d70cc6345c68c8ce5092a3424228810100220fb41968cff061646746798cbb211204aa080cd1908a233940028cd70fae1ab433286a90cc60f3c1ea84cd19fe157c3738823197633cc12782990362238c08040d7800a1aa431580f1023e00ec08d8d17098e12540a980d682370014354862b01e2047c0948ead024e1f5c01d86450c92047400884c7094e3ac408d8160823b0014354862b01e2047c01d86450c920f7c09686e3094e054c08e412d9a02125408b411f8c8a192463285a1124e004437183df18bd046e68e84470266053c0a58c8b189611cc87d938280e31f1c14d8070822f33ec1ec8cfe81ef001466b812119a903c608a80050d5218ac33286450cc619242d089270b4a172a031c00514cd00ee3228649096600ec08a84aa8077001403187d70075018e6328063021a311a031c0f701e24a2403140f182963392031c0050d5a1994331928b29863394651843f05260cc412489b68077047c1f1803b0a6e046c3e587cd21321d2439e806302663c146fb884d270603c408b812d02aa052c628412d9862053c6174117834a072a078c66519be325c60f821b14a60264682406387c6004425980050c8a192425584a7021a018c66680f11e1203dc945803f01a6325a031c00507c61aa4315866306620cb403c82f906ce045c0318c39170630d208bc105022e0a3a01dc00507c61aa4259862b0c8a198c3248cdb18d200ec67484a7065a043403c82f9025a313465f928b024a329a01dc3e3002216fc0978ce90266001466d86a902960c7c626832f00760b2465f412f8c96198c67483290616433208fc0050cc60d4408f8cdb18d233a4198814f191a0d4c67b411f8d521ab425985590a6e021a08dc537088e0f8c2394117807600e401e8c3303163062082c10504a2093c6484105800a32541268caa81df28a465140d7823a0042069c25110dd02ee0028cd319de321c3b68c2280fb001464a80d50cc625cc0368c91026604fc64b832d0616314a031c6650296071a02ac03f007a3272002c0050c8e018c06980ef00c6001432380d70176015432580630c8a0c541ad80d3025e04a400286ad0cca1aa433183cb078a128400882d30aba086c394851d194a224c446807d02da32f2077c49501af189478940d380c60154002864b1d29018e02a80bb06a200142c9864b0c92169c2d680ef026604142d5811b01a6321c6478c51190604dc15481ad1862018c1e783ed190a322406b81e880c71994008831100c5034e099866301a604ec6308c6b18ba114c15481a3016203848448737077a07241e79164822704cc3328141027630bc0e38c52820b015405d8665061604140988c96820b015418580ef026602ec00285a71e62198c0ff811305a6092c08286de822716fc00240ef80aa089405d82b70cca198c07781290226045a077c64b0176015408d8225056e198c0778117063e05748608c96822f266c4ab8751013503be32580bb00aa046c077811682370d6c924411780aa02ec3328117190103be02a80bb0cca03bc62d8117863e044e169800e81df034c01e80050b5a19242d5805501760be41a8864b0cc6068408f90811fea1cec37d81cb00da14c41e78bb50999015605d80050b261994323866301de0b3c16b821b1d5a1894089835b02363c4c1e580c700aa05244db815b022d052663c8ca318a6326c6548c91089208d208dc64b1b320cd2089c0bb0cca03bc10d8663192e26dc0ad8a9a817702ec07786630652199410d8c97136e0c1406f80e701a20cfc66e40bb93c61914325866301760ab45a540bb81de406405d8649000a04a412081130022199410d82f9056e198c08d8c79191226dc18283e301ce435c068411b8c92001412080110cca086c86a811b1946306462983e307be21cc6528c9d0e4605641d387031866105c6d2411b8c9200141208011203239645c98a4d0cca191433189b703a2227c08881591a2e12b41ef91611a01044e008866519ca0f7c1ec8cdf19c20e9c1ba8a8a8177199410d86ad0cc60cc43928c81060a046c00740558cc6049c097832d141d001605d8055000a198c07786ad0cca086c3928331136e003c182811301c6320408dc13b028e070c62d8ce70746124493041138c8e191432582d9147e0c5400a40058cc6015433280ef04360b3c05d86ad0c8a192c0898005133626dc6488c97257631e418e8c9b0282051c09682a51866329404594c30922327421f8ca70ece069c651400581de02ec331866504360b3c43d8417023632446518c970c4a172c06b92bb19520f3c63c8c9b054e001208dc0ef02363bd45ba411b81de045e3328a9a800b068c00241138cc6199410d832d192e00044db824d02b627ea02ac6650cc6172c33280ef022e086c0898ead05ae)))) (q (q (ReplayFast.packedGroup 6 0xc5df807b007e00d40018dc3177200f45df869d012a02f201fc003007a1734299403d800600f45df86b11b86160c061403da1f22ef201dc00328c900e60018dc2806f000c7ea401980064a6a00bc0b90089001606c81a50101000e3258337002e00dc4f3803b09d606ec03f80030032001432286a907de12fc6d188eb036640d4a5540378076005c2758459000a1ab43328037052608ec5298e3b081a22c421f40378076005c275845900fe006432386a9006e368c0ed839f1fc100de00c80051ebe23ac0104017807600fc0018019079e142c00286a90072005c08280550c561f5c2fd806f0dfe1f4403b826f007a014c67c8037193d00f600c80cb007200fc00b810500aa0f3c00287d700de1bfc3e88077007606ec354862b056611842fd800307de1dbc137803f020a006401d850b0922131c4ab8037022631e200bc0cb007200ec0dd86650436436c01d80050c8e1aa4315801701ca02dc01d801900060fbc24880050d5218ac23086ad21b610f4322803f0b7e192c331913d063a02440fe403981961ab43328043007e04141c480cb04aa00642df803b000a1aa431585fb08c200e402080e7227900e600286a9003218ac2fd803f020a000c1e7803b0a1600e46698cb7193e0a6401e8c4904de00da01cc005007606ec06586a90c56005c3eb8039011e014201cc03f020a00641e7805319f200e401e8c1880a700fc0828019079e001466a8cb91942309414c803d04ee3122028c005003223ac2e6803b0376032c354862b002e0fb401f8105079e1ab4332805103020ebc2b1836b1352133c0298d1104223282029c44b03d5010e52990db08763412020c6650cc628743df8a16807f000c00c83cf0076142c00286650d5218ac2df91490bf64c5c19792c90516007401980371946325464f92b11926325c22282970616314c64d81ad13a203d48448417075e219c64e40378cca198c4db80e700e1000e00c83cf00760014354862b0fae16fc1f583e90782000c6808cd91a2e00fc01b8ca500c6034c09086fd1a261dc404f82711fda332c464810a806f001466c80190b7e0f3c33286a9043607b413781bd1979000e00c800507d20fac354862b007619940018041006e015486f807d04350106001810d003200141f483eb0b7e1f5c354862b008200ec332806b0dea41dc036821b03da09bc03c804300fa014c86f407d81060264046830927e214a410e4043800a010c61c8c47120a30d2036c00300320f0400286a90c5617ec2df803b0a161994331806d013e3fb4464810b00f9027e00286a90c5617ec01d850b0cca198c30585e100fb0a2c4db8071a1fa0342036c003021a00641f4804100761ab46198c53027e45c4637934f030a10fa035c019079e0014332806d026604fc0218c59038e034c03e4003800a1aa431585fb00320fa41f585bf0fae010401d845d079e1ab433286470cc610dc04f800322924b2415a807100aa17ac14587cb0c42426407389b700f9000e086800500321f5c1e7866500d61f2c84c800300da01bc0998043038e0412001c00300a9027e00c803b0a161ab4331809509fe1e8c53c4071803200141f485bf0d5218ac01d845d079e1994323866322924b2415a85eb013e0a2c99e935901ce26dc65187b5193901ae00280190fae0f3c332806b043609bc001807900e200641e7800519ae2dfc66a407980320f3c0028078800704340028665006e000c01f90df19a233fc65a8cfd18be30fc0c58443053204fc0a68c8480ef00641e7800500ee01e666881bd196901de00287d700320f3c07b8071837a32e45bf8cba80d7001400c87d7079e198c02a810500de1bd483b806b01ee01dc5bf8071197631940a3887305920be48b38ce480ef00641e7810500de1bd48378c63194232e43938cf080d700641e780050fae0154082806f0dea41bc32d8cd1182233fc65a8c9d19fa317c2218299037a1c9c09f8077099601aa038c019079e00143eb810500de1bfc3e886f520de199433180f716fe32ec6518c65053206f43938125027e01ac1378421136d0106250803a8033010400c801107b60f8c68440418032004400286a90c561b8c7a5401980760014332801908ba01040518cd91a020e9c76f837522f2128420b8c290ab6519c6338c4b00f201c465240a3891a00ea020c01900220f7c01d848d1a2d006600880190146004433283a7022d006600880190082028e1ef90108083045c00840198032342c0028cd301aa1994356803b0d52198c3158041099a12440998c61014610ec02883ad0066451c65b824f10ca33ba051cd09000a334c008866506ee279c08c94671fd6028a020c00519a61994008803b0aa20104683837713ce519c051c0ef04a202ea020c03b0aa2321c2988d09000a334c06a841708863f943e381b919dd0066332801100760f6468b80190aa2028c2d98d110896031c0208ca2818f199452940419912001466b8251008233ca051cc89000a335c33283770ab6519c6238ca302820b0c67940198cca00441ec8d17082e00ec0028663099a12440998cd718ca0064688837713ce519c61380a31945006600883d9000a335c354862b02661994356801907e2112c21d80cf0b4e031c65d819d0285031e01d84610c26023c06340798b5a0412035c0d500d501c613b87e4807703c401d80050d5218ac33286450cc6) (q (ReplayFast.packedGroup 6 0x1c42fd80410d6a0202041c035001617d400180730d3a020c3ec808100e1020e1f98f59010d010e06b8f82803f011404680bc800714240ca81f125b6000c05a82ed003e174a020c0410106005c02140d99132265206bcf8909ae398a039c4f909f601ca06ac3cf077100461da801081a70f5400840cf87b20042066c3db0021032e1ef801080cb0194008406780ce0042064c3e1002101a60348010818f0e4c00840c387c60042006c4f1001902f6279800c816f13d400640ab880a0032053c40900190286205800c81371004006408f89060032046c5030019021623e800c809b01345e9404b81aa012a035caa9001300242e480110cea170c06383510f0e01ac20a8909074e02f40428327106e074c1518a53079a0bd2042c0090cea02dc04280bd001219d42e193091212023429540858012170c2e480110f0e023c00f92dd0109023e00485c3017a4c2433a890902121d12035c0c30012170c984925b0d964dc49fa88fd03060624050400980721b2c20a867d00d600d453a80090016023c3608015013617ec312890b234603a2035c6cb0072105401080c30156002c0488a75001a021c038806b014e018a063c0bd09ca016a061c039077502f601c81788177326436240b9871e004205bc6cb0d85027e00885bd1dba0e8404f85ad1d0d02be2e88bb30db200b40ea818313ad002e0058bd0815b002c5eb40a5801626da04fc00b13b9026e005891e8133002c403409180162522047c00b2949020e0058b5080f3002c5c7407780162bf203ac00b166d01ce0058ba080e3002c55b406b80162c2a031c00b14d1010e0058b1a8083002c602403b80162f7a011c00b140100565ed800b81ce27bc03580630076008c0058687015e0ca400a92c900021604418883d1f7a027c1158b04802b01ac00a80af0d0e018c194821b0076008c19a86570ca201e4743401580d602bc00a80431f3a018c035804111963e2c15b8687001600ec60e8023065214943148581146229d441e80910f3a11942fc8b3d1e5e28e2035c01504ca01ac16a83350caa1dec0b7406b84ca284a031c015007649ac96482e5019a1a1c0644043962600ec4c7404194ee255201dc03b0b6e002c2df804080770b9400a803b04ca380c00a403b802a010c2b980710d06018c23b8073010e01ac2b9868300c608fc4d3803a80d7005428286090dae18ac243806b203101ce00a8573001a039c04d85b700161f6c5e94043802a15cc038868300c611dc01c80430b6e039c006809b002a15cc047874f0fb61192021c0150ae601c403b80150ae6289201dc5730c3608fc789401581ce2aa400a40258722003200ac0390042009400a86d905a6260400a402581ce0084012803b01360b940398043014901ce0058095013620cc48e865d1816040c5d54043906a002c40d8bcf07e62e22012c021004a00ee01d801505ca020a012c0e7037e002c5fd90a91066247432e80ac8047010c0118531004201cc4f7802480e702ac0124043806a009600589fa804700e4043400b80863cec005809b106a15f432e800d011e008c2f78073003343e45c6400b80e6002c01282e50032020a012c075004a002c04d883303fe1d6c1c48f4500e5009605b80730afa02e42848099077e009205cc07320ae0094131810f0222174a05bc0750016026c41987fd00e602dc01281ff1e8a0e2438d40b780e601d4005809b106602dc083810f022245ac0ff90570f26174a05bc0750016026c41e879d106601cc28480990172041c8b581ff076202ec05b8906817714240bb84bc8173142404c809b107a1e749348199016e05dc04c823b0f1d02de0e082b700d60d6402d407580e601d4005809b1066204c3fe8073156a03fc2f7856706e101ce2be8073015f00ec43d40a389de0032039c039012a00e407e8073007209640518965016e003401c80fd013620f43ce883b0fea0be402d84b92456402c31781c304be037414d83190362143405740b780723cec07e40a59e760032051c03901ce15f434380fd04b2008404a80a501360b9453588350c461ec40b2800d10360fc46ff8ac6813f2c745668b5301f6301a048c00d0d422942047c0e7001a026c41a865d08c6075c60b83411e7a27aa044c011091a0bd2042c4c9079e236c220408380064b6a040c661108501fe7ba8f6f09ae397202ec53d07de0042001c00300b901f6001917e80f7000c299407980062d3a03bc00313d101c60018abe80df000c90f406d80060dfa035c0032395018e001865880a72fc454d4043807203f2020c0410022014c02d8ab10266039c0318043107a2c140738bd31bda0b743ce91b910520cfc4288dd51e5e115414e81a501b2372405840638006370c0e8405581b20202029c04100222df45588053132a039c021883d0f3a20c43bf88330eea016c5829245264204d4981405381ce2f4a028c0032459010e91781748083000ca32887b02b60104021404582f60032021c08917a50106008804503a2010c022922f10623ef40208084808b000c85c404382b62ac2020c0030db20b4c4e5938d001900f617a8010801b003455640178d3a198400b402d80061aba006c02d0082021c01e800d0d3a27dc0cf85d7170900fe25b8010805b2f8401e400d800600f45e086c9001a00fca38802c80832ee401fc5c3007b00f45e080e7177d00f635885831772) (ReplayFast.packedGroup 6 0xd609a81f280670cfc16e86610d3a1e0437887830eea20ac42d879b28364c0c0768f3306ae0d5410681a5057e09e40bf819b102e1fa423c85350a29008e19f82dd0cc20be434e90030046209c3c08783034a1dd43cd941b06aa0afc13c88170a6a003409981f2805f0b7417c85fd0bfe18042fd802f045600340998033067e04f48d880230f021e0c0d287750f36506c0258354806701ac0528a6d00ad00be017806b014500be055833f05ba19842ff86010cde1a740029003248a165411781150052142c0d780210f321dd441582f3283611dc023821309561d04057907701c2019439a402186ae00841aa4029938e4e5c010c1a100a90016378878310b61e6c80f8357000a0d5200fc2dd067e19bc01182ff104e06943c087830eea1e6c2e7805506a9000618580008007000c0004015811a0002006c09d0001001e000808d00b9000600380630002125405682e5062d001e0358063015e00f4024809a8003018c05780630042018c00084950002018c00a896b0922122c03580350116001c00a80350dca064c00687770075001e0da80b28003021403180af01060244004806b000225a4501869d000e007c4988071012a4b0440b8ed710aa0e8c06f80b91e6601e403b401f80d6029c137808f074e4b0400f818d03223bdc6e58d7a803f389c6e6813712ae372c0ae807d1af5001e000809100d6018c10d8a531c7609bc13092c11c4e001c0278d7b1b9604cc09b928b1b99001e05380288003020c048806b005e00040038a531c76007a014c03d26ca18aa00fc06300d609840318015007a497c2469365079a008405a928b1b5a0202003c09100d60e9c041809100d600bc743801500c6189405d8009007a007c05b8525078e008405a802900c600f4246925f002a00040418093083e016404080730b62001a00fc063091a497c1e68381003e179403d885d02e60102017c247048a03140198e4d00fd00ae01780c3005500be7ca80cd1f3500ae0678f96803b00bc015801d017e09ac2f340bd9e06033477c405f8012280a005c00b00bd02ee00589c48173002c18240b78016293205ac00b242d000e1918002815f131400140ad8cf2000a055c6770005029e3688002814b002c5aa40a38016277a02dc00b00b5028600589bc813f002c548409d80160c9a046c699000501be0058a2080af002c52040498d2a000a01fc03f0005010e00186d10b862c142fa803715e900fe046925a806301d401f4029908e027200ac0030b920052010c4c90005005600192ed00064bac00185c300863dc4014802101b2021400a850924be123401884388087027c0014031830200c2014c0030092010c010806f0052255c02b8037074e119ca1f85b9278e0a3400040578006008402b8edd0b86003a037c0490006010c010869500de3b740508037074e50fc2dc895716be04e2050c0030b860084007406f88ce163c9348f7d2049012674980431ba200847b88049002a12544628e2c8087000c037802100863dc4042925f0b86073406c406f807a010e944831100061a442c5806e8063010c05e4021800600c474980a103ea00840c686950059028600180750da602847c3803f010d02860018075092a005404fc69500d6026e01b83a6806301d40a3814114923e1c6e8808b006102660678efa81231424047d25b0005022600185c313f5006e87c89cc8017000c00d8699001502162de800281071b4c001408180ce032c7468f6f1c4e3ddc7ba844f03420a9c29d81f280ff0f3401e4031892a00f2005c0030bae000c03a85c3074e01fc00580810436294c018803c81030e9c0418ed68017000c03f85c300ea0e9c004801b03fe0204068800b011202142878e81074502161d38f75010701a4960408180061b54041407f8006170c03a83a70daa01fc06c895701023b5c00780839e7201f456b4081800616f42e186d50436171c1698d8a80ff3ca400140798a1e021203bc0030cee142c28784b1011a497c05140758b92000a039cbb104562bfa038c3ff0005018e975800280a317d405c883e808b08ac35b4041819601fa01dc043019e3dfc72f84d71ef100d606580cf1ed9009e022800c80470b743388526804338b409f8f86802b3dc40698f7a8017023402840038012000c03180150d42008c01c85830042025400581ef01590086004803b0006018c00a86a100f600e42c18dff012a021c00587ef07e2143c2fb8071041e1a9c58c8026802b01147ce808d005a0054010869b011a00d407c800d0aa60102010c08d0042021405b4021802a023401680030d3600342a9819705060ce4754809b10fd00560468009000600840398015014e007c05b8461145901ce5cc8338802b02340018021006a03e400a80418506226a00ac08d002a007c0db915a802b000c0108041112a023401a80f901560054071889b012a000c0108b4d04ba3844005809100e602b42b28331014a02ea039c5bf0662029404f401583ee0052020c1cf0c1900d604780a1016d000e004803900050056042800c8007000c01a800b00e600542b38041011a011432f8099066e195c04a80b707e24a0a039c041008a2d1a020c041168e000c0398041007600d40058015013202bc9b8807100f20fcc03a801700ed01e62b3865f250501060b4800300f200d400585f5000601cc057803b0d3a020c00a8a6d21f2))) (q (ReplayFast.packedGroup 5 0x2ae40428ab300ea1a74053800500a200dc5504005814e13dc016400180ea01ac2fe800500022c2400080050016005400383a7000e26c404b80df017a030c04c400b8b2601d42fd85fd000a0004584925f0bca195490980108003164c2fd8003001a000403a806b003e002c007821b002a030c05e400b8bf6164c00680750002007c035821b0006002c0a280c9019a36dc1888ef08017002c02989be801729f454d400180ea00340058003002a164c2fd800100d6003c10d801d1df6007e1728010803b00542c985fb0b32007c762400180d217ec006859305ca0004008c0a7015601b431580b7079900060328011001617ec00e800d00d6086c00a80050bfe18042c980211df602e41a180b10e92379c0008f36804300542c985fb019e071400fc01d0001004600a802a800300040b881e6801b43e4005c5fd001601d400180691331002e053869d00ea01ac50a802d09ee014404889f0800b01d4002801f0bfa2ad42fd806b013e0be42c980a100160034536806e801b01ac17c859304de202c103821b01a6033400a8ec51de63df4122400580ea007c00285ff0c020be40068133067e26fca0980c104561e6c3c191b105fa019c17180da800b007c2fe85fb000a2ad40358a6d1455001600f85fd0bf6001455a8a6d13450016002822b067e004417e865f0aca0084171822b067e17fc300866f004e167c407879d06aa008c1ab4027822a00541d984af0a16271c9cb802382760532008c65f0aca001401082e305c208ac19f85ff0c0219bc3c087850de21e0c3fe880d10b61e6c0918f3306aa0d5c16081a501d61ecc01180110336082c0638584804703541b682510b090086337869d10561e048d840058156005419f85ff0c0219bc23b8641000a08ac8d888270f0a142c40682ef02450016320833f0cde00840028300804311dc0558015022a4294014401f8bfe1804337869d0cc20b740118565004e0054055805b067e007c1158005248a045401480210a161e6441584770955009e011941d0bee083ca1040238bf600bc011806b014e09bc16e80b901460bc4115877921563e841294023805e0b7433085ff0c0219bc34e80230b2a08bc0199245006a404c40c941b260608340139397007606bc0798860807704dc9814027805e19bc30085ff004600d4809941b0b2a08bc01992450d3a0b74330881908ee4c0c19f82790076271c8a5850b09ee1344013403b834242846e48060806b19bc30085ff005e16541178033248a0cfc16e86610d3a1e6c42b835706aa3ccc0d282bf02fe3fd401a87d304f20bc43b9864301e6210201ac1a505ba198429a803526061dcc32184d10151) (q (ReplayFast.packedGroup 3 0x1422f85f501222e2a000c05b00d6002c0018007001e0034009800100222c12009c00d0099002e006806b002600e4026866f0002021c0e180310015004e035800d1329004616e833f0089003e044800d800e15f40488013041200343d8800e801b016c0088013001a024400a85ef0bea00640214015800e004c104800e8027024402d8011000e19844f585f500262fc401f871509f627fc00b801a8027016c0008765139a0b942fa801309f60092008c0a7006e001c02f820900122e442fa800f80720254009400d800208ac19f800c801708cc01f4007800e002a006d3ab0d6e215c31f84a4801701ac55840078012) (ReplayFast.packedGroup 0 0x6b010a00040048bd90d3a2f3400389fd0412)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37086 : (runProg 6 (evenMask 217) (s37086,get4 s37086 0) p37086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h42 h64 h78 h84 h90 h93 h95 h104 h106 h107 h116 h118 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37086 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z869,(R (R (R Z5155 u42 42) u84 84) u106 106),Z869,Z869⟩,⟨Z1902,Z5848,Z1902,Z1902⟩,⟨Z2843,Z7204,Z2843,Z2843⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4026,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1102 u30 30),Z5302,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6310 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7416,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4484,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),(R (R Z5465 u42 42) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2382 126),Z6614,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3372,Z7556,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4839 u42 42) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1701 65),Z5703,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2581 u52 52),(R (R Z6996 u28 28) u104 104),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3574,(R Z7753 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z915 u90 90),(R Z5195 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1936,Z6070,Z1936,Z1936⟩,⟨Z2877,Z7241,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4151 u42 42) u84 84) u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5363 u42 42) u90 90) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2233 107),Z6378,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7458 u95 95),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R (R Z4564 u42 42) u106 106),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1427,Z5498,Z1427,Z1427⟩,⟨Z2435,Z6706,Z2435,Z2435⟩,⟨Z3422,(R (R Z7592 u28 28) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),Z4887,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1750,Z5736,Z1750,Z1750⟩,⟨(R u116 Z2642 116),(R Z7043 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3632,(R Z7795 u95 95),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),Z5241,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,Z6142,Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z7273 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4215 u42 42) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1199,(R Z5395 u90 90),Z1199,Z1199⟩,⟨(R u107 Z2274 107),Z6446,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R Z3259 u95 95) u125 125),Z7495,(R (R Z3259 u95 95) u125 125),(R (R Z3259 u95 95) u125 125)⟩⟩,⟨⟨(R u4 Z557 4),Z4643,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1562,(R (R Z5613 u42 42) u106 106),Z1562,Z1562⟩,⟨(R Z2475 u64 64),Z6900,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3488,(R Z7638 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z758,(R (R Z5080 u84 84) u90 90),Z758,Z758⟩,⟨(R u107 Z1793 107),(R (R Z5767 u42 42) u106 106),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 Z2700 116),Z7100,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3672⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3915,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u93 Z1054 93),(R (R Z5270 u42 42) u106 106),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2023 71),Z6206,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7356 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4339,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1250 57),Z5437,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2320,(R Z6542 u28 28),Z2320,Z2320⟩,⟨Z3319,(R Z7528 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z595,Z4769,Z595,Z595⟩,⟨Z1652,Z5659,Z1652,Z1652⟩,⟨(R Z2505 u104 104),(R Z6949 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3527,(R (R Z7733 u28 28) u95 95),Z3527,Z3527⟩⟩,⟨⟨Z803,(R (R (R Z5128 u42 42) u84 84) u106 106),Z803,Z803⟩,⟨(R u4 Z1833 4),Z5821,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2761,(R Z7153 u104 104),Z2761,Z2761⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3786,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z879,(R Z5167 u84 84),Z879,Z879⟩,⟨Z1911,Z5858,Z1911,Z1911⟩,⟨(R u120 Z2852 120),Z7211,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R Z269 u14 14),Z4046,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1114,(R (R (R Z5317 u42 42) u90 90) u106 106),Z1114,Z1114⟩,⟨(R u107 Z2217 107),(R Z6330 u104 104),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7437,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z443,Z4494,Z443,Z443⟩,⟨Z1370,(R (R Z5469 u42 42) u106 106),Z1370,Z1370⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6634 u104 104),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3378,Z7561,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z687 78),Z4845,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1712,(R (R Z5711 u42 42) u106 106),Z1712,Z1712⟩,⟨(R Z2586 u52 52),(R Z7005 u95 95),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3606,(R (R Z7760 u28 28) u104 104),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z924,(R Z5201 u90 90),Z924,Z924⟩,⟨Z1945,Z6086,Z1945,Z1945⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z7250 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4166 u84 84),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1149 7),(R Z5369 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2237 107),Z6398,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3200 126),Z7470,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4571 u42 42) u106 106),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5588 u42 42) u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2440 107),Z6887,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3428,(R Z7598 u95 95),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z719 7),(R Z5061 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1760 u106 106),Z5741,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 Z2647 116),Z7061,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3642,(R Z7803 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,Z5252,Z969,Z969⟩,⟨(R u7 Z1987 7),(R Z6151 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),(R Z7283 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z334,(R Z4266 u90 90),Z334,Z334⟩,⟨(R Z1207 u56 56),(R Z5401 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 Z2278 107),(R Z6474 u104 104),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 Z3291 126),Z7500,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z573,Z4666,Z573,Z573⟩,⟨(R Z1574 u29 29),Z5627,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2480 u64 64),(R Z6912 u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3501,(R Z7689 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z5087 u84 84) u90 90),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u107 Z1805 107),(R (R Z5772 u42 42) u106 106),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7121,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z3979 u84 84),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u93 Z1064 93),(R (R Z5275 u42 42) u106 106),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2041,Z6222,Z2041,Z2041⟩,⟨(R u57 Z3019 57),Z7370,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4367,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R (R Z5444 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2332,(R Z6558 u28 28),Z2332,Z2332⟩,⟨Z3326,(R (R Z7534 u95 95) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z599,Z4782,Z599,Z599⟩,⟨(R Z1658 u94 94),(R (R Z5666 u42 42) u106 106),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u57 Z2518 57),(R Z6954 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,(R (R Z7737 u28 28) u95 95),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z817 1),(R Z5137 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1847 116),Z5826,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7158 u104 104),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3801,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z885,(R Z5174 u84 84),Z885,Z885⟩,⟨Z1921,Z5923,Z1921,Z1921⟩,⟨(R u120 Z2856 120),(R Z7218 u95 95),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z289,(R (R Z4127 u84 84) u90 90),Z289,Z289⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5346 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u107 Z2222 107),Z6350,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u116 Z3105 116),(R Z7447 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u78 Z477 78),Z4510,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1381,Z5482,Z1381,Z1381⟩,⟨Z2411,(R Z6654 u104 104),Z2411,Z2411⟩,⟨Z3385,(R Z7578 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4860 u42 42) u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1725,(R (R Z5716 u42 42) u106 106),Z1725,Z1725⟩,⟨(R Z2611 u118 118),Z7018,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3611,(R Z7767 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R Z5207 u90 90),Z935,Z935⟩,⟨Z1955,Z6110,Z1955,Z1955⟩,⟨(R u57 Z2938 57),(R Z7254 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4176 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5376 u42 42) u90 90) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2241 107),(R Z6411 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3211,(R Z7480 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z540,(R (R Z4576 u42 42) u106 106),Z540,Z540⟩,⟨(R (R Z1446 u84 84) u90 90),Z5600,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2454,(R Z6891 u28 28),Z2454,Z2454⟩,⟨Z3445,(R Z7607 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z725 7),(R Z5066 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1764 u106 106),Z5746,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2657,Z7075,Z2657,Z2657⟩,⟨Z3649,(R Z7823 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u4 Z982 4),Z5260,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u7 Z1995 7),Z6174,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),Z7301,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4284 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,(R Z5406 u90 90),Z1222,Z1222⟩,⟨Z2296,Z6502,Z2296,Z2296⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7517 u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z579,(R Z4751 u84 84),Z579,Z579⟩,⟨Z1606,Z5636,Z1606,Z1606⟩,⟨Z2487,Z6926,Z2487,Z2487⟩,⟨Z3512,(R Z7698 u95 95),Z3512,Z3512⟩⟩,⟨⟨(R u78 Z788 78),(R Z5095 u84 84),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1819,(R (R Z5777 u42 42) u106 106),Z1819,Z1819⟩,⟨Z2735,(R (R Z7132 u28 28) u104 104),Z2735,Z2735⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z4002,(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨Z1077,Z5287,Z1077,Z1077⟩,⟨(R Z2054 u56 56),Z6246,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3031 57),(R Z7402 u95 95),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4432 u42 42) u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5450,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2344 u125 125),(R Z6578 u95 95),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3339,Z7539,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z626 78),Z4801,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u1 Z1668 1),(R (R Z5671 u42 42) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2542 121),Z6964,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3550,(R (R Z7743 u28 28) u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z845 65),(R Z5144 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z5834,Z1871,Z1871⟩,⟨(R u62 Z2780 62),Z7167,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3818,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5182 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1925,Z6046,Z1925,Z1925⟩,⟨Z2862,Z7226,Z2862,Z2862⟩⟩,⟨⟨(R u78 Z293 78),(R Z4138 u84 84),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u7 Z1135 7),(R Z5355 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2226 107),(R Z6363 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u116 Z3117 116),(R Z7452 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z499,(R (R Z4558 u42 42) u106 106),Z499,Z499⟩,⟨Z1391,Z5490,Z1391,Z1391⟩,⟨(R u107 Z2428 107),(R Z6678 u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3412,(R (R Z7588 u28 28) u95 95),Z3412,Z3412⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4864 u42 42) u106 106),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1736 u42 42),Z5730,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2632,Z7031,Z2632,Z2632⟩,⟨Z3615,(R Z7779 u95 95),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3862,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z943 u3 3),Z5216,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6126,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z2942 57),(R Z7261 u95 95),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4187 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1183,(R (R (R Z5381 u42 42) u90 90) u106 106),Z1183,Z1183⟩,⟨Z2261,Z6426,Z2261,Z2261⟩,⟨(R Z3234 u64 64),(R Z7491 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z550,(R (R Z4587 u42 42) u106 106),Z550,Z550⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R Z5609 u42 42) u106 106),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨Z2461,Z6895,Z2461,Z2461⟩,⟨Z3470,(R Z7623 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z742 71),(R Z5072 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1787 u3 3) u43 43),(R (R Z5762 u42 42) u106 106),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R u116 Z2694 116),Z7089,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3663⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3885,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1046,Z5264,Z1046,Z1046⟩,⟨(R u71 Z2018 71),Z6190,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7343 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4311 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R Z5414 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2313,Z6518,Z2313,Z2313⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7524 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z588,(R Z4760 u84 84),Z588,Z588⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5653 u42 42) u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u104 104),Z6940,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3521,Z7714,Z3521,Z3521⟩⟩,⟨⟨(R u78 Z798 78),(R (R (R Z5117 u42 42) u84 84) u106 106),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u4 Z1825 4),(R (R Z5782 u42 42) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2744,(R (R Z7140 u95 95) u104 104),Z2744,Z2744⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4011 u42 42) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1089,Z5294,Z1089,Z1089⟩,⟨(R u57 Z2100 57),Z6294,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3048 121),Z7407,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4474 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z5458,Z1341,Z1341⟩,⟨(R u62 Z2351 62),(R Z6598 u95 95),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3353,(R Z7547 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z632 78),Z4826,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1694 65),Z5685,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),(R (R Z6992 u28 28) u95 95),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3568,(R Z7748 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5150 u42 42) u84 84) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,Z5841,Z1897,Z1897⟩,⟨(R u62 Z2792 62),Z7195,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,(R (R (R Z5156 u42 42) u84 84) u106 106),Z873,Z873⟩,⟨Z1903,Z5849,Z1903,Z1903⟩,⟨(R Z2848 u56 56),(R Z7206 u95 95),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4030,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,Z5308,Z1103,Z1103⟩,⟨(R u121 Z2126 121),(R Z6314 u95 95),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),(R Z7418 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4486,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),(R (R Z5466 u42 42) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6618,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3373,(R Z7557 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z682 78),Z4841,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u65 Z1703 65),Z5704,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2582 u52 52),(R Z6997 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3575,(R (R Z7754 u28 28) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3824,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5197 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1937,Z6074,Z1937,Z1937⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7243 u104 104),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4159 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R Z5365 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2234 107),(R Z6382 u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 Z3181 62),Z7461,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z522,(R (R Z4566 u42 42) u106 106),Z522,Z522⟩,⟨Z1430,Z5501,Z1430,Z1430⟩,⟨Z2437,Z6884,Z2437,Z2437⟩,⟨Z3424,(R Z7593 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5057 u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1751,Z5737,Z1751,Z1751⟩,⟨(R u116 Z2643 116),Z7046,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3633,(R Z7798 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),Z5247,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),Z6146,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2948 57),Z7274,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4223,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1203,(R Z5396 u90 90),Z1203,Z1203⟩,⟨(R u107 Z2275 107),(R Z6454 u28 28),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3260 u95 95) u125 125),(R Z7496 u104 104),(R (R Z3260 u95 95) u125 125),(R (R Z3260 u95 95) u125 125)⟩⟩,⟨⟨Z559,Z4647,Z559,Z559⟩,⟨Z1563,(R (R Z5615 u42 42) u106 106),Z1563,Z1563⟩,⟨(R Z2477 u64 64),(R Z6908 u95 95),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3489,(R Z7648 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z777,(R (R Z5081 u84 84) u90 90),Z777,Z777⟩,⟨(R u107 Z1796 107),(R (R Z5768 u42 42) u106 106),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7102 u104 104),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z3935 u42 42) u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1056,(R (R Z5271 u42 42) u106 106),Z1056,Z1056⟩,⟨(R Z2024 u104 104),Z6210,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7357 u28 28) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4342,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1251 57),Z5438,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2321,(R Z6546 u28 28),Z2321,Z2321⟩,⟨Z3322,(R Z7530 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z596 u68 68),Z4772,(R Z596 u68 68),(R Z596 u68 68)⟩,⟨(R (R Z1654 u94 94) u95 95),Z5661,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R Z2506 u104 104),(R Z6950 u95 95),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3528,(R (R Z7734 u28 28) u95 95),Z3528,Z3528⟩⟩,⟨⟨Z809,(R Z5131 u84 84),Z809,Z809⟩,⟨(R u4 Z1836 4),Z5822,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2764,Z7154,Z2764,Z2764⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3787,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z880,(R Z5170 u84 84),Z880,Z880⟩,⟨Z1914,Z5859,Z1914,Z1914⟩,⟨(R u120 Z2853 120),Z7214,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨Z270,(R Z4123 u84 84),Z270,Z270⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5321 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u107 Z2219 107),Z6334,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7439 u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4498,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1375,(R (R Z5471 u42 42) u106 106),Z1375,Z1375⟩,⟨Z2401,Z6638,Z2401,Z2401⟩,⟨Z3380,Z7563,Z3380,Z3380⟩⟩,⟨⟨(R u78 Z689 78),Z4847,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1713,(R (R Z5712 u42 42) u106 106),Z1713,Z1713⟩,⟨(R u116 Z2589 116),Z7009,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3608,(R (R Z7762 u28 28) u104 104),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,(R Z5202 u90 90),Z926,Z926⟩,⟨Z1946,Z6090,Z1946,Z1946⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z7251 u28 28),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4167 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z5372 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2238 107),Z6406,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3202 126),Z7471,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z531,(R (R Z4572 u42 42) u106 106),Z531,Z531⟩,⟨(R Z1443 u90 90),Z5590,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2444 107),Z6888,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3430,(R Z7601 u95 95),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z720 7),(R Z5062 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1761,Z5742,Z1761,Z1761⟩,⟨(R u116 Z2648 116),Z7068,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3644,(R Z7808 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z971,Z5254,Z971,Z971⟩,⟨(R u7 Z1990 7),Z6154,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),(R Z7284 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R (R Z4274 u42 42) u90 90) u106 106),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1210,(R Z5402 u90 90),Z1210,Z1210⟩,⟨Z2286,Z6478,Z2286,Z2286⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7508,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z575,Z4679,Z575,Z575⟩,⟨(R Z1577 u29 29),Z5628,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2481,Z6916,Z2481,Z2481⟩,⟨Z3503,(R (R Z7692 u28 28) u104 104),Z3503,Z3503⟩⟩,⟨⟨Z783,(R Z5089 u84 84),Z783,Z783⟩,⟨(R u107 Z1808 107),(R (R Z5773 u42 42) u106 106),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7123 u104 104),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R Z3986 u90 90),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u93 Z1067 93),(R (R Z5276 u42 42) u106 106),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2048,Z6230,Z2048,Z2048⟩,⟨(R u57 Z3020 57),Z7379,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4422,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5446,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2336,(R Z6566 u28 28),Z2336,Z2336⟩,⟨Z3327,(R Z7535 u95 95),Z3327,Z3327⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4787 u90 90),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1659,(R (R Z5667 u42 42) u106 106),Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z6956,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3545,(R (R Z7738 u28 28) u95 95),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5138 u42 42) u84 84) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1852 116),Z5827,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7163 u104 104),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3803,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z887,(R Z5176 u84 84),Z887,Z887⟩,⟨Z1922,Z6030,Z1922,Z1922⟩,⟨(R u120 Z2858 120),Z7220,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4128 u84 84) u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5347 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u107 Z2223 107),Z6354,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u116 Z3106 116),(R (R Z7448 u28 28) u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4515 u42 42) u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1388 u95 95),Z5487,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2417,Z6658,Z2417,Z2417⟩,⟨Z3386,Z7581,Z3386,Z3386⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z4861 u42 42) u106 106),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1728,Z5725,Z1728,Z1728⟩,⟨Z2613,(R Z7022 u104 104),Z2613,Z2613⟩,⟨Z3612,(R Z7769 u95 95),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u3 3),Z5211,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1957,Z6114,Z1957,Z1957⟩,⟨(R u57 Z2939 57),(R Z7256 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4182 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5377 u42 42) u90 90) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,(R Z6414 u95 95),Z2242,Z2242⟩,⟨Z3231,(R Z7482 u104 104),Z3231,Z3231⟩⟩,⟨⟨Z546,(R (R Z4582 u42 42) u106 106),Z546,Z546⟩,⟨(R u93 Z1490 93),Z5601,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2455,(R Z6892 u95 95),Z2455,Z2455⟩,⟨Z3446,Z7612,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z733 71),(R Z5067 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1765,Z5748,Z1765,Z1765⟩,⟨Z2658,Z7078,Z2658,Z2658⟩,⟨Z3651,(R Z7826 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5261,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),Z6178,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z7314,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4290 u90 90),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u120 Z1223 120),(R Z5407 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2297,Z6506,Z2297,Z2297⟩,⟨(R u126 Z3302 126),Z7518,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z582,(R (R Z4752 u84 84) u90 90),Z582,Z582⟩,⟨Z1614,Z5638,Z1614,Z1614⟩,⟨Z2490,Z6932,Z2490,Z2490⟩,⟨Z3515,Z7705,Z3515,Z3515⟩⟩,⟨⟨(R u78 Z795 78),(R Z5096 u84 84),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1820,(R (R Z5778 u42 42) u106 106),Z1820,Z1820⟩,⟨Z2740,(R Z7133 u28 28),Z2740,Z2740⟩,Z3703⟩⟩,⟨⟨⟨Z194,Z4006,Z194,Z194⟩,⟨Z1079,Z5288,Z1079,Z1079⟩,⟨(R Z2055 u56 56),(R Z6254 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3033 57),Z7404,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4439,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5452,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2345 u125 125),(R (R Z6582 u95 95) u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3341,Z7542,Z3341,Z3341⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z4802,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R u1 Z1672 1),Z5680,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),(R Z6966 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3563,(R Z7744 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z847 65),(R Z5146 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,Z5837,Z1879,Z1879⟩,⟨(R u62 Z2781 62),Z7181,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5185 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1927,Z6050,Z1927,Z1927⟩,⟨Z2864,(R Z7233 u104 104),Z2864,Z2864⟩⟩,⟨⟨Z296,(R Z4142 u84 84),Z296,Z296⟩,⟨(R u7 Z1137 7),(R Z5357 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2228 107),(R Z6366 u95 95),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3120,(R Z7454 u95 95),Z3120,Z3120⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z4559 u42 42) u106 106),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R Z1392 u95 95),Z5492,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2430,(R Z6686 u104 104),Z2430,Z2430⟩,⟨Z3413,(R Z7589 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z4866 u42 42) u106 106),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1739,Z5731,Z1739,Z1739⟩,⟨Z2633,Z7033,Z2633,Z2633⟩,⟨Z3616,(R (R Z7787 u95 95) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3863,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z954,(R (R Z5237 u42 42) u106 106),Z954,Z954⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6130 u28 28),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z2944 57),Z7265,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4190 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1184,(R Z5391 u90 90),Z1184,Z1184⟩,⟨Z2262,(R Z6430 u104 104),Z2262,Z2262⟩,⟨(R Z3235 u64 64),(R Z7492 u95 95),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4623,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5610 u42 42) u106 106),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2463,(R Z6896 u104 104),Z2463,Z2463⟩,⟨Z3471,(R Z7624 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5073 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1788 u3 3),(R (R Z5763 u42 42) u106 106),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u116 Z2695 116),(R Z7090 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3886,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1047 u29 29),Z5266,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u71 Z2019 71),(R Z6194 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2965,Z7347,Z2965,Z2965⟩⟩,⟨⟨(R u7 Z343 7),Z4322,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,(R (R Z5433 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2316,Z6522,Z2316,Z2316⟩,⟨(R u126 Z3306 126),(R Z7525 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z591,(R Z4762 u84 84),Z591,Z591⟩,⟨Z1649,Z5655,Z1649,Z1649⟩,⟨(R Z2502 u104 104),(R Z6941 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3522,(R Z7723 u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u78 Z799 78),(R Z5119 u84 84),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1827 4),(R (R Z5784 u42 42) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2745,Z7145,Z2745,Z2745⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4018,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1097 u30 30),Z5296,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2105 u42 42) u43 43),Z6298,(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,⟨(R u121 Z3055 121),Z7408,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4475 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,Z5460,Z1358,Z1358⟩,⟨(R u62 Z2356 62),Z6602,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3355,Z7548,Z3355,Z3355⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R (R Z4828 u42 42) u106 106),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u65 Z1695 65),Z5689,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2556,(R Z6993 u28 28),Z2556,Z2556⟩,⟨Z3569,(R (R Z7749 u28 28) u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5151 u42 42) u84 84) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1898,Z5842,Z1898,Z1898⟩,⟨Z2825,(R Z7197 u104 104),Z2825,Z2825⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,(R Z5165 u84 84),Z875,Z875⟩,⟨Z1905,Z5852,Z1905,Z1905⟩,⟨(R Z2849 u56 56),Z7208,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z247,Z4035,Z247,Z247⟩,⟨Z1105,Z5309,Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z6318,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7419,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z436,Z4487,Z436,Z436⟩,⟨(R Z1366 u28 28),(R (R Z5467 u42 42) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2388 126),Z6626,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3375,(R Z7558 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z683 78),Z4842,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1704 65),(R (R Z5709 u42 42) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2584 u52 52),(R Z6998 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3577,(R Z7755 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R (R (R Z5198 u42 42) u90 90) u106 106),Z917,Z917⟩,⟨Z1939,Z6078,Z1939,Z1939⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7244,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4160 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R Z5367 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2235 107),Z6386,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 Z3191 62),(R Z7463 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4567 u42 42) u106 106),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1439,Z5502,Z1439,Z1439⟩,⟨(R u107 Z2438 107),Z6885,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3425,(R Z7594 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z714 7),(R Z5058 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1757,Z5738,Z1757,Z1757⟩,⟨(R u116 Z2645 116),(R Z7048 u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3635,Z7799,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z967 u84 84),(R (R Z5248 u42 42) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1984 7),(R Z6149 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),Z7275,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4230,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1205 u56 56),(R Z5397 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2276 107),Z6462,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R Z3261 u95 95) u125 125),Z7497,(R (R Z3261 u95 95) u125 125),(R (R Z3261 u95 95) u125 125)⟩⟩,⟨⟨(R u4 Z561 4),Z4659,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1571,(R (R Z5616 u42 42) u106 106),Z1571,Z1571⟩,⟨(R Z2478 u64 64),Z6910,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3498,(R Z7668 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z5082 u84 84) u90 90),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u107 Z1799 107),(R (R Z5769 u42 42) u106 106),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7103,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3947,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u93 Z1058 93),(R (R Z5272 u42 42) u106 106),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2031,(R Z6214 u104 104),Z2031,Z2031⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7358 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4347,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5439,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2323,(R (R Z6550 u28 28) u104 104),Z2323,Z2323⟩,⟨Z3323,(R Z7532 u95 95),Z3323,Z3323⟩⟩,⟨⟨(R Z597 u68 68),(R (R Z4774 u42 42) u106 106),(R Z597 u68 68),(R Z597 u68 68)⟩,⟨(R (R Z1655 u94 94) u95 95),(R (R Z5664 u42 42) u106 106),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u57 Z2509 57),Z6952,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3530,(R (R Z7735 u28 28) u95 95),Z3530,Z3530⟩⟩,⟨⟨Z811,(R Z5132 u84 84),Z811,Z811⟩,⟨(R Z1839 u52 52),Z5823,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7155,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z881,(R Z5172 u84 84),Z881,Z881⟩,⟨Z1919,Z5871,Z1919,Z1919⟩,⟨(R u120 Z2854 120),Z7216,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4124 u84 84),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1125 u118 118),(R (R (R Z5342 u42 42) u90 90) u106 106),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u107 Z2220 107),Z6338,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7445 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4500,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1376,(R (R Z5472 u42 42) u106 106),Z1376,Z1376⟩,⟨Z2403,Z6642,Z2403,Z2403⟩,⟨Z3382,Z7565,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z691 78),Z4848,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1718,(R (R Z5713 u42 42) u106 106),Z1718,Z1718⟩,⟨(R u116 Z2590 116),Z7010,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3609,(R Z7763 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z930,(R Z5204 u90 90),Z930,Z930⟩,⟨Z1948,Z6098,Z1948,Z1948⟩,⟨(R u57 Z2935 57),(R (R Z7252 u28 28) u104 104),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4168 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5374 u42 42) u90 90) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2239 107),(R Z6409 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3205 126),Z7473,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4574 u42 42) u106 106),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5593,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2446 107),Z6889,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3441,(R Z7602 u95 95),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5063 u42 42) u84 84) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1762 u106 106),Z5743,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2649 116),(R Z7072 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3645,(R Z7809 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u4 Z973 4),Z5257,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u7 Z1992 7),Z6158,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R Z7286 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4275 u42 42) u90 90) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1212 120),(R Z5403 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2294 u106 106),(R Z6494 u28 28),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u126 Z3293 126),(R Z7512 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z576,Z4691,Z576,Z576⟩,⟨Z1578,Z5633,Z1578,Z1578⟩,⟨Z2484,Z6920,Z2484,Z2484⟩,⟨Z3505,(R Z7693 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z785 78),(R (R (R Z5092 u42 42) u84 84) u106 106),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1814,(R (R Z5774 u42 42) u106 106),Z1814,Z1814⟩,⟨Z2719,(R Z7129 u28 28),Z2719,Z2719⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3990,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨Z1072,Z5285,Z1072,Z1072⟩,⟨Z2052,Z6234,Z2052,Z2052⟩,⟨(R u57 Z3022 57),Z7398,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4430 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5447,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2339,(R Z6570 u95 95),Z2339,Z2339⟩,⟨Z3328,(R Z7536 u95 95),Z3328,Z3328⟩⟩,⟨⟨(R (R Z624 u14 14) u29 29),(R (R (R Z4789 u42 42) u90 90) u106 106),(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨(R u1 Z1663 1),(R (R Z5668 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),Z6958,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3546,(R Z7741 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z840 65),(R Z5140 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1858 116),Z5830,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2771 u125 125),(R Z7164 u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3805,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z897,(R Z5179 u84 84),Z897,Z897⟩,⟨Z1923,Z6034,Z1923,Z1923⟩,⟨(R u120 Z2859 120),(R Z7222 u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4130 u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1129,(R Z5352 u90 90),Z1129,Z1129⟩,⟨(R u107 Z2224 107),Z6358,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u116 Z3114 116),(R Z7449 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z493,Z4527,Z493,Z493⟩,⟨(R Z1389 u95 95),Z5488,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2423 u43 43),Z6670,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3388,(R Z7583 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z4862 u42 42) u106 106),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1734 u42 42),Z5726,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2626,Z7023,Z2626,Z2626⟩,⟨Z3613,(R (R Z7777 u95 95) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u3 3),(R (R Z5212 u42 42) u106 106),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1968,Z6118,Z1968,Z1968⟩,⟨(R u57 Z2940 57),(R Z7258 u95 95),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4183 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5378 u42 42) u90 90) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2259,Z6418,Z2259,Z2259⟩,⟨(R Z3232 u64 64),Z7483,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z547,(R (R Z4583 u42 42) u106 106),Z547,Z547⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z5602,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨Z2458,Z6893,Z2458,Z2458⟩,⟨Z3447,(R Z7613 u104 104),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z736 71),(R Z5069 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1768,Z5749,Z1768,Z1768⟩,⟨Z2665,(R Z7086 u95 95),Z2665,Z2665⟩,⟨Z3656,(R Z7843 u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,Z5262,Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z6182,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R Z7322 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4292 u90 90),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u120 Z1224 120),(R Z5410 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2300,Z6510,Z2300,Z2300⟩,⟨(R u126 Z3303 126),(R (R Z7522 u28 28) u95 95),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z584,(R Z4753 u84 84),Z584,Z584⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5639,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2493,(R Z6936 u28 28),Z2493,Z2493⟩,⟨Z3517,(R Z7707 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z796 78),(R Z5097 u84 84),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u4 Z1822 4),(R (R Z5779 u42 42) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2741,(R Z7134 u28 28),Z2741,Z2741⟩,Z3706⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4007,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5291,Z1082,Z1082⟩,⟨(R Z2056 u56 56),(R Z6258 u95 95),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z3045 121),Z7405,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4443,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1312 u28 28),(R (R Z5454 u42 42) u106 106),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2346 u125 125),(R Z6586 u95 95),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3351,Z7543,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4803 u42 42) u106 106),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u65 Z1689 65),Z5681,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z6976,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3564,(R Z7745 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z849 65),(R Z5147 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,Z5838,Z1893,Z1893⟩,⟨(R u62 Z2789 62),(R Z7192 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z913 u84 84),(R Z5188 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1928,Z6054,Z1928,Z1928⟩,⟨Z2865,Z7234,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z302 7),(R Z4146 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),(R Z5359 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2230 107),Z6370,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7456 u95 95) u104 104),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R (R Z4562 u42 42) u106 106),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R Z1393 u95 95),Z5494,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u107 Z2432 107),Z6690,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3415,(R Z7590 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z705,(R (R Z4867 u42 42) u106 106),Z705,Z705⟩,⟨Z1741,Z5732,Z1741,Z1741⟩,⟨(R Z2635 u52 52),Z7039,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3619,(R (R Z7788 u95 95) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3864,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z958,Z5239,Z958,Z958⟩,⟨(R Z1975 u118 118),(R Z6134 u95 95),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2945 57),(R Z7267 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4206,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1193,(R Z5392 u90 90),Z1193,Z1193⟩,⟨(R (R Z2266 u42 42) u43 43),Z6434,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨Z3254,Z7493,Z3254,Z3254⟩⟩,⟨⟨Z553,Z4628,Z553,Z553⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R Z5611 u42 42) u106 106),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨Z2469,Z6897,Z2469,Z2469⟩,⟨Z3472,Z7627,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5075 u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1790 u3 3) u43 43),(R (R Z5764 u42 42) u106 106),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7097 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3895,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1049 u29 29),Z5267,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2021 71),(R Z6198 u95 95),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7354 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4330 u42 42) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),Z5435,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2318,(R (R Z6534 u28 28) u95 95),Z2318,Z2318⟩,⟨Z3317,(R (R Z7526 u28 28) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z593 u68 68),(R Z4766 u84 84),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨Z1650,Z5656,Z1650,Z1650⟩,⟨Z2503,Z6943,Z2503,Z2503⟩,⟨Z3524,Z7727,Z3524,Z3524⟩⟩,⟨⟨(R u78 Z800 78),(R Z5120 u84 84),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1829,(R (R Z5785 u42 42) u106 106),Z1829,Z1829⟩,⟨Z2757,(R Z7147 u104 104),Z2757,Z2757⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4019,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1098 u30 30),Z5299,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6302,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7410,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4476 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1362 u28 28),Z5462,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 Z2362 62),Z6606,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3357,Z7549,Z3357,Z3357⟩⟩,⟨⟨(R u93 Z641 93),Z4836,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1698 65),Z5694,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R Z6994 u28 28),Z2560,Z2560⟩,⟨Z3570,(R Z7750 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z859,(R (R (R Z5152 u42 42) u84 84) u106 106),Z859,Z859⟩,⟨Z1899,Z5843,Z1899,Z1899⟩,⟨Z2836,Z7198,Z2836,Z2836⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z877,(R Z5166 u84 84),Z877,Z877⟩,⟨Z1909,Z5856,Z1909,Z1909⟩,⟨(R Z2850 u56 56),(R Z7210 u104 104),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z268 u14 14),Z4042,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1108,(R Z5314 u90 90),Z1108,Z1108⟩,⟨(R u107 Z2216 107),Z6322,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3071,(R Z7434 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z440,Z4490,Z440,Z440⟩,⟨Z1369,(R (R Z5468 u42 42) u106 106),Z1369,Z1369⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6630,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3376,(R Z7560 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z685 78),Z4844,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1706,(R (R Z5710 u42 42) u106 106),Z1706,Z1706⟩,⟨Z2585,(R Z7003 u95 95),Z2585,Z2585⟩,⟨Z3579,(R (R Z7759 u28 28) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,(R Z5200 u90 90),Z922,Z922⟩,⟨Z1940,(R Z6082 u104 104),Z1940,Z1940⟩,⟨(R u120 Z2913 120),(R Z7249 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4162 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z5368 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2236 107),Z6390,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7469 u104 104),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4570 u42 42) u106 106),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5505,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u107 Z2439 107),Z6886,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3427,(R Z7596 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),(R Z5060 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1759 u106 106),Z5739,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u116 Z2646 116),Z7049,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3641,Z7802,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z968 u84 84),Z5250,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1986 7),(R Z6150 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),(R Z7278 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4247,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1206 u56 56),(R Z5399 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 Z2277 107),Z6466,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z3263 u95 95) u125 125),Z7498,(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨(R u4 Z564 4),Z4660,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1572,Z5626,Z1572,Z1572⟩,⟨(R Z2479 u64 64),Z6911,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3500,(R (R Z7688 u28 28) u95 95),Z3500,Z3500⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z5086 u84 84) u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u107 Z1802 107),(R (R Z5770 u42 42) u106 106),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u116 Z2706 116),Z7106,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 Z160 4),(R Z3978 u84 84),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u93 Z1060 93),(R (R Z5273 u42 42) u106 106),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2035,Z6218,Z2035,Z2035⟩,⟨Z3018,(R Z7364 u95 95),Z3018,Z3018⟩⟩,⟨⟨Z387,Z4364,Z387,Z387⟩,⟨(R u121 Z1276 121),Z5443,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2325,(R Z6554 u28 28),Z2325,Z2325⟩,⟨Z3325,(R Z7533 u95 95),Z3325,Z3325⟩⟩,⟨⟨(R Z598 u68 68),Z4778,(R Z598 u68 68),(R Z598 u68 68)⟩,⟨(R (R Z1656 u94 94) u95 95),(R (R Z5665 u42 42) u106 106),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u57 Z2512 57),Z6953,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,(R (R (R Z7736 u28 28) u95 95) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z814 1),(R Z5136 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1846,Z5824,Z1846,Z1846⟩,⟨(R (R Z2767 u118 118) u125 125),Z7157,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3792,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,(R Z5173 u84 84),Z882,Z882⟩,⟨Z1920,(R Z5915 u28 28),Z1920,Z1920⟩,⟨(R u120 Z2855 120),(R Z7217 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4126 u84 84) u90 90),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5344 u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u107 Z2221 107),Z6346,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7446 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z467 78),Z4506,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1377,Z5481,Z1377,Z1377⟩,⟨Z2404,Z6650,Z2404,Z2404⟩,⟨Z3384,(R Z7568 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4849 u42 42) u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1724,(R (R Z5715 u42 42) u106 106),Z1724,Z1724⟩,⟨(R u116 Z2602 116),(R Z7017 u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3610,(R Z7765 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,(R Z5206 u90 90),Z932,Z932⟩,⟨Z1949,Z6102,Z1949,Z1949⟩,⟨(R u57 Z2936 57),(R Z7253 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4172 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5375 u42 42) u90 90) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2240 107),(R Z6410 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R Z7474 u104 104),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4575 u42 42) u106 106),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1445 u84 84),(R (R Z5598 u42 42) u106 106),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2451,Z6890,Z2451,Z2451⟩,⟨Z3443,Z7605,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),(R Z5065 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1763 u106 106),Z5745,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2655,(R Z7073 u95 95),Z2655,Z2655⟩,⟨Z3647,Z7812,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u4 Z976 4),(R (R Z5258 u42 42) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u7 Z1993 7),Z6166,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z7287,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4283 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1217 120),(R Z5404 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2295,(R Z6498 u95 95),Z2295,Z2295⟩,⟨(R u126 Z3294 126),Z7515,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z578,Z4719,Z578,Z578⟩,⟨(R Z1579 u29 29),Z5634,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2486,(R Z6922 u28 28),Z2486,Z2486⟩,⟨Z3506,(R Z7694 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u78 Z787 78),(R Z5094 u84 84),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1818,(R (R Z5775 u42 42) u106 106),Z1818,Z1818⟩,⟨Z2722,(R Z7130 u28 28),Z2722,Z2722⟩,Z3694⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3998,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1076,Z5286,Z1076,Z1076⟩,⟨(R Z2053 u56 56),Z6238,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3029 57),(R Z7401 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4431 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1296,Z5448,Z1296,Z1296⟩,⟨(R Z2342 u125 125),(R Z6574 u95 95),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3333,(R Z7538 u95 95),Z3333,Z3333⟩⟩,⟨⟨(R Z625 u29 29),(R Z4793 u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u1 Z1666 1),(R (R Z5670 u42 42) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R Z6961 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3547,(R Z7742 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z843 65),(R Z5142 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5833,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u62 Z2777 62),(R Z7166 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3806,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,(R Z5181 u84 84),Z909,Z909⟩,⟨Z1924,Z6042,Z1924,Z1924⟩,⟨(R u120 Z2860 120),Z7223,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z292,(R Z4131 u84 84),Z292,Z292⟩,⟨(R u7 Z1132 7),(R (R (R Z5353 u42 42) u90 90) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2225 107),(R Z6362 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u116 Z3115 116),(R Z7450 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z496,Z4551,Z496,Z496⟩,⟨(R Z1390 u95 95),Z5489,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2426 u43 43),(R Z6674 u104 104),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3390,Z7584,Z3390,Z3390⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z4863 u42 42) u106 106),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1735,Z5728,Z1735,Z1735⟩,⟨Z2629,Z7024,Z2629,Z2629⟩,⟨Z3614,(R Z7778 u95 95),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨(R Z942 u3 3),Z5214,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6122,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z2941 57),(R (R Z7260 u95 95) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4184 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R (R (R Z5380 u42 42) u90 90) u106 106),Z1182,Z1182⟩,⟨Z2260,Z6422,Z2260,Z2260⟩,⟨(R Z3233 u64 64),Z7485,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4586 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z5606,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨Z2459,Z6894,Z2459,Z2459⟩,⟨Z3469,Z7614,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z740 71),(R Z5071 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1771,(R (R Z5761 u42 42) u106 106),Z1771,Z1771⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7088,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3661,(R Z7845 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1044 u29 29),Z5263,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2016 71),Z6186,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),Z7337,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4307 u90 90),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u120 Z1228 120),(R Z5413 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2310,(R Z6514 u104 104),Z2310,Z2310⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7523 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z585,(R (R (R Z4758 u42 42) u84 84) u106 106),Z585,Z585⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5642,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2499,Z6939,Z2499,Z2499⟩,⟨Z3519,(R Z7713 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u78 Z797 78),(R Z5098 u84 84),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1823,(R (R Z5781 u42 42) u106 106),Z1823,Z1823⟩,⟨Z2743,(R Z7138 u95 95),Z2743,Z2743⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4010 u42 42) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z5292,Z1088,Z1088⟩,⟨Z2083,Z6278,Z2083,Z2083⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7406 u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4462,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5456,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2348,(R Z6590 u95 95),Z2348,Z2348⟩,⟨Z3352,Z7546,Z3352,Z3352⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z4807,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u65 Z1692 65),Z5683,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z6986,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3566,(R Z7747 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5149 u42 42) u84 84) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,Z5839,Z1894,Z1894⟩,⟨(R u62 Z2790 62),(R Z7193 u95 95),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3822,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5193 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1931,(R Z6062 u28 28),Z1931,Z1931⟩,⟨Z2866,(R Z7238 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4150 u42 42) u84 84) u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R Z5361 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2232 107),Z6374,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7457 u95 95),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R (R Z4563 u42 42) u106 106),(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨Z1426,Z5495,Z1426,Z1426⟩,⟨(R u107 Z2433 107),Z6698,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3417,(R Z7591 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z707 7),Z4877,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,Z5734,Z1744,Z1744⟩,⟨(R Z2637 u52 52),Z7040,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3620,(R Z7791 u95 95),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3866,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z961,Z5240,Z961,Z961⟩,⟨(R (R Z1976 u104 104) u118 118),Z6138,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z2946 57),Z7272,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4214 u42 42) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1196,(R Z5393 u90 90),Z1196,Z1196⟩,⟨(R u107 Z2273 107),Z6438,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3258 u125 125),Z7494,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u4 Z555 4),Z4636,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1560,(R (R Z5612 u42 42) u106 106),Z1560,Z1560⟩,⟨Z2472,Z6898,Z2472,Z2472⟩,⟨Z3475,Z7629,Z3475,Z3475⟩⟩,⟨⟨(R Z754 u95 95),(R (R (R (R Z5078 u42 42) u84 84) u90 90) u106 106),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R (R Z1791 u3 3) u43 43),(R (R Z5766 u42 42) u106 106),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7098 u95 95),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3671⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1051 93),(R (R Z5269 u42 42) u106 106),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2022 71),Z6202,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7355 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4331 u42 42) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),Z5436,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2319,(R Z6538 u28 28),Z2319,Z2319⟩,⟨Z3318,(R Z7527 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z594 u68 68),(R Z4768 u90 90),(R Z594 u68 68),(R Z594 u68 68)⟩,⟨Z1651,Z5657,Z1651,Z1651⟩,⟨(R Z2504 u104 104),Z6946,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3525,Z7729,Z3525,Z3525⟩⟩,⟨⟨Z801,(R Z5121 u84 84),Z801,Z801⟩,⟨(R u4 Z1831 4),(R (R Z5788 u42 42) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2758,Z7152,Z2758,Z2758⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4022,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1101 u30 30),Z5301,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6306,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3057 121),(R Z7413 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4482,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),Z5463,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2377 126),(R Z6610 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3359,Z7554,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z679 78),Z4838,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1700 65),Z5696,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2579,(R Z6995 u28 28),Z2579,Z2579⟩,⟨Z3572,(R Z7751 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z864,(R (R (R Z5153 u42 42) u84 84) u106 106),Z864,Z864⟩,⟨Z1900,Z5845,Z1900,Z1900⟩,⟨Z2842,Z7201,Z2842,Z2842⟩,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37086 ok37086)
