import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s35945 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064886702087) (lf 936856486981271620) (lf 90117)) (node (lf 1035927981531652258) (lf 864776894657544220) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 981896882577490058) (lf 1008922871206674490) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 110620845065368920025317422) (lf 16845832286) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 614411) (lf 981879286095626284) (lf 614411) (lf 614411)) (node (lf 62126769446929) (lf 11543642156) (lf 62126769446929) (lf 62126769446929)) (node (lf 1008921229322191048) (lf 9150611991234194735176) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 210014640652350) (lf 7231790286609372577804) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14027202705) (lf 116557561593940) (lf 14027202705) (lf 14027202705)) (node (lf 4362575917) (lf 136354072559706) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 1117019159479009382) (lf 15101304989) (lf 15101304989)) (node (lf 3178789) (lf 765693303332274196) (lf 3178789) (lf 3178789))) (node (node (lf 990878240020267148) (lf 105557411708952) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182403) (lf 94565517049900) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638257831) (lf 138004279394326) (lf 15638257831) (lf 15638257831)) (node (lf 3424597) (lf 1044925280483049504) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597573) (lf 864776894657298443) (lf 936859779476357194) (lf 1597573)) (node (lf 33538393350187) (lf 864776897878818844) (lf 33538393350187) (lf 33538393350187)) (node (lf 130306155323595) (lf 126450951569466) (lf 130306155323595) (lf 130306155323595)) (node (lf 974965) (lf 1130534362313244752) (lf 974965) (lf 974965))) (node (node (lf 112710479126669) (lf 954863185889493046) (lf 112710479126669) (lf 112710479126669)) (node (lf 3959840787) (lf 13690830906) (lf 3959840787) (lf 3959840787)) (node (lf 14295802005) (lf 8412724216084984234060) (lf 14295802005) (lf 14295802005)) (node (lf 3350935) (lf 6493947545257412608012) (lf 3350935) (lf 3350935))) (node (node (lf 10537312403) (lf 125351439925259) (lf 10537312403) (lf 10537312403)) (node (lf 864796144030826654) (lf 819749694074175532) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457348688) (lf 1130496974085505032) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457325) (lf 7674701299961603538964) (lf 3457325) (lf 3457325))) (node (node (lf 35736342732825) (lf 109958679560216) (lf 35736342732825) (lf 35736342732825)) (node (lf 1646787) (lf 864791191529979958) (lf 1646787) (lf 1646787)) (node (lf 136904835916005) (lf 137999715434528) (lf 136904835916005) (lf 136904835916005)) (node (lf 3514795) (lf 1044946171204288544) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 475143) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577765) (lf 8043735265026314502172) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 981890278997311552) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958549) (lf 101164196823048) (lf 958549) (lf 958549))) (node (node (lf 647179) (lf 7516667915) (lf 647179) (lf 647179)) (node (lf 34638307581975) (lf 12885770304) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398278171) (lf 1008922871877861460) (lf 51133398278171) (lf 51133398278171)) (node (lf 3326221) (lf 8560036924712169029644) (lf 3326221) (lf 3326221))) (node (node (lf 1261025489527668744) (lf 1026906483658555416) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 141300197695665) (lf 7527136367765052981292) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 1130494775330652172) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 855775192826560534) (lf 3244351) (lf 3244351))) (node (node (lf 11476967587) (lf 7517061144) (lf 11476967587) (lf 11476967587)) (node (lf 15638012101) (lf 981884781841825846) (lf 15638012101) (lf 15638012101)) (node (lf 13355938164705535475786) (lf 1130517866685792292) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3375473) (lf 936849888703545382) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1122313) (lf 868363) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 1026906484464451612) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192783) (lf 8043735289215570313288) (lf 62128917192783) (lf 62128917192783)) (node (lf 893021) (lf 8560145008904202862600) (lf 893021) (lf 893021))) (node (node (lf 1187857) (lf 109958276907019) (lf 1187857) (lf 1187857)) (node (lf 136352328261814) (lf 126457528238156) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321755) (lf 1035947768579670106) (lf 6510321755) (lf 6510321755)) (node (lf 3326231) (lf 8560172032700990390284) (lf 3326231) (lf 3326231))) (node (node (lf 981870491076804746) (lf 917528) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235375299) (lf 918828889500385324) (lf 15235375299) (lf 15235375299)) (node (lf 130307497435301) (lf 1130507970007253012) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195211) (lf 855768595756744730) (lf 3195211) (lf 3195211))) (node (node (lf 11611185285) (lf 6715389547731715719196) (lf 11611185285) (lf 11611185285)) (node (lf 128107132035209) (lf 105560632983610) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676941) (lf 1130517867088445482) (lf 15906676941) (lf 15906676941)) (node (lf 3187075) (lf 8560145027595900534826) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286727) (lf 94560952975371) (lf 1044949475108126800) (lf 286727)) (node (lf 58827831894059) (lf 981870486714007580) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132727140427) (lf 116555749425210) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040706222) (lf 1130514569895690302) (lf 16040706222) (lf 16040706222))) (node (node (lf 1663115) (lf 94565113888779) (lf 1663115) (lf 1663115)) (node (lf 11216124835161333678096) (lf 109963377180726) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1008921229322158224) (lf 109958679838792) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249018049) (lf 8559955859918876213260) (lf 17249018049) (lf 17249018049))) (node (node (lf 1812111379) (lf 1026940568519524363) (lf 1812111379) (lf 1812111379)) (node (lf 35738356244535) (lf 15033303136) (lf 35738356244535) (lf 35738356244535)) (node (lf 8265136760400524181660) (lf 16845283350) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211559) (lf 6272631656766815633428) (lf 3211559) (lf 3211559))) (node (node (lf 2214846487) (lf 123151745237016) (lf 2214846487) (lf 2214846487)) (node (lf 125908377215173) (lf 918834384642457654) (lf 125908377215173) (lf 125908377215173)) (node (lf 1071984270166999206) (lf 1130494776270176282) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3391835) (lf 101166881308704) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335443) (lf 1026906483658555403) (lf 1335443) (lf 1335443)) (node (lf 59926403964941) (lf 8043681221830785957916) (lf 59926403964941) (lf 59926403964941)) (node (lf 112713566560397) (lf 9150485886046581620800) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 5460866824533992112136) (lf 974931) (lf 974931))) (node (node (lf 112711552835717) (lf 1008906381418037302) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388643) (lf 15301640250) (lf 12282388643) (lf 12282388643)) (node (lf 1745097) (lf 1026932872340865100) (lf 1745097) (lf 1745097)) (node (lf 3547567) (lf 693631314737446924) (lf 3547567) (lf 3547567))) (node (node (lf 14295474325) (lf 9329049706) (lf 14295474325) (lf 14295474325)) (node (lf 864796144030826654) (lf 8264961094718503436332) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 17248821457) (lf 1130511267736879112) (lf 17248821457) (lf 17248821457)) (node (lf 3260721) (lf 7674755343157132083220) (lf 3260721) (lf 3260721))) (node (node (lf 53330676293657) (lf 116555346771992) (lf 53330676293657) (lf 53330676293657)) (node (lf 1695939) (lf 8043681236124437119030) (lf 1695939) (lf 1695939)) (node (lf 136355080093924) (lf 12348989472) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457381) (lf 7010528450110397169700) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074084997) (lf 13422362635) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693907596) (lf 954848890426392604) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449747535) (lf 1008911877164236864) (lf 7449747535) (lf 7449747535)) (node (lf 974951) (lf 6493992579054663139336) (lf 974951) (lf 974951))) (node (node (lf 81605370723245044590002182) (lf 981890277923356683) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578646) (lf 116561655005256) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 1026937270790029396) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 765688908775505932) (lf 3260687) (lf 3260687))) (node (node (lf 50031738724379) (lf 11543085080) (lf 50031738724379) (lf 50031738724379)) (node (lf 140750441922736) (lf 8412580083304722071596) (lf 140750441922736) (lf 140750441922736)) (node (lf 107598678076773038304280644) (lf 1130507969470382092) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408193) (lf 104465953177622) (lf 3408193) (lf 3408193))) (node (node (lf 12013854883) (lf 10469457948) (lf 12013854883) (lf 12013854883)) (node (lf 14027399305) (lf 1026920777712959542) (lf 14027399305) (lf 14027399305)) (node (lf 13355938164155175485482) (lf 1130500274633703462) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3482023) (lf 7674728331454972461094) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205138888510980100) (lf 1138800) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819243183) (lf 1116978477548830748) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192777) (lf 9150539933640156676168) (lf 62128917192777) (lf 62128917192777)) (node (lf 2105595) (lf 8560226073697495678984) (lf 2105595) (lf 2105595))) (node (node (lf 5435957261) (lf 1008918476045942860) (lf 5435957261) (lf 5435957261)) (node (lf 34638576115755) (lf 119860995244116) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321749) (lf 1026943867859796064) (lf 6510321749) (lf 6510321749)) (node (lf 3244315) (lf 693635708220522516) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236557) (lf 864785690750451736) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505183301) (lf 954857686519414828) (lf 55530505183301) (lf 55530505183301)) (node (lf 1062975421309026468) (lf 1130534358286712852) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342667) (lf 828753601236353050) (lf 3342667) (lf 3342667))) (node (node (lf 1026915284114751620) (lf 7822194192156302082076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 981894675969933370) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 138001058758704) (lf 1957999) (lf 1957999)) (node (lf 3416479) (lf 8781695107665167712298) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 123151744958475) (lf 8560172060188781084734) (lf 548875)) (node (lf 90068884532267570048622602) (lf 85769423634460) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 119853881704506) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913489) (lf 1130534361105285182) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 24740957888517) (lf 94567329038380) (lf 24740957888517) (lf 24740957888517)) (node (lf 105564995961004) (lf 123157516910646) (lf 105564995961004) (lf 105564995961004)) (node (lf 1744981) (lf 8265096220299510841420) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 765688905285681164) (lf 3187075) (lf 3187075))) (node (node (lf 12013707411) (lf 119854284357643) (lf 12013707411) (lf 12013707411)) (node (lf 4362592311) (lf 15301738596) (lf 4362592311) (lf 4362592311)) (node (lf 6510338079) (lf 16845283422) (lf 6510338079) (lf 6510338079)) (node (lf 3326247) (lf 7010510426915794632724) (lf 3326247) (lf 3326247))) (node (node (lf 4228112411) (lf 900825483422728216) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 100062672142390) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273498697) (lf 138001058578458) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539291) (lf 111063023042592) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1089541) (lf 85769423388683) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 900805694897848348) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301325) (lf 918839884616663104) (lf 121510062301325) (lf 121510062301325)) (node (lf 679987) (lf 8559919828922833928200) (lf 679987) (lf 679987))) (node (node (lf 7527046280383705464964) (lf 105557411708939) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12013838485) (lf 16643981370) (lf 12013838485) (lf 12013838485)) (node (lf 2040009) (lf 112157703094348) (lf 2040009) (lf 2040009)) (node (lf 3227913) (lf 765688905285763084) (lf 3227913) (lf 3227913))) (node (node (lf 84022336846697872777953286) (lf 774704900767711256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356162593) (lf 954857684640153644) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 1130531058946473992) (lf 7181475939) (lf 7181475939)) (node (lf 3424567) (lf 101165404733462) (lf 3424567) (lf 3424567))) (node (node (lf 1335331) (lf 119854284357656) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 900819988549009462) (lf 1646665) (lf 1646665)) (node (lf 136355080077512) (lf 138002668584992) (lf 136355080077512) (lf 136355080077512)) (node (lf 3359083) (lf 7674701308757696561188) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221601413) (lf 14227767307) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 981870487788011548) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 105560633327680) (lf 14027448523) (lf 14027448523)) (node (lf 1693419988264583272) (lf 8560036922513145774088) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695889) (lf 105562445267008) (lf 1695889) (lf 1695889)) (node (lf 855785096552530086) (lf 126457259802696) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 12765570287955624935450) (lf 116555749605460) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195157) (lf 8560081960708442816524) (lf 3195157) (lf 3195157))) (node (node (lf 85232590831888008332066826) (lf 13422362648) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5570601027) (lf 9150449846254446313516) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076773038304034852) (lf 1130534357749841932) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522881) (lf 1044939574134423574) (lf 3522881) (lf 3522881))) (node (node (lf 8338730055520019054755) (lf 116558702215196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 900825483422728250) (lf 14027399365) (lf 14027399365)) (node (lf 7315742797) (lf 1130517866820010022) (lf 7315742797) (lf 7315742797)) (node (lf 3252619) (lf 7010555475006696325162) (lf 3252619) (lf 3252619)))) (node (node (node (lf 109960827576452) (lf 819749699509993516) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040452267) (lf 109962706092076) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461298454544) (lf 9150566955237920948296) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2105565) (lf 5682263784414951669772) (lf 2105565) (lf 2105565))) (node (node (lf 3288604689) (lf 112157702848523) (lf 3288604689) (lf 3288604689)) (node (lf 11584834534455804051498) (lf 14227947604) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6241820701) (lf 1117015860944175200) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 693635708623208468) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736280084) (lf 94565113888792) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926090784102505085681668) (lf 8412724198492798189612) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808365607) (lf 137999849668630) (lf 61029808365607) (lf 61029808365607)) (node (lf 3178833) (lf 765696605356900378) (lf 3178833) (lf 3178833))) (node (node (lf 10847144907794593103878) (lf 774704905331245084) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291179273090748661770) (lf 109958679560250) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929839) (lf 1130514568956166192) (lf 62129856929839) (lf 62129856929839)) (node (lf 3539325) (lf 855780692532379696) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 774704907143184412) (lf 936856480941473860) (lf 77978150488493595035746308)) (node (lf 94569476931722) (lf 8043645193033766928412) (lf 94569476931722) (lf 94569476931722)) (node (lf 100344827939107644646129676) (lf 123152819290170) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13577312605488510992464) (lf 1130531063375659082) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81000834017446539126980612) (lf 100064886734902) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105564995944592) (lf 12214730806) (lf 105564995944592) (lf 105564995944592)) (node (lf 102762974726246480931749908) (lf 9150539935839179931724) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3260675) (lf 1044912086343401484) (lf 3260675) (lf 3260675))) (node (node (lf 46731190542357) (lf 123154631311456) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228309039) (lf 136354877866086) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 1130488177992351752) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 855785094202769428) (lf 3260715) (lf 3260715))) (node (node (lf 6375858207) (lf 1116998268757737496) (lf 6375858207) (lf 6375858207)) (node (lf 7822338331541218279556) (lf 7527136373262611120182) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642341) (lf 1130517866014703642) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342687) (lf 130854232637472) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630585349) (lf 11543085067) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 8265060165114212745244) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 954868681233039424) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859763) (lf 936823494652641288) (lf 1859763) (lf 1859763))) (node (node (lf 253969) (lf 119852807700491) (lf 253969) (lf 253969)) (node (lf 11946721428) (lf 119859653066816) (lf 11946721428) (lf 11946721428)) (node (lf 136354475966664) (lf 981901274113589332) (lf 136354475966664) (lf 136354475966664)) (node (lf 3178765) (lf 7010501415318493364236) (lf 3178765) (lf 3178765))) (node (node (lf 18143619768341) (lf 900805692213133336) (lf 18143619768341) (lf 18143619768341)) (node (lf 1441187619047604256) (lf 1035922479140782124) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789603) (lf 137998104707084) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 792723697592205334) (lf 3440955) (lf 3440955))) (node (node (lf 2886000675) (lf 1117015860944044056) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874249) (lf 8412670160794827784246) (lf 57729796874249) (lf 57729796874249)) (node (lf 59930564976683) (lf 1130496975964553252) (lf 59930564976683) (lf 59930564976683)) (node (lf 3506539) (lf 828759099599880230) (lf 3506539) (lf 3506539)))) (node (node (node (lf 7231862348606289805445) (lf 15301959780) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154468903) (lf 1008892085552283676) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 8412634141893413404744) (lf 16040714443) (lf 16040714443)) (node (lf 16712016057) (lf 855785093397463048) (lf 16712016057) (lf 16712016057))) (node (node (lf 1433759) (lf 954873077803057163) (lf 1433759) (lf 1433759)) (node (lf 12953526455) (lf 116561923440716) (lf 12953526455) (lf 12953526455)) (node (lf 137453719216282) (lf 1008926170412744794) (lf 137453719216282) (lf 137453719216282)) (node (lf 3211543) (lf 1044936278015803404) (lf 3211543) (lf 3211543))) (node (node (lf 120407060603027) (lf 15033171992) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 9150485875051465343020) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 1130494775867523092) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260741) (lf 738675003700281370) (lf 3260741) (lf 3260741))) (node (node (lf 1315106069256880132) (lf 126454307012636) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13490495625) (lf 1008911876090232890) (lf 13490495625) (lf 13490495625)) (node (lf 7584194605) (lf 1130500274902138922) (lf 7584194605) (lf 7584194605)) (node (lf 3449251) (lf 1044936280029069354) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138699) (lf 918828891312324652) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651750) (lf 123156845821996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085556937) (lf 9150593976835685220424) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986864191) (lf 6272559594774731063308) (lf 7986864191) (lf 7986864191))) (node (node (lf 11879456909) (lf 1035944471856726100) (lf 11879456909) (lf 11879456909)) (node (lf 11584834533905444192282) (lf 125358956118106) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14832853197) (lf 125351842627684) (lf 14832853197) (lf 14832853197)) (node (lf 3178785) (lf 828747003763834900) (lf 3178785) (lf 3178785))) (node (node (lf 86322065875085) (lf 900819985864507416) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111478853827) (lf 1026915280154820652) (lf 117111478853827) (lf 117111478853827)) (node (lf 15638257891) (lf 138001460477974) (lf 15638257891) (lf 15638257891)) (node (lf 3342673) (lf 1044936278955327514) (lf 3342673) (lf 3342673))) (node (node (lf 127005875298467) (lf 7527091322972686172188) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 1035940071326974010) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584210991) (lf 104465953628222) (lf 7584210991) (lf 7584210991)) (node (lf 3441023) (lf 936853188446388286) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 155653) (lf 85771235328024) (lf 1044942878038360132) (lf 155653)) (node (lf 1400875) (lf 900805692213379100) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 1026937269984591930) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040902862) (lf 138004682702958) (lf 16040902862) (lf 16040902862))) (node (node (lf 1155211) (lf 1008900880973791243) (lf 1155211) (lf 1155211)) (node (lf 11215908654132681342992) (lf 136350985551916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8265082710607389065360) (lf 1035937872572366920) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 210014640521278) (lf 7453151215494289850380) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 936845489248239752) (lf 1117009265149542484) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4362575901) (lf 125359358771296) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 1117019159479058534) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 101165002129428) (lf 3195173) (lf 3195173))) (node (node (lf 120956816359564) (lf 109955995090968) (lf 120956816359564) (lf 120956816359564)) (node (lf 117111747322053) (lf 1116987273641803820) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911075) (lf 138004682096662) (lf 16040911075) (lf 16040911075)) (node (lf 3490133) (lf 101166210138144) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204363) (lf 954848888546885643) (lf 1044949469739335760) (lf 1204363)) (node (lf 26941055131661) (lf 9150449837458353291292) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 7517061178) (lf 114912724082829) (lf 114912724082829)) (node (lf 958563) (lf 138004279394398) (lf 958563) (lf 958563))) (node (node (lf 112711552868493) (lf 981884780365135883) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499315) (lf 14227767354) (lf 1499315) (lf 1499315)) (node (lf 121510330671253) (lf 1008918473831350348) (lf 121510330671253) (lf 121510330671253)) (node (lf 3416479) (lf 828747003226963980) (lf 3416479) (lf 3416479))) (node (node (lf 14295408787) (lf 125351842578439) (lf 14295408787) (lf 14295408787)) (node (lf 105565935550638) (lf 7084369473998944649260) (lf 105565935550638) (lf 105565935550638)) (node (lf 1585320401457348640) (lf 1130500272620437512) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3178801) (lf 7453367392674450538516) (lf 3178801) (lf 3178801))) (node (node (lf 53328528777241) (lf 1008918473160097816) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503794371) (lf 9150449851752004452406) (lf 15503794371) (lf 15503794371)) (node (lf 128108608659657) (lf 137999849668640) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375461) (lf 1044949469739221024) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630814725) (lf 1138746) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 8265096193911231774748) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 981890279399964736) (lf 1695823) (lf 1695823)) (node (lf 991351) (lf 936823494652723208) (lf 991351) (lf 991351))) (node (node (lf 385055) (lf 136348770959418) (lf 385055) (lf 385055)) (node (lf 65425170161703) (lf 12885819456) (lf 65425170161703) (lf 65425170161703)) (node (lf 51133398212635) (lf 1008922872280514644) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162383) (lf 828755799320117260) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 85769020735512) (lf 1269787) (lf 1269787)) (node (lf 106115624272048) (lf 7822284272944942678060) (lf 106115624272048) (lf 106115624272048)) (node (lf 59930162520133) (lf 1130496974353940492) (lf 59930162520133) (lf 59930162520133)) (node (lf 3309887) (lf 1044926379994693654) (lf 3309887) (lf 3309887))) (node (node (lf 12013838499) (lf 136347495776280) (lf 12013838499) (lf 12013838499)) (node (lf 13490495625) (lf 8412724203990356328502) (lf 13490495625) (lf 13490495625)) (node (lf 13355938164705535475754) (lf 137999715909668) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3408241) (lf 101166210596902) (lf 3408241) (lf 3408241)))) (node (node (node (lf 40133852274697) (lf 1138794) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449600047) (lf 1035913683316555804) (lf 7449600047) (lf 7449600047)) (node (lf 53331750395977) (lf 8412670170690432434248) (lf 53331750395977) (lf 53331750395977)) (node (lf 892989) (lf 7674728314962298044424) (lf 892989) (lf 892989))) (node (node (lf 1140957193) (lf 954875280517398604) (lf 1140957193) (lf 1140957193)) (node (lf 34638710399019) (lf 13691076684) (lf 34638710399019) (lf 34638710399019)) (node (lf 6241869909) (lf 119854284488794) (lf 6241869909) (lf 6241869909)) (node (lf 3490073) (lf 909804096851623948) (lf 3490073) (lf 3490073))) (node (node (lf 981871590588432522) (lf 16643981336) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1613893) (lf 9150503889449974857772) (lf 1613893) (lf 1613893)) (node (lf 1062977070778040516) (lf 1130514567077117972) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3244363) (lf 1044919782924877850) (lf 3244363) (lf 3244363))) (node (node (lf 15369347237) (lf 774704901707366428) (lf 15369347237) (lf 15369347237)) (node (lf 15638012041) (lf 1116998268757737530) (lf 15638012041) (lf 15638012041)) (node (lf 15906676909) (lf 138000118562858) (lf 15906676909) (lf 15906676909)) (node (lf 3219847) (lf 8781505956480817807402) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548871) (lf 94567328481304) (lf 1071971072872398928) (lf 548871)) (node (lf 58827831861283) (lf 1026906483658801180) (lf 58827831861283) (lf 58827831861283)) (node (lf 59928820162635) (lf 1117009263874179130) (lf 59928820162635) (lf 59928820162635)) (node (lf 131407076245678) (lf 1130517868430622782) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1155085) (lf 94567328989228) (lf 1155085) (lf 1155085)) (node (lf 106114751783085) (lf 112162400469046) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229187940496) (lf 1117002666804592712) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17248821441) (lf 8781316788803793485836) (lf 17248821441) (lf 17248821441))) (node (node (lf 1812127763) (lf 1035947770391609434) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244511) (lf 136354475212896) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690034767) (lf 138000118751274) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227943) (lf 6493992585651732906004) (lf 3227943) (lf 3227943))) (node (node (lf 4228128799) (lf 125351036928024) (lf 4228128799) (lf 4228128799)) (node (lf 117111478853765) (lf 954863182198292534) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 765696606900404250) (lf 1908841) (lf 1908841)) (node (lf 3440987) (lf 1044931877552914464) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597587) (lf 1026906486276390940) (lf 1597587) (lf 1597587)) (node (lf 33538393350181) (lf 8265042150715703230492) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301381) (lf 7822338327135587500096) (lf 121510062301381) (lf 121510062301381)) (node (lf 974899) (lf 6051162634893771505672) (lf 974899) (lf 974899))) (node (node (lf 112711552966797) (lf 100064887128118) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 15435874362) (lf 12282388627) (lf 12282388627)) (node (lf 2040021) (lf 1026932872743518284) (lf 2040021) (lf 2040021)) (node (lf 3383707) (lf 8781343810401557757964) (lf 3383707) (lf 3383707))) (node (node (lf 14295408773) (lf 136348770959466) (lf 14295408773) (lf 14295408773)) (node (lf 105015575691422) (lf 864785690750566444) (lf 105015575691422) (lf 105015575691422)) (node (lf 140752589652176) (lf 1130514566271811592) (lf 140752589652176) (lf 140752589652176)) (node (lf 3309873) (lf 8560226080294565445652) (lf 3309873) (lf 3309873))) (node (node (lf 87045020344130017658339344) (lf 116555749425176) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1892547) (lf 8265042165009354391606) (lf 1892547) (lf 1892547)) (node (lf 128108541542600) (lf 16845832224) (lf 128108541542600) (lf 128108541542600)) (node (lf 3506533) (lf 8560054952304818077732) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221568645) (lf 13422911560) (lf 13221568645) (lf 13221568645)) (node (lf 1062944631225090188) (lf 9150539909450900865052) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989323) (lf 9150593972437638709312) (lf 6375989323) (lf 6375989323)) (node (lf 974903) (lf 8560027915313891016712) (lf 974903) (lf 974903))) (node (node (lf 1187979) (lf 1008911876090232843) (lf 1187979) (lf 1187979)) (node (lf 11437512780695877238806) (lf 119860189937736) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 50033349713947) (lf 9150611997831264501844) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 8560054939110678544396) (lf 3293455) (lf 3293455))) (node (node (lf 50031738740763) (lf 12214255640) (lf 50031738740763) (lf 50031738740763)) (node (lf 140750441873584) (lf 8486367059599694495788) (lf 140750441873584) (lf 140750441873584)) (node (lf 107598678076773038304280612) (lf 1130514566540247052) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440961) (lf 114361557975062) (lf 3440961) (lf 3440961))) (node (node (lf 15235080355) (lf 105563585773596) (lf 15235080355) (lf 15235080355)) (node (lf 1908937) (lf 1026920778115612726) (lf 1908937) (lf 1908937)) (node (lf 1941613) (lf 138001058676774) (lf 1941613) (lf 1941613)) (node (lf 3506545) (lf 8560172046994641551398) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9740205143287027277830) (lf 16643981323) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16040468655) (lf 100067101294636) (lf 16040468655) (lf 16040468655)) (node (lf 101553310987325458780586000) (lf 8412697192288196706376) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056429) (lf 1044909887320735752) (lf 2056429) (lf 2056429))) (node (node (lf 2214731785) (lf 112157300195339) (lf 2214731785) (lf 2214731785)) (node (lf 34638576115739) (lf 123159530176596) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321741) (lf 9150612004428334268512) (lf 6510321741) (lf 6510321741)) (node (lf 3277083) (lf 101165002047508) (lf 3277083) (lf 3277083))) (node (node (lf 51129505521691) (lf 918828887084204056) (lf 51129505521691) (lf 51129505521691)) (node (lf 55531042054213) (lf 9150539918246993887276) (lf 55531042054213) (lf 55531042054213)) (node (lf 1062977070777794724) (lf 137999044263958) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3375437) (lf 6494019610548032061466) (lf 3375437) (lf 3375437))) (node (node (lf 1368103) (lf 8043555121041219354652) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1008916274136809530) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856929895) (lf 855780694075883568) (lf 62129856929895) (lf 62129856929895)) (node (lf 3441021) (lf 936849889374634032) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 286739) (lf 9329000472) (lf 8560199081786545356862) (lf 286739)) (node (lf 90068884532267569981440010) (lf 7379562406379015110684) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928820162629) (lf 119854284357690) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856913457) (lf 1130534361507938372) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 42334217805837) (lf 1116987274916986924) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318457409680) (lf 125356540198966) (lf 97318457409680) (lf 97318457409680)) (node (lf 51132995625029) (lf 8412670172889455689804) (lf 51132995625029) (lf 51132995625029)) (node (lf 3195139) (lf 792710503452557324) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 119856096477274) (lf 12013756563) (lf 12013756563)) (node (lf 4362592303) (lf 136354743648356) (lf 4362592303) (lf 4362592303)) (node (lf 6376087631) (lf 1130480481410842632) (lf 6376087631) (lf 6376087631)) (node (lf 3162411) (lf 6494019607249497178132) (lf 3162411) (lf 3162411))) (node (node (lf 6375596059) (lf 981890277923356696) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 100063074795574) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642343) (lf 1130507970409906202) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162463) (lf 114361557975072) (lf 3162463) (lf 3162463)))) (node (node (node (lf 872488965) (lf 85771236016156) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307651596) (lf 9150485866255372320796) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 8043735284817523802176) (lf 130306155323533) (lf 130306155323533)) (node (lf 13651122103079349665842) (lf 828743704423596040) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7527046286980976582794) (lf 112155286781959) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416491669) (lf 109964048269376) (lf 12416491669) (lf 12416491669)) (node (lf 15101239497) (lf 1117004865827848268) (lf 15101239497) (lf 15101239497)) (node (lf 3260681) (lf 101164465258508) (lf 3260681) (lf 3260681))) (node (node (lf 10256524826167014998022) (lf 819740897712504856) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35738221944865) (lf 981879282807029804) (lf 35738221944865) (lf 35738221944865)) (node (lf 7181492323) (lf 1130534357481406472) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 12348293142) (lf 3522871) (lf 3522871))) (node (node (lf 2617548835) (lf 1026943867054456856) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874309) (lf 9150485880549023481910) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030211084363) (lf 16845094944) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391851) (lf 8560226089090658467876) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074183301) (lf 14630469639) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 981870488190664732) (lf 3288719399) (lf 3288719399)) (node (lf 1712335) (lf 7822338331533634011208) (lf 1712335) (lf 1712335)) (node (lf 1693419988264583272) (lf 6494019600652427411464) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302667) (lf 105560632983563) (lf 1302667) (lf 1302667)) (node (lf 104465954169010) (lf 13422641224) (lf 104465954169010) (lf 104465954169010)) (node (lf 12765561280206010400794) (lf 1117009263874359380) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227925) (lf 882806691430170636) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897477251082) (lf 13690830872) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5570650179) (lf 8412616112101741101100) (lf 5570650179) (lf 5570650179)) (node (lf 128108474425541) (lf 137998641578004) (lf 128108474425541) (lf 128108474425541)) (node (lf 3547567) (lf 936856480001851414) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 119857237147676) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 918839882200645690) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742765) (lf 137999850127398) (lf 7315742765) (lf 7315742765)) (node (lf 3375481) (lf 8560081977201117233194) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13422895236) (lf 94561892663303) (lf 13422895236) (lf 13422895236)) (node (lf 12819226791) (lf 112161729380396) (lf 12819226791) (lf 12819226791)) (node (lf 114912858317001) (lf 8412724213885960978504) (lf 114912858317001) (lf 114912858317001)) (node (lf 1941725) (lf 666609712812425228) (lf 1941725) (lf 1941725))) (node (node (lf 5436088337) (lf 1117004867103031372) (lf 5436088337) (lf 5436088337)) (node (lf 11584834534455804051482) (lf 14227996756) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241755165) (lf 1035953265735155812) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 6051225691885624573972) (lf 3473693) (lf 3473693))) (node (node (lf 85837127663781805736280076) (lf 94565516541976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926681079912863791333380) (lf 1008900881645305900) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 65428391780391) (lf 138000118136854) (lf 65428391780391) (lf 65428391780391)) (node (lf 3211601) (lf 8781415875692177211418) (lf 3211601) (lf 3211601))) (node (node (lf 10847144912192639614982) (lf 819740897981153308) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233317385855918090) (lf 1117002666804314170) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584211047) (lf 1130517867491098672) (lf 7584211047) (lf 7584211047)) (node (lf 3359103) (lf 8560172052492199690288) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138821) (lf 819740897712504843) (lf 8560226106682844512324) (lf 1138821)) (node (lf 95668988559498) (lf 8265006121918684200988) (lf 95668988559498) (lf 95668988559498)) (node (lf 100344827939109294114897932) (lf 1117015860944044090) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13577312605488510992432) (lf 1130534361910591562) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 81000834017453136398098442) (lf 864791188308672523) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1466419) (lf 136351656640566) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509764628) (lf 8486484170782192386124) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3285391) (lf 6051225687487578062860) (lf 3285391) (lf 3285391))) (node (node (lf 10182728842672787832836) (lf 123152819290123) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 96111964126363120197550110) (lf 917610) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690051153) (lf 137997836353544) (lf 53332690051153) (lf 53332690051153)) (node (lf 3309867) (lf 936849887495585812) (lf 3309867) (lf 3309867))) (node (node (lf 12819095707) (lf 918844280247222296) (lf 12819095707) (lf 12819095707)) (node (lf 8412634141899923931268) (lf 7822284278442500816950) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454227529) (lf 137999044821018) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375457) (lf 909831583300042784) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409392645) (lf 11543863340) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577771) (lf 8412634117704157593628) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707800064226900869260) (lf 954868681635692608) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16779067570) (lf 1044909887320145928) (lf 16779067570) (lf 16779067570))) (node (node (lf 647185) (lf 119856096297018) (lf 647185) (lf 647185)) (node (lf 12349374612) (lf 123158187999296) (lf 12349374612) (lf 12349374612)) (node (lf 1794139) (lf 981901274516242516) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 8560027917512914272268) (lf 3195149) (lf 3195149))) (node (node (lf 13745439023113) (lf 918820090991050776) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187618913386528) (lf 94565114003500) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15504007363) (lf 1130488178260787212) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 855774093314916374) (lf 3473723) (lf 3473723))) (node (node (lf 3422904355) (lf 125351439925272) (lf 3422904355) (lf 3422904355)) (node (lf 1477237857751474244) (lf 954863183674900534) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 61030076801099) (lf 1130500274499485732) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539307) (lf 855785095410728998) (lf 3539307) (lf 3539307)))) (node (node (node (lf 73735) (lf 15435874315) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 1008892085954936860) (lf 4228243499) (lf 4228243499)) (node (lf 1958095) (lf 918844282260521032) (lf 1958095) (lf 1958095)) (node (lf 140754200363192) (lf 882806691161735176) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1695903) (lf 981894679258415176) (lf 1695903) (lf 1695903)) (node (lf 16711622839) (lf 119860458373196) (lf 16711622839) (lf 16711622839)) (node (lf 1126020867820175514) (lf 1008926170815397978) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3227927) (lf 7453340366678639755276) (lf 3227927) (lf 3227927))) (node (node (lf 711654513434574986) (lf 15301640216) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235326147) (lf 8043699245025388494892) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132933) (lf 1130496974890811412) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408201) (lf 747682203089240090) (lf 3408201) (lf 3408201))) (node (node (lf 11611185315) (lf 10469851164) (lf 11611185315) (lf 11611185315)) (node (lf 128106595131529) (lf 1026926274868150330) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693645) (lf 138001058709546) (lf 7315693645) (lf 7315693645)) (node (lf 3473785) (lf 1071957877793341482) (lf 3473785) (lf 3473785)))) (node (node (node (lf 106507) (lf 954857688331354156) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 125355869110316) (lf 1450033) (lf 1450033)) (node (lf 114912724066449) (lf 8486529204579442917448) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986733119) (lf 6493920523659648335884) (lf 7986733119) (lf 7986733119))) (node (node (lf 14026940557) (lf 116555346771979) (lf 14026940557) (lf 14026940557)) (node (lf 4362575931) (lf 126458467762266) (lf 4362575931) (lf 4362575931)) (node (lf 14832853149) (lf 1117018059967381604) (lf 14832853149) (lf 14832853149)) (node (lf 3211553) (lf 7010456383720266088468) (lf 3211553) (lf 3211553))) (node (node (lf 86321998758028) (lf 100062672109592) (lf 86321998758028) (lf 86321998758028)) (node (lf 125907571876035) (lf 1026915280557473836) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608643239) (lf 138002265882646) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342675) (lf 7453340374375221149722) (lf 3342675) (lf 3342675))) (node (node (lf 100067236438178) (lf 8043600157037493141532) (lf 100067236438178) (lf 100067236438178)) (node (lf 8043708269824413548682) (lf 112157300195386) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960551) (lf 138002266783818) (lf 7449960551) (lf 7449960551)) (node (lf 3473791) (lf 1044939579503476798) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 286725) (lf 196619) (lf 936859785516154954) (lf 286725)) (node (lf 58827026571307) (lf 918820090991296540) (lf 58827026571307) (lf 58827026571307)) (node (lf 1679437) (lf 1035944469373550650) (lf 1679437) (lf 1679437)) (node (lf 16040902830) (lf 1130511271360757822) (lf 16040902830) (lf 16040902830))) (node (node (lf 1269899) (lf 1008900883859898412) (lf 1269899) (lf 1269899)) (node (lf 11216124826914795126800) (lf 12214288438) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 941365585509941392) (lf 1035937872975020104) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 210014103650366) (lf 7674512144379207122956) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1204243) (lf 1008926169741606923) (lf 1204243) (lf 1204243)) (node (lf 4094009373) (lf 126458870415456) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 136347495825514) (lf 14832803997) (lf 14832803997)) (node (lf 3227941) (lf 855765297221861396) (lf 3227941) (lf 3227941))) (node (node (lf 1302559) (lf 112155286781976) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 864791188308705334) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007335) (lf 137999044313114) (lf 15504007335) (lf 15504007335)) (node (lf 3539285) (lf 1044926379994693664) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335435) (lf 981870486713761803) (lf 8781695128555888640080) (lf 1335435)) (node (lf 33538124898341) (lf 7527172387765978988572) (lf 33538124898341) (lf 33538124898341)) (node (lf 121509793849541) (lf 900825485704495168) (lf 121509793849541) (lf 121509793849541)) (node (lf 958547) (lf 138004682096734) (lf 958547) (lf 958547))) (node (node (lf 95118293049477) (lf 981884783653765174) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466531) (lf 14630469690) (lf 1466531) (lf 1466531)) (node (lf 120960574849172) (lf 1008918474234003532) (lf 120960574849172) (lf 120960574849172)) (node (lf 3482023) (lf 7010456379322219577356) (lf 3482023) (lf 3482023))) (node (node (lf 10537312389) (lf 125351842578443) (lf 10537312389) (lf 10537312389)) (node (lf 105565935550622) (lf 7379517379178834346028) (lf 105565935550622) (lf 105565935550622)) (node (lf 1585320401323032608) (lf 138001058430984) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3211569) (lf 7674728321559367811092) (lf 3211569) (lf 3211569))) (node (node (lf 53330676293661) (lf 112157300195352) (lf 53330676293661) (lf 53330676293661)) (node (lf 15503843529) (lf 7527172402059630149686) (lf 15503843529) (lf 15503843529)) (node (lf 136904835915977) (lf 138000118136864) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391845) (lf 127550328913952) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9463472261) (lf 12885426187) (lf 9463472261) (lf 9463472261)) (node (lf 792728653582860428) (lf 8412670146501176623132) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 8412724209487914467392) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 1044909887320227848) (lf 8121147495) (lf 8121147495))) (node (node (lf 647199) (lf 918839882200645643) (lf 647199) (lf 647199)) (node (lf 65424633159703) (lf 136352327729216) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909905995) (lf 9150593983432754987092) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211535) (lf 7010528436916257636364) (lf 3211535) (lf 3211535))) (node (node (lf 32437539397651) (lf 85769423388696) (lf 32437539397651) (lf 32437539397651)) (node (lf 1153027620231119024) (lf 8043645201829859950636) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 59930430971973) (lf 1130500272888872972) (lf 59930430971973) (lf 59930430971973)) (node (lf 3350935) (lf 792726996127137814) (lf 3350935) (lf 3350935))) (node (node (lf 15235063971) (lf 94568469331996) (lf 15235063971) (lf 15235063971)) (node (lf 1712329) (lf 1008906379606097974) (lf 1712329) (lf 1712329)) (node (lf 13355938164705535279146) (lf 1130534359360454692) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3441009) (lf 1044936279760633894) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9739988966106397196292) (lf 917511) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879702699) (lf 1035913683719208988) (lf 11879702699) (lf 11879702699)) (node (lf 62127843418185) (lf 954873079279550536) (lf 62127843418185) (lf 62127843418185)) (node (lf 761917) (lf 8560172030501967134728) (lf 761917) (lf 761917))) (node (node (lf 2214731789) (lf 981896874993221643) (lf 2214731789) (lf 2214731789)) (node (lf 34638710399003) (lf 13691125836) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241869901) (lf 1117012562409242714) (lf 6241869901) (lf 6241869901)) (node (lf 3162395) (lf 8781559983183671934988) (lf 3162395) (lf 3162395))) (node (node (lf 1286173) (lf 819749693805658136) (lf 1286173) (lf 1286173)) (node (lf 55531042021443) (lf 8486457131592242069548) (lf 55531042021443) (lf 55531042021443)) (node (lf 1062977070778040484) (lf 1130517865612050452) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3260747) (lf 6272631660065350516762) (lf 3260747) (lf 3260747))) (node (node (lf 125905692565637) (lf 7084324429206577840156) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 918844280247222330) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 1130531061228175402) (lf 15906480301) (lf 15906480301)) (node (lf 3375485) (lf 8560172049193664806954) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 155659) (lf 3892510731) (lf 1071984267011932264) (lf 155659)) (node (lf 90067113590792198824411146) (lf 1035913683047759900) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 1008926169741606970) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407076245678) (lf 138001460740158) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 24740152582149) (lf 94565516541959) (lf 24740152582149) (lf 24740152582149)) (node (lf 106114751766673) (lf 116560447045686) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107603027) (lf 1117002666804641864) (lf 6107603027) (lf 6107603027)) (node (lf 141303889002688) (lf 693631310174011404) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 5570256915) (lf 119853881704459) (lf 5570256915) (lf 5570256915)) (node (lf 4362592315) (lf 126459138850916) (lf 4362592315) (lf 4362592315)) (node (lf 6510338139) (lf 138000521404464) (lf 6510338139) (lf 6510338139)) (node (lf 3260711) (lf 7010501419716539875348) (lf 3260711) (lf 3260711))) (node (node (lf 6375612447) (lf 7114014744) (lf 6375612447) (lf 6375612447)) (node (lf 125907571875973) (lf 981884780365168694) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129454243941) (lf 1130496975293464602) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473755) (lf 104465953177632) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597603) (lf 85769020735499) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 8412616103305648078876) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 8043699256020504772672) (lf 130306155323589) (lf 130306155323589)) (node (lf 811091) (lf 6272523563778688778248) (lf 811091) (lf 811091))) (node (node (lf 6346382602072256233604) (lf 100063074762763) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416606373) (lf 868410) (lf 12416606373) (lf 12416606373)) (node (lf 1843401) (lf 1035940071595622476) (lf 1843401) (lf 1843401)) (node (lf 3178761) (lf 738667307118886924) (lf 3178761) (lf 3178761))) (node (node (lf 954848892909928580) (lf 136348770959472) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581121) (lf 900814488306401324) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 1130517864806744072) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 84664543035414) (lf 3359031) (lf 3359031))) (node (node (lf 87046200935750735069642768) (lf 1008926169741606936) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1892559) (lf 8412616117599299239990) (lf 1892559) (lf 1892559)) (node (lf 1117020816129425608) (lf 138001460477984) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359079) (lf 7010555471708161441828) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10000375941) (lf 13690830855) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693858444) (lf 8265123215508996046876) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731147) (lf 1026926275271098432) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 828753600028393480) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302673) (lf 1026926274868150283) (lf 1302673) (lf 1302673)) (node (lf 101717107957927) (lf 123158724870216) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287955625001034) (lf 1035944469642133588) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326223) (lf 8781415867995595816972) (lf 3326223) (lf 3326223))) (node (node (lf 50031738707987) (lf 475160) (lf 50031738707987) (lf 50031738707987)) (node (lf 1597507) (lf 864785693569187884) (lf 1597507) (lf 1597507)) (node (lf 107598678058756990325784612) (lf 1130517865075179532) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3473729) (lf 127555697704982) (lf 3473729) (lf 3473729))) (node (node (lf 12013887651) (lf 109961632350236) (lf 12013887651) (lf 12013887651)) (node (lf 1646729) (lf 1035927977370370102) (lf 1646729) (lf 1646729)) (node (lf 7584194667) (lf 1130507971215212582) (lf 7584194667) (lf 7584194667)) (node (lf 3359091) (lf 8560226090190170095654) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9664798852) (lf 16644137080) (lf 9664798852) (lf 9664798852)) (node (lf 11745452199) (lf 11543199788) (lf 11745452199) (lf 11745452199)) (node (lf 101553901283135817486237712) (lf 981894677043822664) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056413) (lf 8781695088973470040072) (lf 2056413) (lf 2056413))) (node (node (lf 3288473609) (lf 112159515033676) (lf 3288473609) (lf 3288473609)) (node (lf 34638576050203) (lf 125358553464916) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321693) (lf 123152819372128) (lf 6510321693) (lf 6510321693)) (node (lf 3326235) (lf 936830091722407956) (lf 3326235) (lf 3326235))) (node (node (lf 15944730714125) (lf 1008900880973791256) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 981879283881033772) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 16844587030) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 828755800259641370) (lf 3457357) (lf 3457357))) (node (node (lf 56628540203047) (lf 8264916049926136627228) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979607107) (lf 1026930672914726970) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584211051) (lf 1130507971886301232) (lf 7584211051) (lf 7584211051)) (node (lf 3473789) (lf 1044936280431722544) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548883) (lf 10469212171) (lf 8560226103384309628990) (lf 548883)) (node (lf 783720904639398026) (lf 7527136358968959959068) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388872717) (lf 1026943867054456890) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 1130517869235929162) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 80999653353768227677749252) (lf 100059450884103) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 864788446912544912) (lf 126456051843126) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308438262509879364) (lf 954875278302806092) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3219847) (lf 855760899175268364) (lf 3219847) (lf 3219847))) (node (node (lf 97866870849683) (lf 1117012563684425818) (lf 97866870849683) (lf 97866870849683)) (node (lf 4362592287) (lf 15435907174) (lf 4362592287) (lf 4362592287)) (node (lf 6376087583) (lf 1130484879457419272) (lf 6376087583) (lf 6376087583)) (node (lf 3195179) (lf 828755799856988180) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 1026926274868150296) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 1116992771199549494) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454243913) (lf 1130511268944838682) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277151) (lf 12348801056) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409359877) (lf 1116978478823964700) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238057828838834188) (lf 7822338307344378200092) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793800333) (lf 8265096213702441074752) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056419) (lf 8559955857719852957704) (lf 2056419) (lf 2056419))) (node (node (lf 7527046286980775231620) (lf 112155286781963) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12349489316) (lf 112163071557696) (lf 12349489316) (lf 12349489316)) (node (lf 16711950549) (lf 1117004865827897420) (lf 16711950549) (lf 16711950549)) (node (lf 3293449) (lf 855760899175350284) (lf 3293449) (lf 3293449))) (node (node (lf 10256632915856673923078) (lf 85765799510040) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1441187619047702576) (lf 1008900880973905964) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15504023779) (lf 666609718516678668) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 127550328406038) (lf 3359035) (lf 3359035))) (node (node (lf 2885984291) (lf 123152416636952) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 8043699250522946633782) (lf 44535120437257) (lf 44535120437257)) (node (lf 59930565173323) (lf 138004682096672) (lf 59930565173323) (lf 59930565173323)) (node (lf 3441003) (lf 8781695104366632828964) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221666949) (lf 14630871130) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 9150566931048665137180) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 8043699260418551283784) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161204) (lf 8560054936911655288840) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1433739) (lf 918844280247222283) (lf 1433739) (lf 1433739)) (node (lf 101167352135846) (lf 13422690376) (lf 101167352135846) (lf 101167352135846)) (node (lf 12765570287405265141786) (lf 1117009263874408532) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277077) (lf 909828289194442764) (lf 3277077) (lf 3277077))) (node (node (lf 85232590957989897410068490) (lf 14227767320) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6644392003) (lf 900814490588217388) (lf 6644392003) (lf 6644392003)) (node (lf 128108474425509) (lf 1130488178797658132) (lf 128108474425509) (lf 128108474425509)) (node (lf 3195205) (lf 1044942872669356054) (lf 3195205) (lf 3195205))) (node (node (lf 1315075282931302404) (lf 123155772080156) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 114912455598217) (lf 954868679756480570) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584194661) (lf 1130531060959739942) (lf 7584194661) (lf 7584194661)) (node (lf 3408249) (lf 909828291207708714) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13422952585) (lf 94561892663307) (lf 13422952585) (lf 13422952585)) (node (lf 16040452263) (lf 116559775957036) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 1008916274808094792) (lf 123709085573325) (lf 123709085573325)) (node (lf 140754267504860) (lf 6051198665889813790732) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 5436219409) (lf 981901276328181844) (lf 5436219409) (lf 5436219409)) (node (lf 11584834534455803985946) (lf 136353669906516) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15101305051) (lf 1035953266137808996) (lf 15101305051) (lf 15101305051)) (node (lf 3490077) (lf 6125012668180596998164) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663780156267462668) (lf 100059450884120) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926681115941660810297348) (lf 1008900882047959084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13208400242012188368994) (lf 138000520839190) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3244369) (lf 909828290133966874) (lf 3244369) (lf 3244369))) (node (node (lf 10847144912193109417990) (lf 7084369465202851627036) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385788735498) (lf 954875276826345530) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856897103) (lf 138000521216048) (lf 62129856897103) (lf 62129856897103)) (node (lf 3383707) (lf 8560226095687728234544) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 819740903416971292) (lf 8781587035567761784900) (lf 1204357)) (node (lf 1417261) (lf 8412580074508629049372) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 125351439925306) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488510795824) (lf 138002668699728) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 81000834017453136196747268) (lf 864791193341919286) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3959873587) (lf 12885426234) (lf 3959873587) (lf 3959873587)) (node (lf 14832804037) (lf 981896876067078220) (lf 14832804037) (lf 14832804037)) (node (lf 3318163) (lf 6125012663782550487052) (lf 3318163) (lf 3318163))) (node (node (lf 83418980732527781374738436) (lf 123154631360608) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115691372719) (lf 16643981418) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690051105) (lf 1130493675550572552) (lf 53332690051105) (lf 53332690051105)) (node (lf 3375405) (lf 1044936278552674324) (lf 3375405) (lf 3375405))) (node (node (lf 12751986842) (lf 1008916274136809496) (lf 12751986842) (lf 12751986842)) (node (lf 8412670170696942895236) (lf 8043645207327418089526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500738633) (lf 1130531060154433562) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408225) (lf 1044939574134423584) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483134469) (lf 12214255627) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 918820093004709916) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 8265123235300205346880) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 991349) (lf 693629111553441800) (lf 991349) (lf 991349))) (node (node (lf 253963) (lf 7114014731) (lf 253963) (lf 253963)) (node (lf 1499191) (lf 125357211287616) (lf 1499191) (lf 1499191)) (node (lf 52233044189259) (lf 9150566961834990714964) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244301) (lf 828753600296828940) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768329) (lf 954848888546885656) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691389105) (lf 94565516656684) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 137998104789004) (lf 15504007331) (lf 15504007331)) (node (lf 3506491) (lf 1044925280483049494) (lf 3506491) (lf 3506491))) (node (node (lf 6644129827) (lf 125351842578456) (lf 6644129827) (lf 6644129827)) (node (lf 14027399365) (lf 954863184077553718) (lf 14027399365) (lf 14027399365)) (node (lf 61030076604459) (lf 138001058660388) (lf 61030076604459) (lf 61030076604459)) (node (lf 3285391) (lf 882806693175001126) (lf 3285391) (lf 3285391)))) (node (node (node (lf 188423) (lf 15436177510) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 9150593952646429409308) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 918844282663174216) (lf 1712209) (lf 1712209)) (node (lf 2056411) (lf 936849886690279432) (lf 2056411) (lf 2056411))) (node (node (lf 1695919) (lf 1008916274136809483) (lf 1695919) (lf 1695919)) (node (lf 136902151184567) (lf 123158993305676) (lf 136902151184567) (lf 136902151184567)) (node (lf 137453651968154) (lf 9150593986731289870426) (lf 137453651968154) (lf 137453651968154)) (node (lf 3277079) (lf 8560145011103226118156) (lf 3277079) (lf 3277079))) (node (node (lf 8043492070650799079562) (lf 15435874328) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1663171) (lf 8412634126500250615852) (lf 1663171) (lf 1663171)) (node (lf 130307766132901) (lf 1130500273425743892) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457353) (lf 765696601867157530) (lf 3457353) (lf 3457353))) (node (node (lf 125905692565667) (lf 10469900316) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077641) (lf 1035933474257109050) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 1130507971483648042) (lf 7315693613) (lf 7315693613)) (node (lf 3506553) (lf 7453340383171314171946) (lf 3506553) (lf 3506553)))) (node (node (node (lf 221195) (lf 981879282806915079) (lf 221195) (lf 221195)) (node (lf 62126769446959) (lf 126455380754476) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085556881) (lf 1026930673317609544) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449862207) (lf 828743704692031500) (lf 7449862207) (lf 7449862207))) (node (node (lf 11879456905) (lf 116557561544788) (lf 11879456905) (lf 11879456905)) (node (lf 4094124077) (lf 14630600794) (lf 4094124077) (lf 4094124077)) (node (lf 15101305045) (lf 1117018059967430756) (lf 15101305045) (lf 15101305045)) (node (lf 3244321) (lf 738671705165398036) (lf 3244321) (lf 3244321))) (node (node (lf 120956816408724) (lf 100063074762776) (lf 120956816408724) (lf 120956816408724)) (node (lf 117111747289283) (lf 1035922479409578028) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040927463) (lf 138002668584982) (lf 16040927463) (lf 16040927463)) (node (lf 3375445) (lf 8560172040397571784730) (lf 3375445) (lf 3375445))) (node (node (lf 126455515504802) (lf 819740901202378780) (lf 126455515504802) (lf 126455515504802)) (node (lf 927853687049044106) (lf 112157702848570) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449960527) (lf 114361558278224) (lf 7449960527) (lf 7449960527)) (node (lf 3506559) (lf 1071961177267748926) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 548869) (lf 1138712) (lf 1044946176573243466) (lf 548869)) (node (lf 58827831877675) (lf 954848888547131420) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 116555346772026) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407076245678) (lf 909831586185822270) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1400971) (lf 1035922481624170540) (lf 1400971) (lf 1400971)) (node (lf 91882494649641645491191824) (lf 105565330604086) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1008921229322190992) (lf 9150620998433449492552) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018081) (lf 666609716973174796) (lf 17249018081) (lf 17249018081))) (node (node (lf 1543675923) (lf 1008926172627337306) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 15033253984) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 137997837049864) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 1044916484389994516) (lf 3162407) (lf 3162407))) (node (node (lf 2214846491) (lf 119852807700504) (lf 2214846491) (lf 2214846491)) (node (lf 112713432342661) (lf 900819985864540214) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911015) (lf 1130493676758532122) (lf 16040911015) (lf 16040911015)) (node (lf 3359067) (lf 93464796938272) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597579) (lf 981870490002604060) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 7822320292945868685340) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 900825486107148352) (lf 130305886871749) (lf 130305886871749)) (node (lf 974947) (lf 1130534363923857512) (lf 974947) (lf 974947))) (node (node (lf 112710479093893) (lf 1008906378532012043) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466515) (lf 15033172026) (lf 1466515) (lf 1466515)) (node (lf 1843413) (lf 9150593979034708475980) (lf 1843413) (lf 1843413)) (node (lf 3514795) (lf 7453178237092054122508) (lf 3514795) (lf 3514795))) (node (node (lf 117108525670533) (lf 7517061131) (lf 117108525670533) (lf 117108525670533)) (node (lf 105565935485086) (lf 7822239236948668891180) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101305041) (lf 1130507969201946632) (lf 15101305041) (lf 15101305041)) (node (lf 3244337) (lf 8560172037099036901396) (lf 3244337) (lf 3244337))) (node (node (lf 35736342700049) (lf 112157702848536) (lf 35736342700049) (lf 35736342700049)) (node (lf 1892553) (lf 7822320307239519846454) (lf 1892553) (lf 1892553)) (node (lf 136904835899593) (lf 138000520839200) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424613) (lf 828753601907441700) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000343173) (lf 12886040640) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693907620) (lf 954848890023739420) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6376005711) (lf 1008911876761583680) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 6272631650169745866760) (lf 8121147447) (lf 8121147447))) (node (node (lf 647215) (lf 954868679756480523) (lf 647215) (lf 647215)) (node (lf 11437512784544503578662) (lf 112163608428616) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909905947) (lf 1026937270387376212) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244303) (lf 7453250294686092181516) (lf 3244303) (lf 3244303))) (node (node (lf 50029725442067) (lf 1116978477548142616) (lf 50029725442067) (lf 50029725442067)) (node (lf 140750441922744) (lf 8265006130714777223212) (lf 140750441922744) (lf 140750441922744)) (node (lf 57731139018789) (lf 138001058463756) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375425) (lf 855780690384781334) (lf 3375425) (lf 3375425))) (node (node (lf 11476983971) (lf 100066027552796) (lf 11476983971) (lf 11476983971)) (node (lf 15638077641) (lf 9150593966940080570422) (lf 15638077641) (lf 15638077641)) (node (lf 13355929156955920744490) (lf 1130496976098770982) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3457393) (lf 1071957877524906022) (lf 3457393) (lf 3457393)))) (node (node (node (lf 79791760533807327459983364) (lf 917515) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702695) (lf 85769424027676) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192781) (lf 954873079682203720) (lf 62128917192781) (lf 62128917192781)) (node (lf 1711431637323710524) (lf 8560199052099731406856) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 3288473613) (lf 981896878281670732) (lf 3288473613) (lf 3288473613)) (node (lf 33539064422427) (lf 136353133035596) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241869853) (lf 1026943867457142880) (lf 6241869853) (lf 6241869853)) (node (lf 3195163) (lf 8560226075896518934540) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236565) (lf 94561892663320) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734412161093) (lf 954857686116761644) (lf 46734412161093) (lf 46734412161093)) (node (lf 1044961022799544484) (lf 137998642167828) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3293515) (lf 6493992588950267789338) (lf 3293515) (lf 3293515))) (node (node (lf 15369281669) (lf 7527046286976412385308) (lf 15369281669) (lf 15369281669)) (node (lf 50032947060803) (lf 954873077803057210) (lf 50032947060803) (lf 50032947060803)) (node (lf 130307430383788) (lf 1130534359763107882) (lf 130307430383788) (lf 130307430383788)) (node (lf 3391869) (lf 8560226092389193351210) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286731) (lf 105557411430411) (lf 7674728344649111994430) (lf 286731)) (node (lf 90068884478223274941366282) (lf 85769020981276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132458688581) (lf 1026940568519524410) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129856946225) (lf 1130531062570352702) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 24740957921293) (lf 94565516541963) (lf 24740957921293) (lf 24740957921293)) (node (lf 864788446912544912) (lf 119858981978166) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12470404363979179180050) (lf 8043735291414593568844) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3162371) (lf 738667307118805004) (lf 3162371) (lf 3162371))) (node (node (lf 10403094675) (lf 119856096428122) (lf 10403094675) (lf 10403094675)) (node (lf 35738356211759) (lf 15301689444) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510338127) (lf 138001460928574) (lf 6510338127) (lf 6510338127)) (node (lf 3309863) (lf 828753600833699860) (lf 3309863) (lf 3309863))) (node (node (lf 2080595991) (lf 7516667928) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 1035927976698921014) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755045) (lf 1130500273828397082) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490139) (lf 107764488110112) (lf 3490139) (lf 3490139)))) (node (node (node (lf 873787397950750852) (lf 85771235967004) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 59926672416805) (lf 900805694495195164) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724033677) (lf 8265060184905422045248) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 6493884492663606050824) (lf 811059) (lf 811059))) (node (node (lf 7526974222789667537028) (lf 100064887177270) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416606357) (lf 917562) (lf 12416606357) (lf 12416606357)) (node (lf 2040033) (lf 1035940071998275660) (lf 2040033) (lf 2040033)) (node (lf 3211529) (lf 747674506507845644) (lf 3211529) (lf 3211529))) (node (node (lf 30238650343447) (lf 10469212184) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738356260913) (lf 918828887084318764) (lf 35738356260913) (lf 35738356260913)) (node (lf 6913040483) (lf 137997836861448) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 765696601867108374) (lf 3408183) (lf 3408183))) (node (node (lf 87046201075363972919787536) (lf 1026940568519524376) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 126457663258818) (lf 900819988146356278) (lf 126457663258818) (lf 126457663258818)) (node (lf 136355080093896) (lf 138002265882656) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457383) (lf 8560081973902582349860) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074117765) (lf 13691347020) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 8412697168098940895260) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 1026926275673751616) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 7674593206973476683784) (lf 2039929) (lf 2039929))) (node (node (lf 1433745) (lf 105560230330379) (lf 1433745) (lf 1433745)) (node (lf 105015777091751) (lf 125357748158536) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955625000986) (lf 1035944470044786772) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3178773) (lf 7010555458514021908492) (lf 3178773) (lf 3178773))) (node (node (lf 85231410240267290920763402) (lf 12885426200) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 864785693971841068) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076771388835266596) (lf 137998105296908) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506497) (lf 936853181466918934) (lf 3506497) (lf 3506497))) (node (node (lf 15235113123) (lf 112160655638556) (lf 15235113123) (lf 15235113123)) (node (lf 15638012041) (lf 100063075188790) (lf 15638012041) (lf 15638012041)) (node (lf 7315742821) (lf 1130514568285077542) (lf 7315742821) (lf 7315742821)) (node (lf 3391859) (lf 8781695105466144456742) (lf 3391859) (lf 3391859)))) (node (node (node (lf 109960827576452) (lf 819749693805658123) (lf 109960827576452) (lf 109960827576452)) (node (lf 12819226795) (lf 105564659515436) (lf 12819226795) (lf 12819226795)) (node (lf 101553901350691461298487312) (lf 981894677446475848) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2105581) (lf 666609712141336588) (lf 2105581) (lf 2105581))) (node (node (lf 5435957257) (lf 112157702848519) (lf 5435957257) (lf 5435957257)) (node (lf 32439015923739) (lf 126458065109076) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820749) (lf 1117015860944126048) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 1044916484389912596) (lf 3375389) (lf 3375389))) (node (node (lf 18143888187405) (lf 1026915279751708696) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021381) (lf 981879284283686956) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029942616103) (lf 137999715434518) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490125) (lf 7674611231267590848538) (lf 3490125) (lf 3490125))) (node (node (lf 10846928735012479320070) (lf 774704904928591900) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99739700883462732043010058) (lf 109958276907066) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929871) (lf 1130511270421233712) (lf 62129856929871) (lf 62129856929871)) (node (lf 3506557) (lf 7453340386469849055280) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548899) (lf 10470121500) (lf 8781695118660283990078) (lf 548899)) (node (lf 95669055742090) (lf 7822284264148849655836) (lf 95669055742090) (lf 95669055742090)) (node (lf 100344827939109294114947084) (lf 123152416636986) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454063665) (lf 138002266046538) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81000833945388945089052676) (lf 100059450884107) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105564995960976) (lf 12214681654) (lf 105564995960976) (lf 105564995960976)) (node (lf 12544308438262509879316) (lf 954875278705459276) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3252619) (lf 909804095509020684) (lf 3252619) (lf 3252619))) (node (node (lf 1220629) (lf 123152416636939) (lf 1220629) (lf 1220629)) (node (lf 4228341815) (lf 15435956326) (lf 4228341815) (lf 4228341815)) (node (lf 12913153249393756454942) (lf 137997836271624) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244331) (lf 7010555462912068419604) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 105560230330392) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167502018) (lf 7379562420672666271798) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500755017) (lf 1130514567479771162) (lf 66527500755017) (lf 66527500755017)) (node (lf 3318163) (lf 127555697704992) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 11543085063) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 8043699236229295472668) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 8486457142587358347328) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056371) (lf 101164196741128) (lf 2056371) (lf 2056371))) (node (node (lf 139275) (lf 112159514787898) (lf 139275) (lf 139275)) (node (lf 12349489300) (lf 116561118134336) (lf 12349489300) (lf 12349489300)) (node (lf 16711950537) (lf 8412697198885266473044) (lf 16711950537) (lf 16711950537)) (node (lf 3326217) (lf 1044912086343483404) (lf 3326217) (lf 3326217))) (node (node (lf 10256632915856606773254) (lf 864776894657298456) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1441187619047702560) (lf 1026915279751823404) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15369789635) (lf 1130484879725854732) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 765702099425329174) (lf 3391803) (lf 3391803))) (node (node (lf 3422855203) (lf 123152819290136) (lf 3422855203) (lf 3422855203)) (node (lf 57729259970569) (lf 918834387058524214) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930565173291) (lf 1130494776941264932) (lf 59930565173291) (lf 59930565173291)) (node (lf 3457387) (lf 828755801064947750) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221798021) (lf 15033171979) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 8412724189696705167388) (lf 7449485359) (lf 7449485359)) (node (lf 1695947) (lf 8265060189303468556360) (lf 1695947) (lf 1695947)) (node (lf 17249018089) (lf 8560081958509419560968) (lf 17249018089) (lf 17249018089))) (node (node (lf 1695883) (lf 918844284475113544) (lf 1695883) (lf 1695883)) (node (lf 104465887019174) (lf 136352864600136) (lf 104465887019174) (lf 104465887019174)) (node (lf 137453719216330) (lf 8412724223781565628506) (lf 137453719216330) (lf 137453719216330)) (node (lf 3162391) (lf 936849886958714892) (lf 3162391) (lf 3162391))) (node (node (lf 120407194837147) (lf 14630469656) (lf 120407194837147) (lf 120407194837147)) (node (lf 1614019) (lf 900814490990870572) (lf 1614019) (lf 1614019)) (node (lf 130307497681061) (lf 137998641659924) (lf 130307497681061) (lf 130307497681061)) (node (lf 3227973) (lf 1044949469739221014) (lf 3227973) (lf 3227973))) (node (node (lf 10773348923200854310916) (lf 125354795368476) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15638012101) (lf 981890277923356730) (lf 15638012101) (lf 15638012101)) (node (lf 7584194637) (lf 1130534359494672422) (lf 7584194637) (lf 7584194637)) (node (lf 3424633) (lf 936849888971980842) (lf 3424633) (lf 3424633)))) (node (node (node (lf 109960827576452) (lf 864785690750451723) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040583343) (lf 119858310889516) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573321) (lf 1008916275210747976) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986864223) (lf 6124985642184786214924) (lf 7986864223) (lf 7986864223))) (node (node (lf 9731940489) (lf 1008922874092453972) (lf 9731940489) (lf 9731940489)) (node (lf 11584825526706189451290) (lf 123159932829786) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14832853205) (lf 9150621013826612281444) (lf 14832853205) (lf 14832853205)) (node (lf 3522845) (lf 6272586620770541846548) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663781805736230924) (lf 864791188308672536) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 112713432342723) (lf 9150593961442522431532) (lf 112713432342723) (lf 112713432342723)) (node (lf 108203214782563847118798886) (lf 16845832214) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293521) (lf 936849887898239002) (lf 3293521) (lf 3293521))) (node (node (lf 88859811120685952352403462) (lf 7379517370382741323804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 1008918473160097850) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211023) (lf 1130534360165761072) (lf 7584211023) (lf 7584211023)) (node (lf 3408255) (lf 8781695110963702595632) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335429) (lf 85765799510027) (lf 1044942872669569092) (lf 1335429)) (node (lf 26941055131685) (lf 864776897476165660) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301387) (lf 125351842578490) (lf 121510062301387) (lf 121510062301387)) (node (lf 13577312604388730732592) (lf 1044949470611832912) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 95118293082253) (lf 918834388870463542) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959840803) (lf 13422362682) (lf 3959840803) (lf 3959840803)) (node (lf 14832803989) (lf 981896876469731404) (lf 14832803989) (lf 14832803989)) (node (lf 3326211) (lf 6272586616372495335436) (lf 3326211) (lf 3326211))) (node (node (lf 10182981044251920580612) (lf 1117015862219309152) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115691372703) (lf 16643981424) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332689952801) (lf 1130494775062216712) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391789) (lf 7453340371076686266388) (lf 3391789) (lf 3391789))) (node (node (lf 35736342749209) (lf 109958276907032) (lf 35736342749209) (lf 35736342749209)) (node (lf 8412670172896167501956) (lf 8412580088802280210486) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66528037642313) (lf 1130534358689366042) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490145) (lf 1044942872669356064) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630618117) (lf 12214951990) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 918820093407363100) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 8412697187890150195264) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958565) (lf 8559982879317617229832) (lf 958565) (lf 958565))) (node (node (lf 385035) (lf 9329000506) (lf 385035) (lf 385035)) (node (lf 34638307680295) (lf 126456722931776) (lf 34638307680295) (lf 34638307680295)) (node (lf 52233044189211) (lf 8412724220483030745172) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260685) (lf 7453232280287582666764) (lf 3260685) (lf 3260685))) (node (node (lf 18143619751945) (lf 981870486713761816) (lf 18143619751945) (lf 18143619751945)) (node (lf 141300197744825) (lf 1116987273641410604) (lf 141300197744825) (lf 141300197744825)) (node (lf 1035953273856082082) (lf 1130493675819008012) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522875) (lf 101166210138134) (lf 3522875) (lf 3522875))) (node (node (lf 11208532131) (lf 1117018059967332376) (lf 11208532131) (lf 11208532131)) (node (lf 1646789) (lf 9150539923744552026166) (lf 1646789) (lf 1646789)) (node (lf 58830516477995) (lf 1130514568150859812) (lf 58830516477995) (lf 58830516477995)) (node (lf 3309935) (lf 909828290939273254) (lf 3309935) (lf 3309935)))) (node (node (node (lf 319495) (lf 868359) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 1026906484061798428) (lf 4228243495) (lf 4228243495)) (node (lf 62127843434569) (lf 9150503904843137646664) (lf 62127843434569) (lf 62127843434569)) (node (lf 958557) (lf 1044936277747367944) (lf 958557) (lf 958557))) (node (node (lf 927837191354318986) (lf 1026930672914726923) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 16711688377) (lf 125358016593996) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 1026940569324912730) (lf 1810525) (lf 1810525)) (node (lf 3293463) (lf 7674728317161321299980) (lf 3293463) (lf 3293463))) (node (node (lf 981871590655615114) (lf 868376) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1859779) (lf 918828889097732140) (lf 1859779) (lf 1859779)) (node (lf 128108474179749) (lf 138001058529300) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162443) (lf 101165404782618) (lf 3162443) (lf 3162443))) (node (node (lf 15369281699) (lf 136349911810076) (lf 15369281699) (lf 15369281699)) (node (lf 14027399305) (lf 105560230330426) (lf 14027399305) (lf 14027399305)) (node (lf 7315497005) (lf 1130514568553513002) (lf 7315497005) (lf 7315497005)) (node (lf 3539321) (lf 855777393997496362) (lf 3539321) (lf 3539321)))) (node (node (node (lf 352267) (lf 981879282806915083) (lf 352267) (lf 352267)) (node (lf 62126769446957) (lf 11543593004) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085524113) (lf 1026930673720262728) (lf 123709085524113) (lf 123709085524113)) (node (lf 210014640652382) (lf 7010429357724455305228) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14026940553) (lf 116555749425163) (lf 14026940553) (lf 14026940553)) (node (lf 4094124061) (lf 14630649946) (lf 4094124061) (lf 4094124061)) (node (lf 15101305037) (lf 126451354255462) (lf 15101305037) (lf 15101305037)) (node (lf 3277089) (lf 747678904554356756) (lf 3277089) (lf 3277089))) (node (node (lf 120956816408716) (lf 1116992771199516696) (lf 120956816408716) (lf 120956816408716)) (node (lf 125907840311491) (lf 1035922479812231212) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777063) (lf 16845094934) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391829) (lf 8560226083593100328986) (lf 3391829) (lf 3391829))) (node (node (lf 126456052375714) (lf 9150404801462079504412) (lf 126456052375714) (lf 126456052375714)) (node (lf 981897982156300426) (lf 981901273039798330) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7449960495) (lf 138002669437008) (lf 7449960495) (lf 7449960495)) (node (lf 3539327) (lf 909834889216999492) (lf 3539327) (lf 3539327)))))))
set_option maxRecDepth 524288 in
private def p35945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8fc6fb823d1bce013c88e8669064e0d2c22f806d1a651d963b280d3224d1d966a88401224636d4072826900f619ac8928de704961d94893819b1c4a360c6cf8169225604f409c9128a257042c02e90cd21c2446406482591bae07ec15e81310dae1b6434886950df21b9c0d6850d02a1449e200912304d2449a894cd691a66014c84047658802448c1348765224f43dc19347659aa210046da80292212367c0b491251bce19ac12581bf1bae096402f802d01ca438403d865d01b6100c7128d831c36433408584c90ec944966a88401224636d407290e104d201ec10e865d046e086c6e28029005a00f48848d9f02d2025435c86910dca449419380db080638946c18e1b021613240a85125880243dc891c66b22430924126808704de447a88ec4010cd6032c06680cf064e0a3488e8249049a447e0e0821aa23b100406680cf064e0a346fb832d218a0344065821d0cd2197405180fb01ee0ffc7108db5069634cc70d90e1059e016c0408dd704a6435a3b2c15101921b9c34dc7e30d89002e0a886e70dd61a5434d86c50eca032400583ee88031004701511b8df206b288cc10b00ba442a85cc6692171445e19380df065a110c0d580c921b21be288ac65d222702140af50d1a1a205a40418d50a2230334147445f80b603c4870825100fe117c0cd8e251b06367c866813d221f042c886c0c922171b1c34b86db0265117e128807f06560c9c167832d1b06375c09e81b908bd44260cd90b08e53117c09e8d8288bf03c4870805f03561be437e86ff0d221a5c34d86c30e0e1ac439480c903e201ac03282890ada117c01c8e2120ae384a883c05f03de1c1c34886ad01da4384883813d00060192883c05f027a04c40f791058dba440e3de870ca20304c403290ff8dae43f63f086ac880343fc87e82d90802439c6f3866d064e0334069819b051e37dc10f82231b8a3544159804f02fa02b287fcd830802439c6f380cf04d237dc10f82231b8a3544159804f1ad201b4699813b129a081c4af50fd8802439c6f3866d06464314196833d1b6a37dc87080f1043e088c6e28d510566020c02780ad1ad201b40b2817d1a66066c858813f006a041487dc1ab02361b4637d87e30da143e620283eea1ef0cf470150e7810e439a87ac42307fd435634e870e8d0b0bec33344018cba29dc200819b1c4a367c26490ca880329fc536883b21ce379c104820b080229ec2e78531106e20e432e8a7721ca0c1c86a8323064e0af4067827304d2375c6fb81ef0e161a5c36386850192039c0768d5121e734cc878c04500d91a1686683eb0d0a1704877c7f721db1fa43d950d59c060cb453f8a6d1076439c6f38209106e20e4872833d1b6a43546fb50eb84d203e414950e98e1e032434e86caa1cf09bc10b50e5a1c236d2871c3d900e543860c48d82a1bf06e40f750dd8506436e064872321b31f8436150d78cba03d414187230d221b0c06484452195435607882830e461a4436180c921a7433471250d182ca059c0b48d691aa2433e02680aca19b197422590cba0f6386a863ca810b2629f2200c401218a360c6da90c71a6604f44a450c9a17e3712863d0b500d9431606690c3819e0caa860c273217f06fc0fd4401880219a485f82db0cb542fe20086591c0542f613990bb837e07f23e3c61b0d4b1a943e3440188022a0c2c58307211142e606780fd216f0d2c19350b58cd618d4024804b0ad14226321868120721942200c66b0c6a158c54190b50802389c33586350ac60efc84444018cba2d5c4488b8116de0e141bd840116c142d6713859f1501100620083e91c3542ce22e8436a1631974857c08502c540f6321903c864b0b3c7014323864a0364191473381b60c9a354c6a90e6542b60e481cb0c751a9e35387dca15713b40d185228e8f1d1c19b40a181421102355c7d30d561fcc854c6430d0542468488734a14f0a8c15b50a58f3e1a9c3a78336a147070c01750a18d561d1a84fc7470d561fcc84ec64b0d051cb63fa872ca137148484cc77f0fd21e7284bc63d0ca9425627c86748f031f643c047878f0e1fd437746e38d4e1b8a849c7f50f0d42463fa87d2a11f00a4015853ea11b141c050817e85030a040d3833aa11709b410a448b8a0617841c7843689031204068848aa113167c5385087803a00ac1cc5085810e0704841c26f0429420607e806ca0ff0f8c039507d86ba416a83dc08908ae0d742015079850a41de38387e10e4541d63de86dca0e7115c838c3af20df15e431d506d81ae00ba835c6670f4e1f643f541c3838641a60e2863aa0cf13fc21e506587b201ba3c9c7e10f25418e27f8440a0c30f84038505f8bca19d282ec0fd00e10f6e1ed8070a0b7022422b83faa0b334ac2648d2ea0af114c1de905586ae0eba829c45307920eba1eac0ff07aa01ba828c667066a1f9c3f48748a09f079c0ef802ea09b141c33a504b8fea1f92824c63d0ca6152c823c7d50f4b1fa43d2423189ca177c11886670e421f243f650458bca410e27f8674a08313941f484d2a07f161c814447f89c2133a23bc47708fe037a81ec65320771a0481cc7d3206f1fd43f950358c7a40ce32386549443288417d83031421288651082ff17c140be81790318ba62c6a817c1e3150140b62ec827f0c3d40ae14e830905f60bc2814c1c704da0802328c63d0ca1409e2328469194d) (ReplayFast.packedGroup 6 0x1a3a8cac05f04ae464e86f9151057a17cc191832d051146463e8870aa31f35cc6ad8d21231b04ec098518b845a088c6dc472b80be095c8c5806d019a033c07b80ff064e448c69e8db1065a439c03d872b044636928c5c66d003a011402480472212448c69e817f1b42355c6c2816d045a27128c4c6fd230b1f4435851838cba41ec695517180be45c28a6c07900fa01fc6c48dc7033645326eac5bd1b9d1a8e07b806c8013002c6b8805d028a460c12b80091b8e021c137821704360874891801f005207046d191091b6e03c40c48d8900fa449c86d8d1f0c2a184c07b80711ba20f846ea4009801635c48bd805d028a460c12b807f0406368c078818901921b0c34886f90e46461415e8323218a0cb435180090512350410e821f0c2a184c0418db71ba237540279061015a347c0b29187827a06aa8c2c07f031245fc8c1c65d089a460683d8dcea2ff0174064913d026d45ee082810b22f545f63fa8734a2f744246c4517981b60caa8bbc65d20f545d607880ed1a3545ce38a90f7050934fe10f8d3ea2e300d4032516f8fc61aea86dd0db050945b615e90dea09718cc333904b0f991fce333904b0fe545ae81b87a2a2d303ec8b3c04f01591a5610e808100be1b1436386950d2e1b9c3b0870b03ea07c415e8013002e4314195815107de03540b28405012602cc6a1516580fe017c0dc9151041e458e38491618fc61c5289dd13b0e15457e02f9150a2bb373c695915101da41e28adc18702d2032404b91598d861f8435c51578cda01140238180a1eb114487a46a181921a8436651558d8e03228a9c1b1043545460dc81f0a1eb020c32e90f4a29f19a431b82d506960c8a8a6d0b104de452e014821aa29309bc10d51378cba11346afd07b1be11a8e03f822301ce0022005c00b2246439c0a286a31abe376a88ec6db026142de082810b221236326afc14500161a8c139866900fe42dc1a58323064e0af40668185033635dc6d5911d226e04e403680471abd451e83d8d96a2732c6c1038aaea20f01940018130a0c30124830472b81ea11243954287850e032287bc7e30e4942de0a2800b0d4637a25b6c04700d91d96044845101bd1a8e89190e704e619b432e82cf06460cac0fd832d01a6036c0c2819b005a06c40df817f08061d943518da71b1e35146dd8dd91bea37c40b484c9044e27aa351c05d216e1a8c5b6821f044634fa351c05d0d4542de336817f0cba350c6dc8d8d1b4a377c6f1822d02d213244f5476581a6439c87b8d72801709cc00581bf220e002c13981450cd21d9485b818503360d2c19182bd2271451689e80c8a26b44d4064513f8fa21b6a89cc08321fa37a489f9138a2872b042f68ac2a28317b44b0513f809e01b288ec2571aee36ac6c8805d021603c4098911d227b1b6c89dc7d10d8d44e68968d77226f349402e825701da36ac6c8911d027a042c89ac6c920ea04c285bc2730cd242da395c0c90c2a0a1e36582870d3b1a743955133a262366c0cb8d6aa263063c0c98d7ea25f16f457e400984ae197414190dd0e46002402e86911ae61c4c83d820f0b7a35ea896c07d00fe3632895cd8f031e35d2894cd8d031e35ca43ec7e10dad002e00582730c6e21f40fd510f80ba443a893c05d006e03ac09e90d980ca032486c86aca23b35dc700805d089e0322883c2cf03f51bae3de86ea96db097403f865d089a16f45b6820f0e2a1a5436280c901e236142648db2a1ef00a4884802d0cba036c2018d751ade35ac6bd8d7f043e16f42648b6c8017051431b800b10fb0b3c15a47658cd2033485b440194fe17ec53e400b80524424016801f0cd609cc04190fd048e07ac32e830706464314195832d016202b406d8185080a0594201800b1aea35cc6b68d7f1ade35ac6bd825700fe03c422784c9043e21f486e400b8cd6091c02e800b0d4616f42008a968d47097403f8df11b7e36bc70b821f01e2113c86e44018cba16f453f8aad15fa0bf414e864b058e1cbc351873705e613246e1821f1be9002e6d28dd91b1a378c6ef80f104ae01f4085844f0992002a0a2c66b08021d94041814521a609cc87b824721fb071c10d50f7a1a6439470150f3865a06aa872c33d21c30b3c19150d3a1ca434a86bc2bd065a41da869cdd721a637dc87084010eca08e46f3825900fe017c71290cd01921b1c34b870b21be0af486b50e18eca36d488e80eb21e5435e87b8322a1a705146e28dd703661d940418401043a19ac13d824704de086c01491091b3e01f4869868f01e236d2347c25300be032486e86c7065a1a5c191870b064b0af40f741458eca100410e823d047e379c6fb807f04a205140c28e251b0636d4866805d01e2032436386970e160c946eb90dd21be117e19682bd064505163b28401047e19a40a2827306560c9c167834a828b36d43b28401047e37dc8938d3301da08f46f38dd70372017c22f8165222a367c027911d010602bc128807f043a43848838323065a0a0c86b87231c421a4421784230d1e1c4c7098e1b041a00e41a7814500311c1e87e8706864b09cc0df832503f51ca60c7813088bf36d422f91271a65117e3b28401047a379c22f82731bae06e411f8df704a201fc8838323065a1ca2883c765080208fc6fb823d1bce06e412882bd220e360a893c765009e44740365077850641dc0f751258fc21c1a22fc7650802)) (q (ReplayFast.packedGroup 6 0x1c340f781f5001e15b4064860d2477113c8665231a47202fc91a9230a27744ec0fa523181b603649185239817e066c0c2805b237a36b4075813d00ca1ab43f086d7026948de32e830d171948d636e81852467016c09e8134a46319f4917c6091b69489e0c280d300b6197409e81310356041491340bf817e4762916c0cd01b20a5a915c317116147660cd8d7901b24762914d21d1a71489632e844b20f635ea05fc19b01b2034c02d865d058246f46d680eb027a019435686af0fc21f8c36186d70d76489405f825304b237b46ee91c3243a086c10e8d4900520254913c16502c148960cd8dad027a061402d92251ac2041c0995225833636b40758e0d030a016c8dd8d4900f60324911c44b239143ce0c280cd01b219ac1258da121e60a3a910c2692389447e89f86e88d370064064869b0d251c6e3cb871a9b7736ec6ec8087223d487e90f8d9ea41b0704906521f85da379a3abc7d10ead48760418239042d486e1358608a433456406452178d8a032290ac0eb1b45484e0838d70a423021c8f3520f81f20a3a906c087046e08628f8c13b23e1482e8c481aaa413461435e5207821604c2902c19b240709a4193520180fe083287ec63d21f9057e042866d0cba099c14780cd01f2057c8ffd0b1021e060a8fec2fb061a0cd28fdc265043547e636580c9089647de8bb8daea3eb1fdc39bc7e90e6d47ce02d80eb031206ac09891b7a27e1bf26a9d0b1021e46dc6a991f1827e35b28f7c2d905a547b63bc87450d81459e04180f9047e459a8f5c6850e951a863508778a3d3074c15c51e7838e09b410d51e584ce07ea329c65323c7199c3ea87e90fcd478602482b8a3bf007402291dd830605828edc0cd16d9476606d8d7f0cfa46d63048d828c1f18f430746a78d4e1e0a8d7c267217d457619e8322a1fb190c329485f8c6e46ba3ebc7f70f131fa43c4477f878e12123a3d13f0e2d1cd68dc87350fea1d1a342c7d90fad0cce36580c881372ab4334809b060e0c3418b8ac1152e0b641a3409b90c619b432e809b066636148ce819b2212057c6b68d57003a060c4af86a30276346a199c95f0666026c431866d0cba1a1408b813f1ad6345c0cd910902be00748ae46859ad646746a943338cba2bf4199895f035204e458384af094e2c7457886558c7a190c307c655091a138c3ea849709ab1fa43bf433381362b041998637056e46746c84333867a183c19984d52369183e55682fd05fe29fc4ed9123013e0294036895f027a04e468c919d1a291356321863d0e6a1fd43e98654813736b46bc809b12be04f409c8d271ac203f45b64333955a46e416c8a96813736b46c98d790cd20d246f68ac1013608748e18ddd044613546a4409b9bda0ccc0788d931af206243358a7f0136092426ad1bb1ac204e44af409b955a218c31b820305ea1cfc3a987ff0136384434082710c9643f416b8a9681371cfc3a987ff0f221cd43fa87e50cba2bf404d844f089a1a0c31484d48137095c53f8d0f155a197457e886110be032486d86c30c1e1f8434286b909ce13944ed8ae3013602ac6a451d7843637728eacb3b061a2d328e9c67d1b35474619e8d90a1430cd48508734a39f084c38b87d10e1647368a891cb8ada180a8e4d1771c11471e704844d1c21470e04291c2a38b066c19551c38432085c01480d9216147060d88218a37f163c82451bb810a19748dd51bd810a197401980351a9235848ddc10f02f205828dcc29d062e0bca8dbc13d0276355a8dac2df163946ce13b91b188aa1822200c401028a29fc2f68a80a35f467415b51ab9b1a16f46cb50b9819a42e282cd0591a31453e23383e91c2910068a7863704ee0cac20091ab05a946b60a585151b3546ae13b85870c09453e13b840104f6036c3068587229d46a6085917ea34f115406f51a584a2094c6e350b780ba378c85b8197026d468e8c5832aa343112c8c04401880209ec00491a10cba29dc13b866d0cd2036c22a832b0a560b3c53c850d1ba54686200827b0012467e13b8608a33b043c88450cf819a034c867519ba336467469b81671a7546760b781691aa9466e6ab8d8502da34f2395c4430c11100620082770e56462e06d86088e57100413b872a88031a3c2009133030a42c4087801d010a19740af866d22bb1a8c0c150b59b5e06246bd440194fe1a3c0a290e7080241fa395c72b065541fe6d281891ae5100612981eb00be19742de84010ada1c4e2f6907b22b91a3e13d868e8d2f1f84389468f8d2e1a3a69fd18b1a7e350a34bc69700da033406790c50e570b641934697879a42d4010800b0c6a01d406680cf01a2431419383af05ba16c42c44691809241fa347c72b028a0024348868f089a460a347c14500121cac34880f10d1e348403f91928d1f021c13782170436087401481b122121a3c03e8d188d2303c4348808704de086c014802d22121a5c8cb807d100a04f46b546978cba110c226844f0806385a348c6970d2211348bb8d7b027a17f44af51998cba465683d8dde8d2f01fc402813d1ae51a46078805f04ae032436186c70d221a5c356870b232635cc09e806512be00142fd81f0a327017c12b80c90d8e1a5c38586c30d221c8c8c9472b8012051432e872b22ea465483d8daea32b017c12b8081089a032436186c70d221a5c391870b232a36948cbc08704de085c10d821d0362) (q (ReplayFast.packedGroup 6 0x2f5a0afcda30013057c8a281f300120a3c15e915d1b950a3e004815f228a07cc6e991a122f6453405f8d89027a03ac0c280db01b2016c90391f30dba05a43de8d410d9248740648dc704ba491a004d14502be07cc06d80d91b92182400441f3827a03ac02d81f30dfa1f4435886db00ca04f40c2805b000604ca0f9c28f027a03ac0c2805b035e06ac0b281f30dae1b743f087bd0d5a1c8c364870d00ca00c40008005006600e42fa8df50a3e351a2fac18501b6033406c80d304a60a0c14480c903e208742fa80ad0c1235426a3c0cd01a635146f790f31be507ce0c2813d1b7a19a40f982bd06460a3c1a580bf00b6351c6c38133020e0acc6aa4dbd851e04f407580bf01b2034c02d90cd0d5a1ac43f087d10dae1c9c6a38d8f04a60a0c10e821f042e36326a3c185021604ca147c1f3057a04f407580bf030a016c8ae8d911c02042c1478dbd232a4332147c0bf1b2201f409e80eb030a016c9068ddb22320964064844b22ee37ea0f9c0bf030a355c1478d8f1b220cf40f9428f830a355c09e80eb00b601f4085920723e61b5c36e816502d21f843de81f30d5a1b2438690cd051e0cf46a350cd80b643326a3cd4722ce36f28dec0db01b218226ddd1850e4d057e1968dbb02bd465635687e10dae04ca8a9c0d901a606c40dc91d6a28b02fc0ce50f3885e02ba6ddc0bf057a0c8c0ce4da181d601ae02d806a82bf0cb409e80eb017e061402d815f03e6362403e92070dae1b743f087bd0d5a1b246d080c91b7636dc866c03700c936ee07580cd01a6016c0328031006635048b380ad1b9208f48d24da1a342374a0f9c0bf030a033406c8d5703e60a5c6c741f3830a355c0f9813d01d6016c90386d70fc21ab49168d45006601926abc13d01d6094c880430f9bce48346e2428f830a036c06c8dbb0372096406481f7226e15b43068df682bf057c33680bf02fe07ce02d813d030a0a3c90386d70fc21ab436e87bd0e1a04f4075818501b6036402d910100ca094c12c8261000a00dc6dd81f3243a15b43068de6851f04f407580bf030a0364880825304b2363c90e8d8c82bf02fc0b2813d030a016c32e8d8900fa042c90386db0fa21ba40a891810992374a05fc18501b60364069865d033602fc8ec830f02be48546e68da3248a49246e391c304360874014802d02c2100c0b28dcf01020a3c1988dc9246a48743de8d410d7e0252147c13d248a48540d591f30dfe484c3de8d590d7e46ec04a8d4082bf036c06c9211051e355c866815e9aaf197403f80812329057e908819b030a016c0af8ddd1b4a03ac6d08d570191368690880db01b2098c3048de69aaf47649088da5027a489a0afd1d903360614069805b0cba43cc0af91f1027a36ac6d692311aae096c019810f0192058436181650fc21ae404a8227056636820afd0f3061e47640cd818500b6057c00191bd0262096c8a2415fa1e60c3c8ec819b030a0364069805b0cba057c0b08029020a04c436e87bd0d92032412d825d03fa161c70850f381c643ca0afc06102be454c0cd815f247e061402d9227019148fe12d82511bd9057e0cd818501b6036402d815f21e6489c064825b04ba18247085227861e47640c2805b244e1b1a918cd3d2376355a879c1430136036c06c80eb01de36c469e90f5247e36ba0afc1652422050c04d819b030a016c33686690116038c0c19231043a081411380c90d861f8437c815f21e60acc1a3523181c60c3c8ec818500b6025435e92278fa21b6c09a428fa4220c3c8ec819b030a033406c80d300b619747068db31bc603ac09e807f04b648c406486c30d8e1f843e886b90df21b6c9138131065a0cc40828003020e37d40b08d67051e05948dd821d012a353a918c65d1b710c3e8ec80bf0336061432e82bd061e374c7068db32422378c03f825b2462370c8938db99b72492e83d8e169b73036c06c844d2472389235dc5bd1c2d0c3e8ec80bf0336061406d80d901a6016c32e8db9242a37346d1813d234249149248dc72386086c10e8029005a058420181651b9e020418787e30d7602546a0921d1b920cc412a90dc861f1b1437d80c9061e06aa924c0bf0286026c06d80d922ee373c2de92478c12375a922c033006a35048dd8d58a487016c01c83b700cd468632e91a09b73036c06c8db9219b113c30490cca483098c6f3523f8b7a48ba91ec3310511432632e907b1b7d36e66dc9211057a47640cd818501b60364069805b0cba07ec014802d02c2100c0b28daf1c12377c075813d00fe096c06486c30fc21be418881aa9b73484415e91d90286026c0cd8185010243242de8ddd1b4a098c91891271b7148c606c90bea1930af4918923d0b0e0af406c90c8a47b036c06c82010c1a06fc6e25231810248448ec819b030a036c06c92312473161c30652319c2236d46f3825b224d47e61968296817f47640309231017e454e07591751b4d02fe05f818500b648e412f910123e204f46ab8db3237634f403d91070e1e1e5c8fc510781b2034c86f81ef22a63692880c05b220e1e5c38781ef002600148805231817e061406c80d300b648e412f923d246236cc09e91070f2e1c3c86f81ef22a6378a883c05b0d6a1b7c883523da472097c05f818501b2016c07580e31a7a46ec90e8d571b4a04ec08390df220a04c2918d23904be02fc0c280db01b2016c91887bd0d92) (ReplayFast.packedGroup 6 0x46546d7522780fa0bb46f1808723ce09c4913821b1ba6385c0d8825f247246c470e523980b603bc22286b1246f15b422d860ca463116430451f78992052c03e82ed2462021c8f38271043606c491391b123ed48a607d824ca44f021c138821b005a197422c8402a3ef016c70a8dcf08b603bc223825f0c1a43462b686b0833b11540afc2710c1102fe363918500d1002606c80db017e067407180ef001234ec6cc90f50c1247da004c19d01da03ac0048da702be43946d5415f833a03ac0718d3d01de36c487a8009242236948de8db502be36ca0cec00901b6036432e819d20f648e48fb4db99b06384408582ed02a90a1e6bc8d7b22f60fd20cec009242206748de80d901b643240a2825d050e43946ed419da37a00241438db9033a02fc908912d030a016c06490d121ca051405f8009242244b40c2805b01921b143f18761033a1974914907b244e005408583f51af5489e6d580bf00124844896818500b6032436387d10db6489a914c0092422376a868c6c50fc61d8438a86e7225a061432e90d102a6054400a91b505da384483d83f51c1143460c280cd01a619740b291b521a248a46d6907b02ce05a47048d611a9216f402683f3080a02ba914c65d05da304483d86bb8cfa1aea868cdb51c224344176821d02aa004c10646cd8d9a0322108c67d1c2d06ee27382ed0b7a1324265917b0422084c1f88d110cf20c140dd50cf9afe13246bd50c9a192096c12e92391c2143269088ddd247247626b3d199089a379a22fd1d92451067605f8009242244b40c2805b246236e40ce9237028a097406486c30d8e1f843e886f90db6359c8648d7f08be36ca864c009242248c405f819d246e051412e8db9225a061432e84c920f636bc6bd813d221d359e05f8009242244b46dc818500b648c40ce9237028a097406486c50fc61c5432e81650292359c0a48165017e0024908912d050e36e40c2805b2462067491b814504ba032436287e30e2a1974264907b1b5e059c0b48d631a96459c867821d219148de00480db01b248e26dcc0db01b21974304923b1b71359e6d9907b02ce05a470b8d671a9e16f4867821d0421432e32e90caa46b1974706907b09923822918d1990992378a917c5ed182548a66ee825d1c21117e09e81ab08be481a913d2131aed432605f8009242244b41068211036a37142de90c8a34346846f35225894212e290ac13b0265484e02d813d026506f606680d9052506ee0de81bb0bbe412a8fbc009242202fc8f8c09b2356367a1fac5bd07e9476612d9240a3af0af40fd51c9a1ca3802686d1850ee90a1e00480db01b20a1c6868ded2472002a686c28701b6036468691370c1237da686c00924220a1c6ec825b017e363c1768d0d225a061406d80d900b6197406486c50fc61b9c38a876120f637c48bd92391bee16f4608821304220fc433c84c30996004c0de81bb0bbe053c182904aa2f7096c1768015002e05541f682128e8319f46fa428781b6036430482871b6a0024143800b242236b43a08da50b7a47da8a1c37f0ad11d0604d8da505da2ab2143c0092422036c06c80d30cba19a4335860900160d2414391430e820cc47088ddd0c26383c8bd802d037e100c1238e090b7a29fa8bdc00901b244762c081fc8e83002406d80d90c12002c3348349050e450c9089145017e19ac8e4917b1b3e379c8a68247037e002490880bf243e367c0c280d900b607ec15e831b1b061d0409e810b0fa244728bdc0bf00124844896818500b645ea8e4c0bf00124844896818500b638448bdc5f721b9450e06d80d90c1209fc8bd91431c2145ee13f8a9d04fe036c06c8609017e00249089143243d0a1e334800901b60364304800b06924844143917b17c2314410391b59bce37748d0c67d1bc5465609e91f2a2f7484419891391bb90a1e004921101b60364304800b228a19a41a480bf030a016c8bd912d050e2f8462885fd243e38428bdc3311c2245ec22691c8a2f702fc0049211225a061402d90daa2bb04f490351538d8603228a6c33105da2caa8a2d23f04aa377288cd12d1b1a06e435851078cba112c8a3510385da3032879d07b1c1143a6874826104c63732874cdd704be38426f7c03703a936063568dee9a1319f46ee416b80fa113c0c2865d02be19f46e691531a1e382426485bd1822083c1f983f505ce0bbc33b816a82bf19740af8dac8beb16f4608415f9b5e0bb42de84c91821002600480bf030a0364069805b1ad635c46bf807d02be48942fa8d73043600b48de8d8304c2342435880ed01c648a46ba4d0981b615b42b78d8107960eba358d0e903e117d600480db01b246d40048d7104b235fc912815f017e35ac03e8d09030a016c32e91771af613242de8c110cee0b9c1778d6d01d6032436287e30dce1c543b0820f07e60fd40b5c5df002a0d4c1aa904b02d605420afc0d901a606c40dc821b1ae50026004815f0bea1ac405f8d848beb17d40048dac9bf716f46ee45f5801236cc0af80bf1b0a17d405f8d8500fa061406d80d91b560cf46d380ed245e369c2279197232636926f7c3af076201a26dec12909491f3e3f487cf0c6517d60af800901b6036419182bd0bea09849174d558e1e1e5c36f81369a8f440c86f4a85861a2a12358c2c104be17d6085818500b604dc36e87bd0e1a441a147c311246d07ce32e8b9d062e)))) (q (q (ReplayFast.packedGroup 6 0xc3e12c90de8423197418782110886486c83d91c684230c3c7068211061e382c0808d0f1b9a051c03e800900b619740c99263243643a470880c90d8a1f8c37387150ec241ec7048dfb01be09946ee81b90b7a0fd4608820f07e600541a9835505de0b9c33b85df02a213cc8254dfb8cba021c6fd890ea4c7084418786bb88a6382a187c30f0cba1aec91d8e25089a492a35dc44324350c3e931921b24ba0844931921b21d2051c32e907b061e49a417686bb182149a6004867d1c3a378c0809254861f064403e805b01921b143f187610e2a1b9c0a3865d1c420c3c865810105da06e48bd83ef1176054c10684050126059410e80b31aa1498e108845b08a6498670e867d1c41497e3f18760a4ab021c13280dea1a302241ff4211828e01f402d865d24be496c1088e0d1b9a064c83d8e09243643a470880c90d861b143f087e30d5a1d84932834d002e49541d890d1075d496e32e8447088a492a108d25f243643a492e865d20f601f40c8805b01921b143f18761028e496c93092630422064403e81470d8a1f8c3738db8a4c30ec403e819100b6032436387d10e161b143f186e7028e0d3400a8017075e49840aa525b8cba41ec36287e30ec2051c03e925b24d2084488152698cba41ec931c6c50fc61d840a3807d24c60c3a933c05b01921b0c3f086ad00d20014358525f828e01f402d865d01ae0374221925f1c1a343c0c9907b08b638248748e1101921b0c36287e10fc61ae437387150ec249940038015002e0d4c1aa815502a20bfc9338ddd05de16f410783f30cee177c204904aa4cf053410b8d49043a103404c526587ea0fbc6ee840d029a3522108c3f50421498e33e8e171bc60fbc0a6840d1a9d497e02d845b088601f40c890e90192384c92f925ca4c315b418b81f6a4bf110c15f867d1afd384e36287e30e2a1b9c0c8807d21960c3c8bd8e12a4bb374c33e8dd69c271b143f187610dce064422180d101ae051c03e90cb061e0fbc1768405080e10340a98e131aa2059402880aea4b71b0c3f086ad24ab016c92a510388ba19a4336852b028e19747128db5061e147c8815259a33e384292bc14b155d49560038068a4a71974928c0890805308658b85fb163508be1178c20a43b36bc8ca8d7aa393095c1308dc8a35b0b042de8b909c47099c06f4e019b4a053469e4def9a9a05346f04dc3876a11aa6c0c2670c111ece02d90d0857f064403e82be8e03034406e82928d971ecc3f487f70cfd15ce04386c30fc21c0410b821b043a06c40e08def1b6d0c3e36387d10e16379c04391e71bae0c1c874805b061e06cc0f782c11b0515c613a860887cf0b04880432f84aa097c6e442bf82160b048bf41478cba41ec6c0814701d636ca117c5f318450536132921c828f05346c08e251c2e11340a38e0d0376378c2de822f1ba64724005422f829a360471281bb1bc601f40a1822f1bea464c8d68aac845f00241348e01064d06ee03e800900b6021c8f3826f1ba6086c195826103620af40f7870f0f2e1b2c06481871b65051e0a68d811c4a113403e805b0322098c06486c50fc61b9c38a8761028e48446f185bd05da06ec1098013029d051e0a68d811c4a113403e819100b6098c06486c50fc61c546e981471bc616f417681b90425051e6c08dd3029a3894226807d0322016c13180c90986132c0a38df5045e18543098e1d1c460afc06780dd078e1214202844d01921b143f187610bda17cc1f880170d610afe004845323ed08be043826301921b1c3e8870b0d861f843918d110512436c197821d043206c40e086b103de370c2b98571057e08bc8254147810e1b143f186930d861f8435c8d8100fa016c132921d042e086c6a7821d036200cc6df809507ce051c00c524f81a20a5a924c089249149361ac80f908814926228810101bd360632e907b1b0138460a28e10a16f1b6c004832b057a42dc6b94dbf806602626c0c4c9029a48ec0c9807d1c3636046df8ddf249238241398269239e4932924c4c9029a491a6dfcd81029a13249244d81829a132470d8d811bbe097491d819300fa016c6df80c9239f03ac6d74dbf829a13240c9800900b61b1c3e886db248e382419582bd1b7d36060a684c91c3648ec0c9807d249e473c6c0524f81da038c6f8921d1a9549366e791931be1492670d826f0cfa38226dfd0cf22ba36ba6c0c05b010e479c10d8dcf005a06c40e082611b7e032401b86c30d621f842b68d80a48f19f470d51cf81ae05342648e1b2476064c03e800900b6479c10d8dcf0362098406486c70fa21c2c0f782bd0656433c1608e08829b197483d9247029a01f402d8e1724921154926824f04d609d413b82711bea374c7068de301da06e40c8924f07d6473a927c4552473016c91c524da36249269238e1700fa016c70e80ef088a48a406e824f04ea09dc1388dd31c1a378c0dc81912471380619e8e00a48f48a4264819300fa197483d827104ea09ac12780dd00b6377c6f88dcf01da06e4301856d0a261ac205fc0bf019148e68e586b0a453116c30452279a9609248a6c223229947de3358087042e086c06f81c1245105360a58149029a47dc91c8277244e383291ccd7f0012489c706832b064e0af419691951b6547de8fb923904ee48d291cd2312471490610f8400a47347dc264814d029200248678e0904ee0cac19382bd065a) (ReplayFast.packedGroup 6 0x5e22f83250422051c03e805b0cba49b42059211228a032436287e30dce1c543b08d0f1a9a054c7058e1120f638246fd85bd07ea0fcc00a8017080a05441078165043a088c6a480fb0165054e8a2926d00fa197417688bb02aa054c6b280130212042c0b2820d043a088c10f9177050e35a46a88dc500a636026b2c65d182248bc7104d4d881648446ee926d08be08448a281470cd235340f9c28f069207ca6a6d21100fa0af48d48d729a1f0c94936807d00b6117c108840b2422451406486c50fc61c543738db71a9a343c7054d4d84ea0c940a3807d0cba0bb445d815502a6004c0848165041a0874111821f236235946a68dc10ae2014c06880ac9b6f48446f08d0f88aa15c2205c32524da117c0a3807d00b6197468790e901921b0c36286c70fc21f8c3e887230dce1d84385840b1b6e382c6e68e1120f638248a883f50ada0d3c82b8e049b6f051c874865d05da30448bb8db71baa375a6dbd26d00fa051c02d91511bca36e2205c32524da01f402d8d0f21d2032436487bd0f2a1b143f187610d861f843568211028e002432e840b1c161aec6e68ddd20f647dc70480cf1b6e415c7028039069e01a41f783b1080a120c28c85171c1936de06486c50fc61d8431a856d0b121ac41e38dda8817343c92e926d00fa016c68790e901921b0c3f0872308be051c2058db722ba379632e85fb0be64604608440b9a1e051c2058de69b6f021c06486c30fc21c8c86f86b1057a06c41478219043a0a0a6c0c0fb0159352e10c821d21b515ce06e85729a1f49b4108807d08b6343c91f8d4b1b6e36046e64db780fa016c06486c50fc61c54373845b08be051c32e82ed117605540a9801302ca083410e8223043e48e46db4d4b864a49b403e82111a1e48fc22d8d811ba1343e22d8d0f02be3772687cd0f24da116c22f825502be46646e38d4b076201f402d80c90d8a1f8c3b0845b028e182430180cf0f66376e242801721f136de6a091691b6d357e20284849a1f117c1928dd11bc2382c12f808704e2086c10b819103620874898445f864a08440a380090cba37cc6878d5f1bee117c2298d77225e37626bbc26f23ed357e6878307064a08446f985e908aa4962687c2111bb64392192d25b0649342617682c11719117e32e8d5e864b08440a3865d1bca117c00590d3064a185457f43258422379422f800b21a617d403e814300b63724192912b01910c96004805b0d8e1f443858d091bb2021c137821b065606c41924d098cba41ec6f88147225d117e6f28147220635dc9088d0f081637946bb921108be01f402d81472206343c0c880c90d8a1f8c3b087150dce1b0c3f086ad028619746844d77a4da37948749103028e01f402d917b1c22373468786151aee021c2b690db0d6208748e0517b9bca43a403e805b01921b0c3f087232206051c32e917b0c2a304c8c0c30d051145ee6f290e91bae457615f8d829a1f19747088ddd0c2a41ec687513180fa016c06486c70fa21c2c0a390dd03de0af41474d09a196379c90f917b1a12304c23283eea20708446f290e58e8237b26f2cde52193116c8cf4de59bca384e22d85709bcb49b46ed845b00fa37946e6815f04a636046ee4de580fa016c6ed825501921b143f187610dce1b0c3f086ad08b6051c32e86031bca0bb468481551826005400984650f660fbc8c04de588b6180c30482711a9615f41dc8de49bb7084403e8ded0322116c0af85711bb237241978d81837248e26bbc6150ced1d063a08df69a9701f46e391cb24cd343e70485bd19c534260a3807d00b6055400180688cef197467185fb19c117d687491c921a50d5606e80d70436085c0d8821d20ed0bbe8d282591b910b9e1768aa48423051c004865d0422484413382e70886496c304923b05de384470e810101be17f448742efa47617d2173d13105ce08441339211028e01f40a1800900b619b432e82ef064e0cac19682bd06aa18240a28d0904ba032436387d10db619dc080924901be020c487817f0b7a209c6d781691a9534260048de11b4a35cc080813d0216037c8f9808302d2350a1aac07d00b60d546bb825d01921b1c3e886db08a619de02d8db122ba35f2177c2e70422099c9088147001236043048d0f0cee0bbc6844d0f9c16384408092491a1e037a177c65d05dd34266848de69b03116c6bb86bb081719f42054d7788b6114c710435588a63782177c2ed117619f406f81011c410b9e89882e704220024133832b057a439418382ef24220d5493142e785de084417385710cee3832687cdfb1c1119de90885f5828e102e32e8de31c4a41ec17685f51c2d0b9e03e805b05de084413390c901921b143f187612422051c32e840b0cee343c6ee8e1120f60b9c70446778cfa440a205c2ef1b020842204c40d11cd0bbe108826724220024177832b21ca44c415e845b028a0d5603e805b1bb6097406486c70fa21b6c6bb9207027a36aa1a9d1b7035d0bbe93682112422116c22f814700fa016c32e80c90d8a1f8c3b08e131a1e3774708907b1c123834173c5bd24ca30441f9835306aa0bbc17386770812102c8254e138422484422d845f00fa016c06481470cba384c33e8de305da48bc608526d8322064c7064211801218dc108926b84d20c9c1959269867a0b52931c6091c2106ee0dd8de2a27700241348327067a36aa86fd13b0191)) (q (ReplayFast.packedGroup 6 0x54c0af800b1af2364c32e80850012058c0878d610276100c8b886ad0fc21b5c082805b026507d630a846c82bf197483d800b0136057c0fa92111a9a057c0fa92111aca1974042800902c6043c08281530806002c04d91d900b60a3c8658d7b1ac6377c09d807f07ea17f406443f580b6442a147c15f03ea48446b2865d010a00240b1810f020a054c201800b013607cc8ec805b0cd2020422f828f019211341f58d6902760d246da833113250a3e005809b2422117c02d86c70fa21b6c14785bd0ae10a3e36187e10d5a016c6b48035051d07d600b815302be43a4387865d010a00240b1810f08061c4c0af90e902a61c3c31b82d70016026c3d981f507ea11341f5840a83eb470c040865d010a00240b1810f020a100c02d80c90d861b1c3f087d10d5a1b6c6b3872b03ea49146b88d59051f04ec03241f58102016c06486c70fa21c2c36187e10e461ae410e800b01360a1486e85eb051e1ac40fa83e9000a06cc16080991ade08f469c472b80b635d46ae872b1b911ece32e80850012058c08781051b72351a387c00b1b3e35946c78d971b120204226801701da021c005809b00b6032436387d10e1635ac16090df03de17ac0d88d4a8ae348546ad445f9a1e360a0f9cdf11bb216f46fb415f88b615c400b815308b6057c0428009080619740b1810f0c1209c4082832f00b6117c6e38d711ab2373c03f813b02661b743de86c903e6032222fc45b08be180a262ca6f061a29b222fc45b0cba00240a9815f010a100c0b1810f0c1209c4082832f00b615b422f915100fe06e438787b30f2e1b7c0f98d7b058204da0f9c63705ae054c005809b0cd20fac0f9445f9ab6117c6b9415f865e002c6cb8d890016057c6c681b90102363c07680171b36441c91c44bd898a12f482547139b9e35ec6b1845f858204ec880440381d603b46d341bb8cba02140048163021e356c6b981bb1b8d0ffe91f91451bb106ee09d917082a7002c04d865d0e26054c70881bb0b7a43ca0ddc153037609946ee41538e260024336865d0cd6054c22f921104ce0b9c6bb8d6508ba02241ff8403249a388a22fc71321d2054c0048db708be0b9a6a3c05b1b06379c6eb81950582359c6a386dc88bf099400b8db108be36e632e80850012058c08781050016026c02d8081089a16f46e38d5b1ae604ec16081310dba1ef436480c901d636926d8c0170cba02140048163021e041402d8de71c4a359c03f923b0dba1ef43648db1019136de00591d31b3d36c60758db485cf19b432e82e69acb002c8f841538e26359400b81532422476406e8713242235dc32e80d70012058c0148105222a059422191e5057a36c492483251afa378403f917e9b63034406e800b01360a5c1968d811b6216f490e4db19b0646546da4d819ae646546d24d778016026c0048d991b3e49248d541538016359400b80dd01ae1c4c004865d21d235dc0b18029020a043c10d907b02a6114c1924d7788a636626b2c0dd01ae1c4c004865d002e35dc90891d91aca058c014810f03fa48448ec800b002e03bc221809b00b616048d0807f01921b0c3f086ad1b0216f422fc67d08bd3606077805b1b0635a4713803502760ee40334d77802e1c4c87480ef01ba035c004865d1aca058c0148105021e086c83d81538886002c04d805b02a601fc06486c70fa21b6c6b385bd1b9e35ec3958d629acf016c6c18d690e56375a0a9c44301ba035c02d806102a6371c6b980810582032489e918e9acb03bc22180dd01ae002c04d805b0cba367c83d91ab1b2e48340a682170102361c69d821d019200dc2069159013135360ca8d831af6343e2de8d728e570b048c6471384d648a234ac66d0cba19ac0428083011234ec21e84091b2d0d5612f8dc685cf021488a8163021e0b9c06f432581d603bc6d842e781f2060a108c455243506ee00580090cba364c6ee8147810a051a0a9c00b001219746cb8ddf028f452c0b14017832a06646bf400b801603ac0768da7002e002c075913a802f06ec0a3800b01c603bc00b81530cba08446a48e1121ea44bc70442118cba051c17381bb801603b40758da70016038c0758e0082a749847054017802e115490d800b01da002432e814701de054c1738dec802f002c07780e301da051c32e8df31c160b9c6f7400b828e002410880170886031c1aa8695028a002c1fa83251aee06ec6b3469586aa005c221919e8beb0cc45eb457384ea1caa1aac01706aa488c706435586aa0bb40a3865d15490d5600b8211028e0d5491d83f50816113422fc65d2495102e32e86691c220d246da833115710c9600b923b064a38721fad1371bed0d5600b82872332112c6f142878886057a0a9cdf31bb209c48fb40178422051c22f8017050e051400585f502a606ee02d80610cba2a9457e85fb040e16f438941538422005c143800b0bea051422f8325028e01f40a1800900b619740a981bb1aee371c57e85fb0bda466489480c90d2a436a0ddc01704220a1c00585f5028a01f402d83550192064c0dd43558012005c06e832b057a0c9c196845f04220a1c00585f50d8e1f4485b857300b60d520a9cde104de054a143c01704ee0c94004832b08be0a1c12891b1057a01f46be810b031e45fa143c45f064a005c13b91b302a7002419582bd064e0cb402d8de1010e479c873821b1ba208740d8825320ed) (q (ReplayFast.packedGroup 6 0x53c102420d9c163824336866b1a9210f40bf840d02d228f2102c0091a4e033431b806d23b647820afc0492101053e00b80d901a6002431b863508be053c6958dcf1c360b5c6bd82c1040a377c10d802d0812162470c90530ade057c70a42059c360bb45c885ed1725053e22f90e9002e0364069866d0c6e18d416b8205241a053410d817f005a053c25e807d0012197468f8d171a66346c68e8d1300be0b04226803d02d203944fe915b07d227ea0a7c01701b2034c102821b005a085c10e814d241a117c03e818501b618d40a784090b1208261e683ae840b005c31b82d708be0334104820507920b9431b82d7041219b40bf820d05da0fd42de8a0f23b6466a1facdd71b6a35446c182c102d227ca106c65d1bce342c6e38d431ae63694160816913f627cc14789fc840b0824066863507ea0114201858908160bb410286350b1219ac3368dd71b06389c1608b8f041a2e4c21b859507862e1a25ec4090b12414a0ddc4c90cfa06ea22fd1bd002d102e066800921e234821fac66d0cd610f40bf840b05da083422f82c11ba2368c1fa8d4088bf35b46be83f51a71102e6f08da51b8e350c6b9840d02d20b044fc43f582d2103450242ef8cd219b429580090cba41646978d2d1a36147c606420d8cba2e445c683e9171108260048d2105da0bba00bc0170012082468c4017802e00241048d26802f01f41068017010e099410b821d029a48340c8835504120fd2204c0fd003e100e1e7807087eb00240a78d2a86ab0404175c45301bd082600b808704ca082410d414f801234cc2268d1f00be053a104c0fd04110afe004822f9a6619f4697420d802e116c13286088413007c036414f8012347c6968d1d1a26097c01e840d01d2023690c8098802f023493680171b2502368968009045e47c4175808d1a4e382470880fd028b16f40048d270cba48d410483c900e2011c022915723362942046c63705ae0514176808d1b9e35ec70d805f0372042c1608b910bf635540fb408d85da18dc16b81450cba0bbc07e808d029e304422f85bd0582375a0a7c2ed05de03f404684c9219e0b046e9408d85da197444a8899171a2e441f5845f0b7a0fb40858dd703720afc09b86dd0db61ef43e886990e321ba400c820d029e00c4046821d02ca02b46a8432593e60c4450042ef8012347c68b91ad1a650bae11791b485cb0114038428f85d60b9426584c30cf216ec2d9904a845f18dc16b80090cda19ac1358211051e026c6c98d971a3236246b58d9901fa0b0422d80df010608bc34a42e78cf60b8c17484bc851f0a3c22d821104d618dc16b866d0cba19ac17380fd01be020c21e82ef1c1248d470584091a910bbe32e82ed113222ec45f88b7219e0fa41608dce85cf18dc16b80090cba347c68b8d2720b23422147c21104d618dc16b80090cda19743358d211bba377c6e38d7301fa0b0422d80df010622ac452822f887a0fa444f42099c1a36b4336865d0cd214ac705851f19b106ee712866d0cd214ac0dd8e20840b16f411741bb8cba0bb433e8c0d0a3e36d20b1c0091a3603cc696415f8c222f3203bc04b00ed054e02286a2828b051412d82591b9905161aa8ddc817309ac14b400b8a3e145a004c15300160024139832b059e217c89981ba8017197483d81530012197405c808502c600a48a480b902a6057c005814483e71ef436a400b8376002c04d907f0b7a42d20afc153001209dc193832b065a0af432e80850012058c082911502ca06ec0af9195032e36ca0afcd6d031a35fa05cc15f037602e406181530016002402d8d891b1e07cc04390e704de086c10e8327065606c486b41f382a643246b241bba2ee054c005809b001219740dd921104e60c9c195832d057a081419291cf03e6021488a81630806059408282111b0216f40a2420582a606ec004827306560b3c19392110cd20a3c1a5865d05ce02140048163020a44540b28153233a0cac15e8327065a002c04d866d0cd2354c6c0818304ba08241028145130e259c10880ab0a5626144c7914f13110b9e9148d64851f054c0dd800904e60cac16783270cd20a3c1a5865d010a00240b18105005244540b2815304e60cac15e8327065a484402d82e71aa63604068844300fe445c064840b1ad90a3e0a981bb001209cc19582cf001636420ddc1530c6e06ec0f98403240a49a491041f381d6002c6c241bb82a6002432e86370376093c193832b065a0af40f98085222a058c16a81650052041419e821b05de36020f9c1530012093c193800b1b12094c8e88d8e837706ec0a9800b013607cc2fe814483e706ec221919f02a506ee147815307ea09bc0dd807f0102377a0ddc00b0136057c0a9828f07ea09bc13b81f3028a016c06486c30fc21ab40dd85bd2326373a1fac65d010a00240b18105005244540b2815300b60c9c195821b065a0af46a98d8100fe032436186c70fc21f4437c86db035604c46b6428f82be054c183800b1b1e365c6c4828f0886113492c428f8016365c04081530012016c06491970d8e35946c687d104ee1c2c8b6832a82bf054c004863724d5054e32e815f21e6002c0af8d791b261974042800902c6043c6b0813b020a00a40a98403013602041478dcd242237741ff85bd1c2209d42b983f500b60324205c05b0d8e1f4436d91d702610a3e0af8d79051e0fd60c48dac851f) (ReplayFast.packedGroup 6 0x1b963f187548dbb1f8c38146678fe2199a36dc7ef0ccd1b5e3f386668dab1f9433346c98fda199a34fc7eb0ccd18ce3e68632891f1dec24740198d3e006234cc69900311a4e3498018865f03ac02d832e861f017c18746c78216017439446c5810e422a361c08721050fee04483fa816b020c05a40b1810602c21fec08907f9086e043821a842b021c10a4217810e085a10cc0870431136632e84d889b7197426d44d78cba135a057c083015d02b604180ac8167020c059415d810a05720adc08502b50586042816089bb197426e414d87ca053235dc08723f51a8e00491828d2b012482e467b801234ca33bc0091a5d17d60048d2c8b7f002469545bb801234a22dcc0091a4516ce0048d208ae7002468f457180123472265c0091a35130e0048d16897b002468a445f8012344a22ac0091a310ffe0048d2687eb0024698432fa4160192177c7c90e410b9e345904285cb179412342bf84aa03c41988282851f43dc38a422f8d164112108c0cf0c1508362f28436840b08b40ea41bb8f2e1d0a0c8c195220105360a7814d01fa18dc5b682b682c71d143b4414f82d605360058269067a0c9c066829680df1f84372400b801600240c8800b0012058c037814d24220ffc33483490016053c04080091a4645d468b8d1b00ba065419881bb1a2a041c09c8d2f089644320ddc0091a42348c683865d0cd646ec6898249044647545a28b2b0b7216fc1738d2e829b002c004814d0323053c6934163829e34aa0a6c00b0c6e0b5c334806f069205340a7c19102c619b403686a3019a053a0c8c10f23b642c20a6c0091a3e348c68b8d1b05820cc45434145820e04e4098406f8016053403780fd028a002a037c06f0012384c117416b80123492037c00b00de0536004814d1a4d058e02380850cda19748ef414f83064452037c00b00de053607e8145810a19b432e806d21e2007402391dc8193017402f8d7080df02140048d1f1a56346c68b825f03160b04117808100be002413582111a5a058c22280c90d8e1f44385806f03ee06c40dc821b1a4101be1359236801701bc00592111c2647c2037c00b24220024335814500de349c7048ded1bba384c70885bd029a03fc0a78071008e01240229157048e34fc8cd89ee829f00241e48d26829b01bc704800b242237747098e110b7a36b40048d2702a60832037c669028a0d240059211001205346958df11b5e377c1fa833105da01ba0a6c00b028a19a41a4814d02d6053c0dd82ed040a064213cc1bf03d106ee07f8669069248446ec8de71b4a0cc41e482e51b4a342c336865d02fe0a3c6a1414f801605143348349242205ac0a781bb05da37d46d9833105dd0816336865d0cd6011c02291570096466c21f8a09141e0fa4502419181fe01b20b5ce13001505369088204828b002c9088009029a349c7048ddd01fa384c0a28e10829b002c0a6816b057d05360059211042205340b5c15f01fa099c908866b052643c41254017843e1312005c0170016364c33483491b120cbc6c78d8501e2365c040818b00be366c88380c90d861f843918331001234640b5923d032247c46cf808704f2184c6ce419180be1154304860304e215b488c416b9b3636140048d191b2e026c336865d0cd219ac6cc852b0a3e30f41f48c2f02a610f2005c191002e38240058e111c1200246938e0d099237ec22f816b04f238446f686350b12383c309867684f303fc33583e120c201c400f8045049a08620b5c0091a4e382470684c908be03fc22e8e111bf636b40c3807d1bda03c46e6805f04a6471c06486c50fc61d8438a86e71bba09e40b586bb01bd117e7068e111b5a37b4336865d0cd2382c295851f0c2a336a005c00b1b99102e138860c833b0124038400b9b5a061c03e8e0d0896002c0ce8ded01e2017c12980c90d8e1f443858ddd08aa37b4129805f2399002e6d6818700fa37b4078805f04a6383422580c90d921ef43ca84c90016382a204c0c90c2a1b0c3f0872305110bbe32e8bd717be13242de8e248323064417792471c2d0bbe00b81910e82005c0c882ef02a60afa177c669069219b40bf82ef1b6a19f46d942ef8cba0cc4177867d1a22353c147c169143228041478a1e85df19747128d51099205a450c419185de09c40438217043a005c197819100fa10246e78df11b5e017c19880f1050e4372204c01705de09c48c5866b010e09c410b821b0382093400f821d050e19a41a4832f032201f420486a30012347c68d917500be0cc486e4409801219b432e86691a46369c6fa80f70992037c22a852b1be6147c61e830d18190bbe00b82ef1bbe0bb40048d2b1be219a41a48daf06620fd4037c0f7008a19745eb80091a56385c286806f17b10fd66ef8df10cd6489a1eac6c901910bbe3348017069208140a9866d0cd609240bf82ef05da0f541fa84c91b6645346a743f58cba2f5c5998331044634f21eac65d1b4e35146fa816909922822177c65d1bb2350c6d28de302d20cc42648a18840b002432e8d211a46346c82c82ed0be901be256806e829f19a4336852b0cba37646d28de31bc20cc4264851f187905360048d2105da0bba00bc01701a603640c2814f1b26365c6c4808100be097c8de91f11b3e48340a68217043611346c38d3b043a007c01e8205011a03946c2420580123464208840d1b2a0f546cc414f802e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ad277dcefb1ec1435e2eb86da8d530b2484b86a90fbd434e0a4896705e5433e2e988aaa197122421e50c98112021426d50b78066019c904876e8d4f1a9c24b50b581aa032c1494d7d9afa1a7a6d2cda50929194e31e86529df73bec0b78ea4a163059c0b48e7ea11b09b40e381fca11743fc098508384ce42ea83fc051016141e65768ad906d22b2283bc5d3040e1b548be82f0839b07340e7863aa0e701fc12883329a1f0d5c687506187fa494482ec4f909b14166040844b0ebd415612f819922a9412e0d981d49c4f066c0ad4e258c921a02710c453090932162ce859919091c4e2ea87129c3b164c2cb858f18fd386e2cc85511c33411c3284e1786020cda2a7c5310a9d385620684071d01384e180827f20a1383630d8e0b8d4a1f6a704c5bd0fc13816019840d012d380626483ee9bf7161c1004df78eba1b6a6fac08704de037a6f9c27303f537c6083810b1ce137be08990ae9bdb01748864de780ae00ba6f2c53b0c750a3e1288283051e48026f1c5690bc2178c05a4de184a206d410f820e9bbf037406881fd003e01c26dfc4571b7d37760cd826f06411ff63aa87fd0f1a1d042f685c10c4e19fa6edc4a7095a0e626ecc243053303e405842918532033c1484dd7840e17b47f145138a2617f433f4dd5862e40d481c86829ba7141c05581829ba309a41954dcfa06e19fa503ca0706062f52389c52f0a9515de2bb87130f453736291875d0ff9372634486749b8f13f46ad4dc5821e056a6e1c5ed0d01366e17d8d9a9b8303ec2434dbf86ba0eba6dcc5491b6f1d843da4db59b4a126a1cfcd8508310e5e1cb8021073d36ce36486a50c3d36c607d80b09b5f01442148dad86b20e626d3c6390ad136963a286da9b471a1c33a4d9f8a1a13842914d5d8b9e35726cec4d50f4a152431684949b1b17346c64d9b861a0bd26ccc1e30571365e1c784a49b2b174c36a87150b89364e36487410b8d36461c785689b1f16643284d8d8bda17126c4c7810e71361e34583469b0b1c543b54d838f3a14826c0c539005d134628684d09aff1d143ee90969afb1e0424b4d7b8c86425a6bcc26f064d35de34284970c52425a6bac4671ae7175c20b4127824e12926b8c5390a6e00ba6b1c4ed1ac535be38a86d49adb125c08b81829aaf138c6ab4d6ba3d60cda6b4c129057108ce13f82329acf070410a4d5d810201fc6ae4d658d0a1ed26b1c07d00f60c0c0d281728f171e2c6b0c685212d357629885c69ab71a2c33a4d59853a0c5c17c4d57891a134a6aac26f2389354e040844d0ebd3546283908d01be353e041817e9a9b13e426d4d4b80a202ba6a4d0d124a20d648314145807601740728d47028a21f435c4d4782de025218dc25506620c6a6a2c03901da0edc0344d418a02060a69fc045015d34f62f2843e9a77044c0ad43db81fa012c1ed4d398662062c1974d33832a0b040984d3189ea135a697c1e9054a0ada696c0e9007e105404c47e1843e06d43f04d2b852603742424d2987be01d2693c1010525349601b80689a47160c31d4d218a0a19d214ac2690529347e1af863a8e0f1c1c0f84d1d84d20cf46884d1b86b60e6268cc453075d345e1a086748e8f1d1c1094d158e0e07ba689c2a30569344608082969a1f0f041d74d0b888e1d7a684c0f9052d341e019806497b30c5c1094bd780660ed420a80672412025a5e6c87d22352e4e00d806c8fdb09640dc807f00be45548c887ec972309ac1494b8f84ba45525c6c5030ce92e261348296968b04b408882b496670d6c1ce49fd806605a419747f18fe2046a4fdc415012d27e63d386bc9313114c2414987819e03341934967a2fa1b5244ac02d0735217e0e181e88feb094c2b7861320f207c23f8c87d0d9d182e13b860a8fdf04cc88f81508fdb07bc15e83208fd7116c82a47e9809201b23f3c7510ccd1f9613b87e388b6037a3f0c25122e6083a3ecc5d50dad1f46058850702f91f3613b83268f930d5c1e0839c8f7f1dc423547bda0d6153a3dbc32d06411ece35e86d302351ec68c2806a8f5f0d5c1ce47ad8cce1ea63a8833686b70d6c31d46c780ca43fc36347a78e0a07523d0c13d0d8d1e7e32c85ae811b01ec04646b180be1ac23ccc05f21bd1e5e0c491268f2b0d74839478f81de370a3c1c255247905160c481448ef7062490947798312355a3b7c07b1b7d1db612c91648ed3002482c406980b601a2032c05b00c9019e02d80668a9b18fc2a6454f8c7e153a0f7c05f03dd026603d8098813b01ec04e420f80fe083a0a8c07d02a1055603e8154812b01ec04a43f181020fc20fbc05f03ed07c602f81f0826f017409b413380ba04ca09ac05d026904c602e813087df02041f743f381020fca04bc07b012d126e320849a8933190424c44978c82125a109c07f0425125632084948aa318fc2a845498c7e15222a5c63f0a951cc63ec87308ec31f643d346d78fd21b5a38fc7e90e3d1bc63f486f08e0b1f4438246d38fa21b4a3afc7e122a51d4e3f0875e8ea31d4c3a8473f8ea61cfa37bc7530ded1d763d0879e8eab1e843c747458f421e0a3a1c7a10edd1bd63d086f48e831f243db472b8f921eba394c7c90ed91c863e4875c8e331f243d446338fea18ca38ac7f50f611c4e3fa87ac891f1d14247470f8e8a1e62385c7450ef11c0e3cb87be8dff1ef43ca46e78f7a1bfa349c7e30d25) (ReplayFast.packedGroup 6 0xdac6ce48f5860a23d2400c535100123de2b2856300ae36b247ac5df012623ce3648729083523b62ea85ed0a6236e42e048e7854e048c15c44cd89c2143426648af8bda153c29887a30e2a1702455c5eb0a661702454c5e501560922452c37b071a00ba450c3111c2d21ee02880b490f33ac404748718b561c1a41acfb71f7e16f47e347c58ec21f12413c59310b92076421880301aa034c195886901ae035441f831710c618242f68ffc8e0f1a2432d408f811e210a349c70700d10a7e31e84ed1ac1023e14f84af107e023c06b80d501a6021c449892d0656182443d892a853f023c14f8803107e0a74349881d221624544498083010a209c7968834904f23cc041808501260524751481d923e24ac885891509c2224c2e982070a06442c48a82fd010602144b381491dee20d2349c08f053e224c48f883f0d26240a400c5a30ac51a4e49585f189d2190443c45b58aca18e415a44fd9232143448743ed88ca186214fc689224d08a60c389fc812337dc291408f9006022427e85b5104e08a440e88a910e2023c69888a4811f228427890cf05fa18f40a4848d0daa424c38a8d57099e112c0a488a109e2433c40082fd010601e40438085115e22ac10383ed1d3e3cbc4b3808f0122065c31782a1053e170c34985f1242d21c688588a50292021c0428f6d040e22aa114d11f100613f42da882711ce442c43888ed0452371c48342298c7a03540418087004a02142738149053a0bf47b68ea31e6208a4333873f05e60b040fd8f6891db19bc89348e985260d2a473c4fd0b6a200c413887101aa034c47388e906560c5c06b80d5010e24043048dd690f30a7443c48e9840e174c14e82fd0106008c00d808709e2259c761816d025a3c52473c8fd09fa16d4401882710e20bf427886470c7a24a46b0489f85fa222e31e88ec910b40dc340487b862e375a43cc31720ed209e7b28ef10112021c413850709f623a44838919040e0fa47ea482f8e8a1252413cef111ee22a43238083010a060408b90c9104d20ae2778d60904f183c48345b589fa16d4415887922160bf431e8f65104e138481987d50dae174c417487990f221ec26f84e909c2432447a48818a0e10f243dc51905fa035c06a80d3010602140bd8d51022e227c2ef8d77222921e6415887181ae035406980870656182441983171bae20ba415c2fd0c7a433c40e8f65114213a436d874509d2020c042817f02f613ec08b910d114916d62da84fc90331b5c405c7d521f916d627682fd0c7a16d436b87d5206a20fa2dac5d310c513f6401887109fa21ec405881909e20bfc14e86470b6916de7818ef902d239f22dac63d0112021c84b87d50dae239c43c882b0f9e222c2da85b71fa920ae0448085091a3534440480b8c8e3bc444284e9212e1f5426a8d8e89fb200c88588811056141427e88190292202a415d10b110220ac40c8149094e202e40c880b010a22140d18f5e9057020c0428ef690070b7c4368803108620ac41d4d8f810602140bf817b09f6045c886888091cf1744445482b907e3eb443480d5004a07ec19e8eb11ece191c31e882b0b96179440b82ff1c7a441c88588e70dae21643ea8d8e91cf13cc27388e69057191c04180870496074c15990970faa1e9471e882b0baa3d844174eb18106021c2f190e89c7b3ac477d82ed1c793eb60418087049209142e585e310d2074c4318859107e14c42cc864720913d9e88182b3010602140bd48039006210a7b2c083010a3cb62828ef782520602778c083010a4462767cefd02d239d25c9c0cb17253a8631e83172079200e06a821d01960a4c4014e8d8cce1bdc0ba4e3d810602147468efa9007200c33880d501a643d26b0cd610d3d238e113821f1d9d200e16f886d11c644a44018e3d102e3ac40a491072216215271ec2072192437a401c0cb00360214401820722363a847b382b300da204c417891903463cb4778813b1c79200e06a821d0196020c04380851d3e3cbc4018f65045a0a4c7b54803810e02147ae82b31d623bdc09c88029d43020c0428227043e3a8275cceb904463eb2896c5310a9544ae1038eb0a2531a2c10e912781aa034c065829321eb0cac1a44eb1810e43d4758816902da3c02758d0f50106021c73c81671d61447e06a80d301120cac005511b843a42d286fd0df105d238e041808511c64466280817e91c7035406b80d3010a238c6a8889e9aef13a46bb48e385fa18f42ef88e3222f1a7c3428d7a9aef18f436d869f0e8a35da88ac63d114223b68f1903291c7020c04284df09de13ac0c0812911ed227e17e863d0106021444f88e920661a14476869f09be13a40c0812911c523b62e988eca21b123424b510b8112021427b84daa20f008c00d812c9ecf020c04380851d363d941118f66a207020c043808504963ba6339817e9d1b440c1608ee91e5a05bc7465103810602147ad8ef502de3a726c5c6c90d4a18624b3c087010a0bdc6c58966a1f3174c10382f70b8643de3a0873a8f8f1f1c36450f58106021c0428e9f1eba05bc77b50f38e82170a878c24901aa43c27b0c5311ec143c60658296a1d3078c1254d6f9ade170a872c7f30d0141de17e9076a1bf052448750b18c720ae2494d0b11252176444550b18b9a174c4484f618a963c162cc88689df7020c0428eb59d6a3bea354c6470d513ad68588f0502da)) (q (ReplayFast.packedGroup 6 0x282948c36d06d6316a947c4e309d23362946c48d19514a2e1b68d9c8e8b1d143d5528989de1b228dfc52f0c8a46fa6c0c56b0aca0e4c6c05287a06648826d2c1a91bed32a63208da49487173c5214c918a6617ec2e04b5d96ba17742ed8b5e96bb2de42ef8ca89487174c2e88b5c9473024c36d8743083128d651c8c91146a13ac5214c9189da13cc6484a3989de13a42788a38a50b013c0575283834a1eb2940c311066d49fe13d8246a4fb03ec05747458e8a126a93dc3610a7d49e622883fca4ef022c126527586ba115c1fe52738bf638923d4c7a90ffd49c629885cf24df41ac2a54d8f8a62173c6c7526d88a212228e8c0cf01a247424d9c1a5034226ca935c149145949a62cc859d146149969288451088147ee8fd8a1c928706944a1526183424982093c5030722049a931c3091ad549861888d6aa4bb00a4015821b01ba494292dc0d901b6474292cc0ff00e149062ea9240a49b050c0bf524b88f6037a923c45d21d1488632583110d0135b628387d509aa35b28eec45904e247426c9cd930c4618942e38d4d09a5364e36a8d93212647728e8c21b005a49423c5c64523a222aa266c6430f1613323fcc593247648843fc49678b26259a400c385100149162f98593211149062cc8818a29f16848a7523fa1da48f63e18618a47719242f9867e999b33442f98ccc999f17b42fd8cce899b123426652398bf6422291bc1190c1d35fe6bf849a8d571aac84b45c98a6617ec2e44dcf8bda16646e75235870a15a2917c5ed21110e1e1c38440a4531d043fd86809ad735ac81a52278726488e0f28568a4431a1487e521f8be6389290ec1a51bed486e2ea8666a42f14c49094db79b6e152a90ac5cd19f9386e1b58e1aa427190c824520b84ca0a5a903c7d50ca147ee0d18994a3ef35946c651498c7e45228f9c59b123d47c60d28170a3cf03d486d51e38bda3a828a4c5cf0a62364a67dcd050baa33ea6d6c5011b5923d627988f49bab192c6ea45778b1a15da382c0f10e093ae63249148915f173c45748e391c63ae287cc2fd21f1415602f9054a383173c8e05151807a4542365c5ed0d95247e2e7891ea09700dc8254c858b1e32124fdc0e913f547860808e209a8f00ec6a344d189c213425ebc0e917ad1e0e0788782a3b707248ed51a9888a46a28afc03b22bd43a628390e88a9f173c2a748ab8b9a22aa389c58d0e2537ee13a8dfa880703f4201476f81c61dba8a3c07d0cba02048a351df8cba0584015911301b649440cd800aa34b15ec8d251dd8c5a134a46fc27b0691236625b84b511be0db446c51db859a07fa8ecc1bf03fd47562ea8548a3a7038c04b920900d147466b29096a39f04f41f351cd8c3e382c87e51cba1fe019a8e4c13f006a34e28e3c0fb01650afe10f82be9e2b06e478a4a07940e0bec17f8a16946f138c51b51c5a00e40342de8fd8a3830db42a74cab995647042eb85d5195147066558cf90bb632c2655c5cd0ba2173c6554a3789e213bc51b51b58b3646d267bc59b0b2a167c67b4c838be617b464151bb95ae164c56851b7959e46d62cf8b129c3b0db41b58ac6990f16342cd8599190d31ee6408e1d18f546ce0d9825f03dd34fe07b8d3ea36307040f451ad81d2112404651ab8a7a00ba6e7c6431b9d46a61a7840707dd1b162be8f608c0b071c36246038c06037430245778a5e1c4c2f98576a34b18d4856826703f907660d981ef03b2468636e8708a3370144056519981fa3f528cbc5db0a91464e2ed9048a2db141c0c1470582de45b20ebc6bd0e0a075a8c7c4e3091a12526fbcdf70a4946360c480f11bd9462e900871b20e5460e15e8ddca3030cf4194517b80f6020475f517389921fba294c41d0909149e29485270ce945c60cb8132a2db08b404a516984fe0c0419d5165832a0f9a8afc16f01ca025a8aec4b922b7140c252515784a6455a8acd0fd1c1618628abc2591ca5454e1608778a2a308b404c514f8a6a158a370c5170e1e1b82350c6a108dd45360d981eea297081c81551498be615d28a2c5f30622389289ec0ed04a644ee3af8ded0d5a000c032513783721ac2898c25922bd44be35590fc8e4b1b743925129a48216ca886c4e32219373e3288dcf0fa5449e1599114a23714c42e7854aa23314d42b251158b6216bc29a856887cf097c1f3510f90fa04c26cbc5031b2d440e321867ea1d317940558440a1530c348544dbd8a0a36f2871c18f221d0b7616e8706a1bf178c33a50cf85be1c1a71bc1391c6d3bae867813d027e3baa867cf0302763cca81ec1f7220a04da819c3350ea21ffa776c13d027e3bb27fec5e303c6369c15a4d838bc615aa481c9031b053f561f180748637062c18d4fad84a61ac271ec1b304c207c2022c0451c793db602590e28eaf1d5c3b14f67a0da0eba7b0c45b075d084606882109e6342b40fd4f2f831e042c09b433380ba065c1994f2d86c218ea78ac25903ed3bee0bc8dc49df3065409b4ef789f20fdc26b47ef831e042c0b381390fdd38f607b80709b8f06a46dccd6b21f91d2e3c0874a9b5b05fc6a0810f215d363e36487410b8135363a0878c93fb07f401280de8f0f1e1c0b949678c8a1942496c04700e5247e1b589158a621522487c5010a55241e6df84d68ffb19bc1a446cb8b9a14343fe862d0c521b2c2e047fd8a1a17343fe84cc92071754274859b11fb) (q (ReplayFast.packedGroup 6 0x1c129c8c1392721056627d8158a62f02ac98b52ff8b9e4bfa96dc5cf25b54e56345890ea44f179491349158b9e24526c8c5e11b2145460739150a3c30f1c8f04d4781ca351a9c9c4f509b14d9627d9364a677178c99d5135a0f6002a21dc05d226910e621d867308714e460c49354a71f0ed401c8066a71b1c343598065000a07c2871c07d21c520be31f882ea7170a3414580dea713139434f508780aa421c0964047808e01c29c3c05507314e160e98550a617164c9854cb3a70a34142eb8cb2a70b17342e88cb4a7070934125828b04354e06286909ca6ff014402a817a9a9f02146a7537d861a40ca9bdc083011210fa9bccdbf1a3210da9bbc30906694dd629b83810ac54a36271928ca6e718e41694975861a25d28fac39523e94dc6039816aa6df35e40cd817ea67714e40ee85649fa3079c99d4ca7830605fc0908ca69dd70a8c6f24e37840e366a719ceeb1c8238dc71944018b72100422f4fa987021292653c085005d32666538cc509d63262653c4e909de329a471c8e31fa23b141168fa8a6b302249ac536d8cba2e8a590c311061a2c829b5c5b9001644a68948570a6d32a842778aa2a6cf2d0c2748b46985713a42758c2a82b304840ac8180a6cb056426c51ff8cea47fc0bf5363840e0bc29b0c04b00e54b5606692d4a62b0a9c98a511181b2444214ac9870529439e18090328803439c20082230b6527ee01f89faa6bf070410c535d833642ba9adc17f030602149a8810f233a0154005935986b200ba9abd05b0a6e0d642b45355820e04ca9a9c26f043544a68739128a6a300b4014865d215e442406d9253a4a6002a263c7370f9e131c179534f930e02c29a6c27303f94d2e31e8818a6930bec1868336a68f0bec8dc5345854618ea9a1c2fd23714d061fc8436a67f13ec98984d907fa0564836533d82ae136299dd04f26664cea5d1d3310c752e565ca8ba2a677048415b5339861a2e1a997c35726652a169978a85150d4cde2b286390a6e14e415c9335824200ba999c2a5054e00ba8fac38123e94cc615482ab005d4cbe188831715394cb613a81fca077190c81d513d80be44f28fac12926552e8e5f1831717451a0e18682fb0d0647d417a532b91ce0ae4152802ea6530c2417d8d6aa64f04a415d5325855618ea991c2bb05720a8c170532183c6093298fc0ab11014c765ea831717352e56188830d17294c6e2808da2a633044431d53178a0e34f298ad0af02f546ee8dd8ad4a62713ec26b53118cb24002987c30d243d36ce2328db2a61b11946b94db38bae36ca985c5d70ca520ae31e882aa61314046ad53078c863862267c48d09c6133a982c20326070f942e35301819e033419452ff8a62170297ec5911a054bee2ce859915a9237e91792af060e237a97cc63f248141061b69040a3db47b4237523d8f4a48f297bc5e70ce9133e26786d4a5eb0b8415a52f385be0d1a978c66506221ea491052ef86221fcc90f504186d6317a23ec58d0bd6088223ac47d08ea037a6a6cd4d20814bb629985c2a5d70e9c25c52e98c7646ae29d91aaa5cf4a7c01752e586fa1292971c05707364b8601681e8a25b17b489646ab8c861aaa938c25501ea43728e0c4e915d122162e78884a3170db43a291c0a25b166411042258ea61ae2110c5dd0c7e088436b86d524e21f0c38a861b043e4b6a110c2210f861e94876912d044a4b6a823c2512315385e07a861504ae436a442c651208e44b23f3c3010fce385a3e0c8850f812dee16d8b7aa5bf0c4419a5287862217b494352dd87aa1bfc28b516d824a029c8b64dcd8566060a6dbcdcd0d052dee09482b6845718a423f42218a62186c110822b1b6e4b6a5bccb790b9a174c2e78b7aa45348a496dc5310b8541ae8358914a5b313a42708cbaa49713a42708cb6920711a448150f38d9214c48794b5d88e6492a521ca4316b94b5e31f92708e971d2c24d503ba076425a96ac0db090536963208da4a1670f9485952d384fe2ae2957c5ed255d4b461f28363086d1f1e13f87c6a59f0b6c85344cfa126133a966c12503ce0ae284dc36708c6426c8c752cb8bda4882964c27f0c354b1e1c68566994b13bc65252c594f209fc55d52c38cde0d2a4b3d2ad1c16259a960c5350acd4afe00f802d07314af629a863a899b0fa42664cdd89d2138c66e52bb89d2138c61e52b987ee10da865c0830112032c06b90caa56f138465e419184be0b0409d80ed03214ad629985eb0b85358631e8d60a4cb499421f46d184ca085208ec11d0da206b2959c35907f92e0e2f6910296c30fa43654b5f96be17442e985cd16c12d8e5c185d10ba62d8a5c1cb830bbe32ca819d0330d014ac629c85351ecd4abe70690fca55b17cc2c986189003178440052ab8286134a954c5ed0b824a9e3138680996313a42708cb896bf2d7c65885df17014a9627684eb147933e61ac905a96bf175c2ec8b5e96f333e42ec85d516f133e667c85dd17014a8e02680aca54313b42708a5082e3068c0b851f189da47c294fc53d0c754a76026929b81f202b26d2c3011b49286e27089d2943328642708a1aa5330d8c252529780aa0e6a94acc4b09da288a88bc63d222d427e84f83369943328427584ed14754a4e27989d4994332842798a56a1df015c02984a4992317ec64890ef1c4938662e78e19122920be2ee86d68f5720bc3d540a18a0e) (ReplayFast.packedGroup 6 0x1a4c4854ff19ce6063474346938002003c3494f59810211149334f398cfa3a1a794c5e322290f061e086c4813f027c0c14f25837e344a705c2b5214e014c09645b79c1616da591c30d15452c865908b23062e2caa749c0eb230d10962128d169d1f3a3c113821f1d253a3e74782231e713c2e27d933c9e0b141c21b4dd79c2a3c926bbcd771e5210447424d77882a101c741497780420eba4bac0e3216d247620389130b7a1dcc92f83f09227101c9e2490b84c2499a480c18f11f341d409948db8606375a44cc97512ed21b6443886c912313a427689d0910f221c0d481a31395221e55d81a113a921b64ac894f034a24ba421c1fd05ad20ee07f804690670c4499c481786060bec50146dba3fa2a7a27ec0fd00e908c636d889909fa020c011801b010a162c40b886d0462244c2cf859311b6242c88c92c11dd20e24096481791323ac440b88428db7210c36d88991d62205e041808502f6205c41d912b10c51b6e44c84fd0106009c00d8025022e1b6c44388331d62329c09489291122140448082fd1aee2472443c6db0976226427e80830046006c042858b0b263c140968ee91d6224a411891190ad623e4443836305fa4a32118c8991d62074c1184f058252205a36dc117113213f431e80230036059427382ff029204b475889290db61bd40ba88bb1e0a024c4274f059d6220ea45dc5e111753bce2468119092d365681a9091205522ee281838f26f522de45d88b707d222fa147c0f5051d215633388278ea24d22118c4fd0c7a21544318869108620ec10388270b3e0bf44258801109e0fa411884e50c26365244cc8591e0a13f2436d10b0106009c011801b004a04b427d8ca689fb21b401380230036009427e84b11ecd13f62c588991fe2196c779889901a63c2c041808502f63d6488f808909ba3ba406a8087055e0acc19084fc9fe319c46a7489989563c2c44c8f5985460b6c72482d291333c2c00d8023025a2262785c58b219d13f6125863b0b0613f244cc0d501a60c840418085108e205c44c8eb49dfb089c1118f0a9de712bc4364d8f8c7e363a767c5e52099384e2ec8e129d5f3e3409e8f4891330c3444c4ead9d9e3bca0b6cead1eb205b477e44fd8196035414b8847108620ec27e88689c93035406983269c5f1784865838526f538b60b68eae9c5738b47248e2b043e38ba724c223044e39226ebc4ed243913f6186808704fe375c27e8ff09ca739d42a38e8091330c4444c4e4789420e72716ce2d1c8e08b47294d818bc23602a0fcdbf1a3210f2a0ec5e10ac5506e2e884f30dad23b6220843d06c60f944764a19943213b42738c3ca447178c1ca9222a833092c950c0f9015d33669508a5909ce3362a0bc5cd1ac1505618284ed0dad504e1b68914a8231754329448f820e45c200cc48f0031503e12981f0a81b10bc6a5538f81de4e3a835c5cf20d5102607a8408a81716241d385b0a4ff0bec184902b066a080c93f540985f641429ccc27b2731501e6ce9206912b007c44a540586020cd2a01c5e303c64462a00c5e30ac91c9607687249c8719ac123936a8e4b03c407a8e4283ab03b412881b5006e087c141872503a936ee6dd90cca2071434881475782de00ec07280950bbe457a08ec107031204721b9c34f07e21d5c1b953ff809e36c29fed25306b2002a9f9c317053a0bc2751c5ed0b85382e9f98e0b1d454fee38486dd03a94fe62f0856aa7ef043c26c53f58a0a12929f9c16f1d453a760b781671d394fc60718068a14309c410d47f38b9a42843a085c12552188c3f950a18ff61b2431086808cff40ac18490a08457143481b9093045619fa9f7c64109e21b5a77acef51ced3bfe01080709deb3bd40b48efe9d473acc0b38ea29c1705b47af458f8b1e2c4c58f858d1631187e705861e8b1f163c58885931619163e2c78599162d075e01e822d03ae45429f6d0ad03f94fae013839aa7d300cc04a53e7806600f472553e5821604ca10ac1cd042915fe0e3857f03f94ace20e92b2a7c707343614dbb9b760a0a9f0c0cf09094f7e3458348a7bb477c22a53db8066019a5a9c5d90baa2d4a9ecc0cd01b61212959c45125654f5600e93d4a7af0a741794e9f80fe01f474f440984ae1022147c1b5043e0a3a9eac02b07350d4e0c4835302614f4e1288288a7a305a401e8096a0cb012c8324d2981fe34a29e7c5350b4215929e6c1c704da07ea13cc27927970a8c16c8053056d1e7e1eb879e8597017402f82caa79318648d492fea78f13c46b053c5888a11b29e1c119093549be31f86530c4e49ba9e0c129214d4a0618192809d4317cc2c98ea0a77f17b491e911a96f70a8c5bd5271888e066493853bd863e0d0a0f5c30703d60b429dac19906324ed28b5d21f22d61c4a9ddc2d9214d4ee617f86d6903318f417f84f310314ede16c8d12a76b03d422390dca73314c438c87412732152a84ac65d212948fe91f85c0a767015c9ac4dc188463702879c63f21e54ec65688ad30bd62b529d7c5d715c54eb62e685d115c907d607a81f4817f016c05f53ab810e020c122883aa753160468753a789ee13629d2c0ed00d14e8e3598066a74313ac36b518981d606ac8c480669c17382c328539f827604e4722539d8c720b52353c6a70ca14e6e14e8309058d4e6696d81d30406091a9cbc1cd043547c618191f08aef19242bb47058076)))) (q (q (ReplayFast.packedGroup 6 0x3c5218dce6f1eb20414015802300d634dc06f8355284603847428e291ce604f40c48131087641d403e80010d6639c4033811307620ee48388e8882ab01fc7378f59020a008c014806b032a055473d831b1cee099c0dd94231c5239cc09e83eb087617f68d391cb1d150fae133802923ad0c6e73782c10372055473d819500fe01747ac810505d61c5c8aa82130bfa3a2c2018e2903ff39cc09e91008377116c79c415582aa39c408980291a6e0fac73b923303fe39bc0828ef90dbe06ec18d43eb9cde0414160830f0e1a41d477c42eba27e04da0aace6f032a04141758155097649240828e6f032a0bac0aa8f5900fe12ec3008e77058206e48bf8f2f07d61d1a18dc31b1ce5180603f8f591cde065402e81430dd20f5483a90730e0600a46fd8e8b288615b42c0907b1d123a0c30985bd0c01510e73781951eb20414014917f03ff0af40ff4dfb84ea161ca2146e980521ba46fd926785560452374ce8b089a4922175ce6f032a01fc02e8f590dd21bac89f83d524ce39dca2282eaa88f3514744544584ea50c2175ce6f020a00a403594430b0e3a2c2248e8505d639cc3bd8e28a887080415e8f2ea4cf1ba48c881b9058207ba358c6b11c51492683d8e82a467161431d42eb804603fc1754f599eb2093c01481fb1eb248cc745826328a548ce7ac824f0052472e2c381fc9eb339dc12c8e79049e00a410d47118ade09840f887110e163d628d9c1891ce5469e224844d1d0a4924741425b832a461402e80bf04b639e4356800d0ebe097c73b8587211946960ca813d1dfe4694356887d2465469605f8d3700ce0ee474491a50c753bfe0ca805d017e00040018037026239d489f90830b0e3a2c6f8c44904c6455237fce7f031639ca201c45b00d609aca11801b0462100c744467f84a603c40c481b303e21c3486a86ff1d0e111c199851f01023a0c83d85178976145a0f6c26b234d01be07f807480d707b403583b100de3a1405f94451cee036c1da83b91d023a24687856d0afa3a1c7458e6f289250ac13081f721c639fc0cd8e7080d701bc742942d00d607b671483cd1be101ae739806f1d0a02fca228e7700d601f4000800d1ce2066c7378e7f027a472c699406b80de3a1405f806b288a39dc0c2867f24cd02fe0798e7280d715b40358e29079a036c0668eff075d01ae2b6818501b601ac8d983af1b7e0d5c7418e81010200e405f406ba88a39dc12f81ed1cfe50ac0359442a36715b4a228e77030a036c06c83cb1d121a4c3038e8a80df01bc71483df00de38a46f8c0cd00e901be8d98e7f033639cc7378df100de0f4e83a877a80df01bc74491b31cfe3a1ca158e6f033637c473980eb07a65124738807d288a39dc02f81850d66433473a944707a95126227844b1d1651247415447a88a39dc06c825904a6511a1e9c3b107a63a0401c91cb22e146ce8d98e6ea8930d7436251b3a89e511473b82c1030a04d436f90d5288a39dc160818501b20f9c8d9830f01da39d4a23ce791cf608dc693406f80de1ac60758e728cff097c73f942b289201ae87f806a80df50ac1e2945b1d060204a228e771d0e51640c2806f248643340328e811cea001482b856d0d623eb412c944680df0204a228e7700be061406d80cd0d5a1acc8c2887d00de4164373905504b2094c73f819b288639cc7378e71091237c4264851902aa06bc17d867ea8b70f14a2d469384c21a4aa2dd4451cee036469b8dbf0ada516c7408039076e01a4356912522624e5c73c545b81b60334294545981b60334743844b1d0651641d883b70a523a02a2cc0bb1d0e5164356844b1d060d74034803100720f14740841d1bb64b52a2cd125018e511473b94590ada44c40f88e790362036410d5459a8b23a1a8e7d1cf1ce551662258e8328af0f146df544b8772512aa24c18503365124737543d84ae50f2a2ac0ed2199510e0cd8e73288639baa22d44501b207240fe85851cfa34dc166863aa8a7461c73f54519c52513e09e8e72a89b03bca25c447017d51266f88132a88f39ec9068e78a85750ac739544581b207240fd54438f4239c2a20d3cd00fe39e2a1fc237052550f630982888fcb08c406f8df504e609a473c8e771cf601fc0dc87e501da3fc47d64f5984c2110c22984571d0e3a1474183b901de3d6428884708f2f097474582511cf6161c3cb543ba79a39e2829c3c91dfe414aa1cc67d1cfd50de1e48e84a07b0ec41db83af06ae3a023f2c2310ade1f947454f399e723a2a0fbc19500ba0b04007915522fe464400981f6801f0034007903ca86b01fc0dc8faca86707dc8828f2ea8634244745479781fa38a40808e851ce61e5c73b80cf03fa03f471481011d0a39cc3cb93391ced50be15e832d26011e5e03f82590f2e50b62238e86a85704f473747b784a2087c3db8dbaa8530f147425427802607c2a12c3cf0b02377c1d7542381fa037aa10c16502b5096e03f825b22a9379e1ad8de68aff093c128825304ae39e473b857f1d154f1601b928ca67b0cf473e41c9837e072415c53399a6e42b2946c0ef00d1487607a861708e10a1610f8284a17f42fc73a5187859e39f289bc07f226d377673c8ddd1ce144ae3c18e72921703c40c6890aa16f03c47395091889e3a1a485c6130ade242c03f800f1cf21fd4137821d042d242e129805f0d62436c0d881b9043a1b0c73c46938ade) (ReplayFast.packedGroup 6 0xa5c1348f391cfd0b36133858113f9067603b8e8908a60f1c69b820911f23a2c03592551cf209743a391e1080a02e40dc829304d2067473f8421085a3a0c740844d0b7a0d3c1f887630ece464438d8bd91e2908262428747091217946ad41ef859a39ca0cecd371a2e39f205cc56d00ee3a240ce81ef1b7e02e474291e120ae114c14887471a7902e60ce920b00ee3a240ce80b91d1615b40f78dbf1d06003c7148e7903e23a0468780dd052d07c62de845d089a00e41da8d7706e615042d5419d8ada01dc744819d17220a4c74580dd04ca39e46878e8103de16ac1d78dbf069a3a0c0f88e8523c21d1c2f0843e83e311340078e29017e0ed4641891c83df01dc175419d80ee3a241e5828b0ada01ac0ce81ef08b63a2a0f7ce87267a50e20cec0df004e0eba03bc19d0ada08240ce823100d615bc03b8e8a833b06747458231001e01ac0f88e7703de495406f8e790d6209a403f91311cfe464484890551d0d07c60f8823100d60eb471141f183e2082673b82671bf507c60ce8e8b001e01ac0f792551cf21ac489891250d5a003c714903d001e38a403480391d020d5c1df83ae83df08c40078e2900d603741aa8e850c221c440dc8e79241a06cc73a419d846201ac03bc26b0fc5003e03b8e8b03e2003c73b93392659003e0078e8900ee3a2c2018e7b033a03fc7428617039239d473982090eee1a743c18e7f0eea464485b825303660a24a1781ee841307c40078e8900ee3a2c2018e7b033a03fc7428617216e116c2bf82088bfb00bc2bfc35706ba3a0474183b3122507c60f88e7900ee3a2c2018e7b001e3a242c38e770ada067407f8e85046239cc0028d371cde39f42bf867f1ce915fe02481c1005e0ab468f41f180ee3a2c2018e7b001e3a242c38e7704a615b40ce80ff1d0a185c85b913123221c9c1428e75039301242fe419d80ee3a2c2018e7b08b6003c74482311ce601ac06f824f04ea09c413b8e771cf239fc0dc81c90ada07c48c88727057e1e0c73a8617286e06720e4ce7300ee3a2c13b8e7f031609c473c807f080639ec0078e8904ea39dc02f824f216e072474286170f061c8ca16875e80ef003c74480770ade39dc2b6857f019e37ea2bfc00f1d1201dc2b6856f1cee0f341f0c0711bbe25da0e4c0ff20a50556132943e80ef05540078e8908a63a1430881c91cf62c5c22b8e8308a63a14068800f1d120e9434a80771ca610e470a92c115bd07260aa84571d0602047398e87031a114c742851f001e3a2430880bf0886034412b8b1710ca0e9435080771c2905560078e89046201ac1f08e7702aa39ec07e8e2282ab0f8473b81c91ce6055473f818b066234a47428449001e3a243098e8510ce219420443e19d0e50e4227800f1d1208c4739806b121639ec1349422801f003c74583cf0d8a0084039400f87c23a1422491991cf615fc05f8e731cde06241e78e7d1df239dc387807f010201f473c8e831ce236fc2b6800f03ee39fc15e8d548e1f3a1c1f08e85017e1124737805d233239ec2bf8e7303121b3438783cf0c2a147c35084051e5e3a0c28bc51720f93cbe1f08e8526c2385277ccd370b0250948ed8d1e87c30f840374e099cf6185c85b845b08ae3a2c74181fd037e071c73a8e091cf137ee69b93ec9aa74ce488e42cd9cfa0af416782cd1cde469473f48f99d1239f41ee86590afa16ba1e0c35707811d1e24284ff091102ee13380ba8e0742bc73846e980d61ad434e86ad00b608c406f8e2304ea09cc73d8e8b1cfe42dc6a9831528791b7e0c690588d270f1c744823100d62d7493a41ed820207b2300c27504ee39dc8a98e7e840301fc9088e7882ab09cc05dd18703f5001673791b31cde00140aa8e771cfa0b0473f80bb040215b415e8f5900d61a4c30091811cf5180673786011c5208042b68f59020a42dc739813d11f24e32349c26904de39ec73c90b7226d055605d8201000a0af4737805d0052161c2c091e5279a07ec7458e891cf639e41398613216e39fc0ca815520e60c2434e93d28c030f3400e80728177007405d8e290bfb0f3403940bb9cde513c05d80c5040215b47378f59020a04cc83a938d1cee0fae2c39430863739fc6fa8e78840300ac10083af28523a1c05f802b04020ebc7378197088e0c6c1e68e28863700ac10083af076239bc7ac8105285604cc6f6907500024e8a100c005057a39bc7ac8105003a00a406e80d10886115c229845b04023a1c7418e851d1639dc0cb8081017e37b418d807128a10c6e1d883cd1c521a4c175c3cb1d1100167378f59020a0014221845708a63a1c7418e85032e020405f917e800b0074002831b1d0a0bac92c8e2885d70bac73d802b000a0ebc73781051d0e065c09b9075289e42dc2b68e6f1eb234dc9c68e772466161c0898e8b1ce2113c87142eb86363a14011806b05d604040f6943086373a1c05f802b000a0ebc2b68e6f1eb2041469b8197088e45fc03e800f1ce239dc0899232800b0c6c83a86b3079a38a40028e7707d639ec1df83cb288e3a021f5c02900d60bac13385fc800b0f34714831b20ea1acc36f90d507623d641f580051cf602ec175400587623d64002806887d74e94002c00503dd0c6e73791b31cde041409883cd28a10bae737805d1eb20414015831b04ce09a41328e771cfe39e40ca807f05d6455405f8e85078a0ebc2b68ef9220a)) (q (ReplayFast.packedGroup 6 0xc12a8e7f04a239e412b8e8b04a639dc8c3903e800702e400780c500d2040c0978e831ce639bc0678e29017a39dc00186ad10fa44943498dbf0ada509c3bd412f88963a1a001ce73017a39dc737800f1c5204f4062806902060384032813100063a0482b856d07a64e3205ec0bd00d2033c85f8e6f001e38a409e80c51cf602f403480e1019e01ac86686b50d3a04bc73c82bf0f6e39fa097c6b50d3a031473d80bd00d20384814903f0b023a2c7448613287a1e0c19693011cfd031605c8069020250b474240bd81720314737806901c2003c71482bd017a07fc73b40bd857a0314737806901c2003c71480bd1cea39cc09e90cd0d5a21f409a40bd80d2033c0df83eb03f902e6737800f1c52513c73791b3017239dc1008e6f00d203840078e2900b643640018037087639d415e814a817339bc0078e29289e39bc03480e1001e38a402d8d35025e39ec05c832d017a1ab435986b50dce1a7473982830512062474981af0bb21d7c276830500fa3a3205ec06901c2003c71480651fe200040aa40b9817239bc05e91b302ab04bc73d8e6f001e44f471440bd9cde01a4070800f1c5201fc03e80bd1cf239c48c19100825f02e4737806901c2003c7148e730312440473e82bd067a04bc03f807d1bb904be73780691ce60624070800f1c52016c89d40b99cde01a4070800f1c5239fc0ca8e73027a02e41f38e76817302e40078e29025e00dc73a814b837e01a406781fa825f39bc73f8195001e38a402d806901c204bc0ce4131801e38a401c806901c2003c714942b00c904be05c8e6f1cfe04bc73b82c1107904bea2080b99cde39fc0ca806901c2003c7148005057a02e473b812f00fe02040068e791d06071c0a58e81276639d4739813d026243fc866414b825e003400082bd1cde065403480e1001e38a40a58e7b02023a1473983b5027a422c033414b825e01f4738800d057a39bc0078e29000a01ac739833128424652097c2bd1cde065403480e1001e38a402d875f22aa1be489f812f1cde0654034800f1c5200140358e85020239cc73d87a1066239c4a108e92825f003c034845d0206003c0f78e28817339bc73f819500d2038400791cf1c5101de11b829080d33fc40978e79010e01ac0348df501be39fc1388f3880d3003c714805b00ee42dc0348e7704a6115c7418e8720b21c8c05c8e8508b63a2c30a8289065a04bc73c806b037635e473f412f81723a14097807700d239dc129800f1c5242dc02d806b00fe06e489b907322aa15b438d9185017e3a041ab814b1b7e3d841d78e831d1603742de840904260cb418687ed1cfd052e0078e2901723a148c280bf077e3a0205fc039076a4a3205cc12f00ee01a473b8253001e38a485b805b00d6114c05c88f90462037c1388e7900fe02fc8aa9137230a15b46a290571d0102fe05c845300d623e411880df04ee1bfa05cc453001e38a403b80691cee42dc03580bf0dfe37d473c814b0ada415c740803902aa1d8c8c2919100ca02e41874155878a114c0a5856d075e0d340aa8e831d1601ac05f86ff1bea39e42de812f1abe0fc20a5c1551d063a2c229806b078a02fc37f8df51cf216f40348e77037204bc03b8253000a44c4384916124be084c242840507e612ec0a58702817f0554741808108a604bc03b80691cee094c85b806b03e244dc05f831a83e301dc0348e7704a642dc0aa8e830102003c714805b025e15b482b8e8100720676a1590d8817f04bc03b80691cee094c85b80bf0f310556a2b856d00d201dc0aa8e7f025e39dc12990b703ee39ba0aac453025e003c714807700d239dc85b806b1bea1f9473c8e89078e36fc2b68ff1286904be7378077001e38a403590911d163a1c223844b1d0a3a0c3b286011ce502e60978e6e80d301a405c8e8502aa09b473c82751d1603740078e29033a4ea42c08e811b7e07c4741419d80d2055413a8e8b00ee02e47428615001e38a474483b915a901a60aa82751d1601dc05c8e850c2a11241368e7900fe09cc73f824f01aa42dc0078e29076201a473a81bf07963a24743800f1c52016c002819928961d7c01887710bf902e60aa8077033a09d474580b90c260f1c74440b984e639fc0078e29078e0ef47448e811a8a1ad434e912a80d301fc02d8037043e06d403486ad0d6a1a5c34e8de1240202e4141830b0bde1d7a0cec15504da39e413a8e8b00ee42dc0078e29033a3a2430982851cea1f8405c85bd0e4e3a0c8c292b31a8a3a02142c07702aa09d4745819d1d12184c0078e29000a06fc14293b31d020edc56a4285837e01dc0078e2902aa093c06e80d5000a3a0c3748d451d02015c1ab802e833b34dc2c08d1906be18ec8ed8e7c82ab0554742806b08a6037c01382311d1216041e38d1882ab01dc13d806b1aa63a2411880df1c12003c7148e89077201dc30b83a515a902e6128828480ef39ec03b8e89017239dc1338d52817f0b0473740b9833a3a1405f8e7b017201ac166925502aa110c22b845b1cea3a1c7418e8b010238f413090d506650b360ce8e85017e39ec05c80771d1201ac73c807f04b244c48c890d505d60b3406f84431d0e0cce1998e6e859b39e4044885d059a3a0a175ce7900fe02fc0078e2900b609ac1348e8b1cfe1bfc6f842cd8afa3a2c2de886282ab055473d419d9cf601ac03b8e8908a60b3473b819d11f2) (q (ReplayFast.packedGroup 6 0x33c0c48f1b020e429c15b8d3b1eee059c87d832d06620c847fc4e83822613e46f893329bff0ddc6804065806a03ac09f80648c0b041c073803b1bfe046c36786d310fa1af404a82231fae18149f18fc11a663fe2740c07f04a2455273fc101091139f6277836d0e8a0f1a3d4c7a9243d39ee31c85889cf310f48cd84369a0714346814e778c7e17549dc463184060bd223fc63f20d50bce39b878905e618c423f485d8baa217239ac3090e69394e72987d49ceb006c9f54db98b4644626b5c30d1b711fbe66885d1192d0236074808c8d5311a446d450b86120a7481a8d6b0d521f543ef8139031a041c9c887370ea244fc81593d7066a1bf403f825102ce1fbc078918d0a1606b2739c1fd211a099c12247c980ae157c3e44e6f8622427a192ce6f064939c603e84c908964b72737c30d062e27d2683c0e31a0d3966226917e811b1034222808c9ca713548864e4789da4a0a71ec115235538a614b82449c4f03ac8b24e2383524d2270ec1a52691386e783939f1e692f3e64a85cd192d2f2e5e585cf179d313e62785cf18a126d64da89bd0b9e2702623cf191f1a04e47a449b58baa17344dd49439286311c52c81a113691aae18686aa9c2f18dc9cb4e158b32167c5f682ff1459383637484da8227044c0b04e09862e4272700c5d9259123e62ed88f89bf7138c7794df5835227f2267c595099d37c61fc84d69bc317347514ddf81ca4f420fac44903e9342e0148d0a9bbb0ee49e24dc18bca42526dac50325c9100689184009b4f038c9ed4d7d80664fc26bac4511b81359e27b84d690770f7c41d4d5f80f63a7a6a9c0fb28193536322930a9a8b173c9144d378892385a69ac5cd2551342e00e933e9a0b13bc8c54d0389d2426a680c4f9268133de32e863a99eb13ac6ba4cdd8a6e4ac2662c2a9253d1b863709354990f014c8514c85831e4f92641c22327d131ee028835908520e6a294c4510a512f660cd8df484e309c46b34a39a3d215424a1c943034606a450f49439286265a514c4eb06da501a4fed34923d635ea215c42b1a2d25de0e090a0828304640a045a58b4a1c1a1f8c5d707e107460fc81d0920713a4481491d8f4a14b42a449139c1a1942485c1a1269123e6277928a8d4f04643534899860a176434f4863853a434a42ec3030d3d209e2e692ae8fdb1fb468185fb1a091fb62f685f31a011f967578e588fc713e42f083f906fe10fa3f0c1b3045a00f49fd47d18c7e190463147c58a7a086a3e0c1e326451ede2ea85ed247a24523d0c7c10c31096e2f9825a8f37015472346ff8dfe3a3c748427385a60b5413993ec8f2f09a414980cd1ba11e0e7c18f3f027a3932194c19b06511dee16d8d128eef0fa46a685c08ecf0a743e74765861a445c6bd86ab0fbe147441347278bf64bb2317c62f26051c8e0c481ac865f04f40c4832e8e371a249794711870a4fe2387c70913ca0bec4f1470986020bf450047038c8236d2374c4d702c11b0e36186e915bd1bfe0458e8f1e6e08b47a246ed803e00a409646eb805200b495f8d8107391ba683c86c306ce2b3a363c125024246aa361ce1d20f11ad622084f924a210e2358c5ed25b51a762258e008d2f081c0fd46958b8643dc1784693854619fe77592e68c2735c40f181f08c03078c995415d821e05722feceb708223e7a2f7c04d24f9164602680ae8aff078c109c6730426369c15c456fa666494c31d422b89c21434115879b0a45153e2a7858d0b2a2b3a2a7cad10b362c32267c591162100160028cf7099e16742cb8cf4899f33dc67e854119ee4bf222dc5d51c3510ee014801d03d10126024807288130bfc6b044039ae2159a1f8c4670c310fae2e790f287cf4ccc15c43d3a162159a1e3c36d232d0e461c8915a874b14d42d192c686e719c42204355a7964eda199c1e10637049415c430f85460b4a185c1a11b710bb631484f11af90bae7fd8fd905da3de2166d3b7130d0afe13f9404851313c4514407780ee3b4475d821f1d950a1623c9062850714dc68f83570cd615a213ac07b04a2088c86d426d8bca121212dc5d50b1a14bc30c87c50a9108de12c913684270e041ca84a32655080615381211b3107fe18285df147107ee2e692b483e3178c2b441ef86c60f9498b41c7840e0a7418b82fd05e106ee9a1819d828613620cac363270905560e9854e82a31f440bd414b860220ba098c1e102560ae2097c02f06fa4fd2081ccdd256e3312063c0fb0159031632084ce817b179498f40bb888e06643af40b9885233e204fc89906220c5c4c04007888e03a420684c902a21bb437581630d7e0fbc003809680ef01dc7e982271f5d01de11682231f5501ae338818280d3108c6d8802124f1003e0798d0a800b31ec6428c871919000e00282bd00ee39dc737800300d2003c8d78e750f2e50ea002c005001f02e473d400580ee39dc0018e6f00d202f473f80051cf21e5c73a81bf0175001605e8e7f00ee39dc737800f1c5239cc09e806901c2001403581c7013e39c436380371cea08dc36140bd80d2040474280771cee39bc0078e291ce604f400180c7018603841318eff1d160194356825b221d027e71386c3215e13ec04f40779cfa39bc0078e291ce604f403480e100ee39d486686af0dba000c12f8e7f04a639ec19e8291043a412a03bc00304be39fc1298e7b067a096403b8e788173) (ReplayFast.packedGroup 6 0x1eaa592c1650cba2e5c5d28b251ec21a2c7a18bae944f31fc5d68317245e31f22a1cbed17ce2e1c3238bf10cca43f47eb87d517ca1e942a18a2717de44b47a18b2c944f198c431c68b11be2fba2a1cbd1098f48bc5f742898a860a245d98bf314660c5c17f886285133a3c629854305121f445a9864718c20a7432990fd062e1f5439b93d7144e175463384c718dd31865f6941117e1314e2a18c5318b33ddc70a82ff1461314e2a18ba918a6315618b82ff211228c42f68a2e98a7150c5d486470ca21f5426a8be714062fa46fd898297532e1c17f89f68a873a3c3e88ba90a8631a46408c8d17662fcc638864b0baa0a7424684e30daa18cc2988c8a8a872ea42a144c7898e44ba5a9cbb1175a315462c45438fa23c9c323865116a6314c18b86470ca21f5439b87d127ae150c6338c611baa12fc9204543853a191c32887d3206e1f446ea84c718de370c63644c78ca21f5426a918f09c6131c2a1934a98a72f9c5f88f4517d12d4e3ea878909aa318c63584e3091a44348c7934b18a6045c1b1818116a53c9e3e88bb1175a31549204ba9975232345d98bf318e20c5c17e8b59200a3c9c3fb50058c963cd66e18c8a9e4f31a42468c810cca198c26a87891b3a44341b18f27022e06025d4d0fd0faa1f4c81b8f35200a2ea418b878909aa19943318be717e22fa46ce88f9091a44341b18be5022e0604596912d17dd401687e87d3206e3cd43ea8ba90c8e4014565864721fa1f4c81b902118ce40a66e18c64a0431f4487e87d50c8e0bf426a86650cc63674246910d06c61d9c08b85310d861f543c48b550303141c0c0500597e23ebe6e18bee97531e2426a86650cc62e9c5c38ba9174a367417e848d221a141c1b18b25022e060279acc7f17da2eb432183171b8631f2513d26b18d50a261448f35144d218e3e88c69190232345d98bf318e228cc14485d510c531662ea934a98ab2e9c2718ba898a71a143ea87d118b21b5c62a8c612712314a5d2cba7176218a45d24b539f5e2d4c63f4f3589e2139c6304bd190662e5c419831717a1315e0e682189457347c8384a2589da194a3c3c78709a5284e50984f309da315a509ca2b09d6289240bc81714262f4262dcff10b9a31f262ccf3518b631627ffc18300a2376276bced71da73ffc20684071da53ffe7ff84151da93b5e76b9005082240027bbcf7717e53fae0cd8feb121e10cc7745013833605f2805c6ed05713fe60199188816703e40594f43922a446c1b181d31e850cee18181a106753fc62e785d51911315627184ef18a9284e17d82ff1425316e2ed85cf18b53fae9ec890e9adb111c23547ab815613e43ea8d6d0f4a3674316836309ae152c87483f703a639fc12646298b3219941b68fd70c4e18a43d591d49fc317946e44a2989de0db451486270c521eac8cb4fd791f2481a7e9c363248e14920c0c0ab262e06041f292aa9f5f17742e78b548513138c1444d89829237ec6c493d69f570a6c15a4f7797da16645f84f61964a3b3c4fb4f598bca02ac1254f4b8d4a17549cc861a9e932ec42cc8bb29e8b138c9204f43a1d24c5c75b810124d93ce632386529e6f045c853480b91f2202a79ac5d70bb631fa797d1c70a553c9e634904119013c6e0d2899c9e3309fc5384f07a14a1492782c125266907e60fc85888b6b078c2f185b49dff17549f74ef98bc20b9a779c5db27113bae345834a9da3175c8e64ecb867e19d275dc2ff27dd369627b84a4898313a46d240198982006275bc0ab0bca0932514c5db14513abe0c681ac8c3f117430f4ead8b9a17ac30c4ea789ce4ee2751c52f0b1a15221c1c38322b534be02b8d2e9d3f09bc70b4e9b8bd61d5e3ab861887db175c1f645bda02e404c2de8fe09d2714e40df856482db05b47564e919f3e3df40b38f2682db05b40b781671d353a3e74792fb236e2c42747cb1f236a2b5a226c449089e11348104e8d873a0e642f091189d1701ec0408ea69a77147c69d47f38bda1fca2fec5fd1f413a2631f864119953a1e71e863a9d0b17941424e8386220c0c3d64913963e2a0c13f8ac488e3112430a8470843f19443ea90ed1226087c2e14dfd886a352a6aac4eb252516060dc8259041d0f8622c83fc879f0f3ca128581005a0f8406781fc9a77111407986df0f7d34ce0cd8d3a8feb033406d84888eaf104c20385c08e1340d481c92208d9f06340cb8f348c0b017402f8f4286431b0c80140b19dfa000a04acf1b1e963e4c09c80b1214e0aec15b80951dae020c0278321015e3a0c7bb8167125d02560c48139020e37f401d816f01ca046c87d86cf0da60cb435e86fd012a025c3ab81ad043a1c24275860520a102c678d8165214e0aec15b8f93054e3d2c09c80b11dae34e401d80e50d9e3fe2058c15305763e4c85381651e36397401a813f01d602c47fc8f4b0d9f062c083811b21f61b3c198887d1fd634cc8d78fc081630adc15382bb1a7202c43fa4d3982f6060c27d935c8feb429c19140b1864234e47f590a721823f0415b82a7009e020c7c9834b01e219bc338868902fa35549ae819b1fae0cac0dc82772666402c058821d03c61fd480485b1074616a2058c04f1a5e02c41bf83f91e0934e611f90ea86433c6c06780cd01f203dc7f58f931cba00d409f832102ca429c69c832b1ff10c867a58f931e3603dc72e813f006a03e47f580e1019a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22969af85b3114a167c5388ad3040e2a7a452d13915011ad6577859315e5155e56c84f313a1133627789ce87a3178c99041159462165c254811485a708c42c5856707a608ae29b8bd0837f0a8c16a41159462045418381be822b045415182d683fb0c0417e8a9c837f40ec61085ed0b262c5208aca310b2e260c1188be9037e07f49a680dd022a156445293fd264904566298a3123b6260c5f481bf03fa0374067934d05a630942cb864f0462078c0f382d905661a341d09253209e15bc08a855702861ad493a83d1262613342c98b09158625846108aff035208aa1e8cb5f07a11ad635a904d0159133658a8ae115f62c142668aee98a728c45f481bf269a0c3a5f4ca31184a165c4c182310b161c4468991db17d20e341bd82d918a6178c99d8e73266e07f462ac0cf1a95314e2c585970e2208c45af91170e1e0ae499b8f050cd642b25f7c1fd04ce091a5f4cd131462476c4c1858b0b2e309411885670ad60e8429c85cb0bc60b6415c8f0507a31c3c88b42d39462165c4c1864f0462162c16991db07a242ec06c8be9070a1784a0e86350a6e413c16c82b30d1a045433a904d09f2444a1e8ca310b2e260c2c583d117dd0b4e518859713060b4c1c28be91e4a07f2613c2671a4d0b4e51885971306162c5f781bf03fa033c06e84870bc20b4ca0e4c2597e6164c606cb0509d22bba5f9cb0909d22bca5f8d03115012dfe67f85d316fd2fbe38885670a7207f45f4c0cf01ba121a2cbc5970c9e46ea2cbc59f0b2e2c5a518c3a70b16260ca0189830a6a193c118858b054633dc25c863b0cd619b42b18be514624dd41c78be920b60a44005934f08012f9e1c784b88c0327f43004a31803a0e545188be697db27f42524a318b164dd411885630c6a28c23e2c7c500152e5e5cb84e909d62b625cbcb9715d51f360cd87cc97d74a141244be9a76e4eec091904e85a718e41694be78462162c2b58565072a35c25f2c04926c215aa5eed04f0a6e4d125e8c53913f90b4e16a82d31d264d325d8d08f26312d265a482fd17b52d2e5a582fd17b90a7e181829e96a7176c9d0470f8e1e2d4c17f830516552ebe016802103d12eb62798c92975749d40054ba985460b649db827905a12e9e15191ee974b13dc706810f09b52e5e27484ef15b91f160a7840084df09bc3e24b8780063bf47804b5980aa0ae24fec12b13f92d4e181870e965b138c2748c0c964b3c140c14a31990e1292517c9611bea2aba516c5cf1635289e087816094072abc2a18a8093fb048c01749f789e2138c52749838c9e163c32783a71d1d218e186903a8177095405d482f863e037a3e8c30327dd1e9e4e684f3158d0a3e147861887e317b41f8471788ce23d208ec13902390bce17f8317270214340a482f30fed18a60f0802e8bff197427a8d5a8a870bf4417450b8c8e375438489fd0a16063422785ff034e183c96e44c78156141c0bf42c7862e45f416393d6841f083c56b44bf8e6a0b1e0a193a68513081c358420f9d1e2a241448a9f041e0b1c18b90fd0faa1f4c39b9037094e46e463b814327024e9c63742c78c8e0b1c2ea86510ca61f5439b8317225e48bc8dc84bf02864e9c63642f98d1a4132163ce8f175a0c5c87e87d50fa6129c39b903718e646e49c08143274e31aa107c20f058e0be417f8a31145a49a459242f985f2083c7bb8289102e260c87e87dd0eba1f548768a0317e22fb4331886317d642ac286867d17d2359c1f292ff17dd0be67bb82c721fa1f4c81b8bf10c8e3eba107c289058e198c2638a9f05fa2b5418b829d1eca04a42cc90fd211248bc3ea87d30bf21e9439b90370a8631b49d38d6727ea050c1ac836305f2154451c81b5041e4ccc38b80310f4d150e9c084a718e9131e63f8bed062e40ec2f68c7c858f0a245d68f491752190c2828129094a0d8c70c8bae85131f441448543058e32046468bb317e631a432583170c521cfc26346298ffe3cd2263c3170c9646e40a184c709d24e4c63c44c78baa1b5481b8f34858f3a3c1638543098e190c87e87d50fa640dc4fb8629174e319c18b90288c5343f43ea8629144e28c47f893ee944f0c5c87e87d3206e1f5432185d51b864fbc51749f798c631fc5168c5b27dd18a65d88eff13ed131e5f68be717e2280c2ea84f126950b1e74784c6846f0c5c14e86430e1240d493187d50fa61f7c6ea818d0e6e1cb43a8844f27e60b1c8fe80f1046d131e263828909f6150c3148a2716a613ec87e87d50e6e2d645968ba696b343f43ea87370baa4d2c27d84e9165a2eac34588df175d18a6263828909f6150c5e8862916a72ec487e87d50e6e2cb60ce91b88c5343f491792450faa1f4c3ef87370e5a1d443218c25175e4fcc96f939b04fe1db2263c54317da2f9c5f88f77170e192c2ea865309d22fac263886317a1150e2a1862917e60bfc51946298a8631642a18ba918aa18a2592c317245e28ba314cbed17ce2fc45018629060a43f45f28b2d0fb617945f787ab8bda3d2a2a1c2890a862fcc74782fd16b20bec6148bb3062e192c6468c8118d212e433286630d1637048208c8b1b3a1fdc6e145439d1e0a242a18a270f562e9c6338317245e31923d5d0fd0faa1e9432182fd05f61994331865d1fae2c945a98c2716ae1eac62e4b53862e198c87e87d50cca367417e82fb0cba48bc612929116aa1eae76785e50d16) (ReplayFast.packedGroup 6 0x2d0c1828a169e4b3c945a68305143d3c96180830313dd3c0650a8fd7140d3bd660382fb1871285677a8bd305fe2852507ca0f17be0bfc50f4eff98120bec61d4efd85f62f3c5c54a0f86060bec5074ef586060bec5024e9d870628f47eb8a468c3f17940548055049a110413d861e9d2706849404e73855e2f6a716d2751a612e965d283fd01b637149d34e15a1fa1eac3ed4195832a36f2319c63d0a62386424986329bf738b45de4c1986220c2a5e2cb7519da2f140e38c189bab30ec5de8cd116d231ac6044d69856612921bccf651b7a0de46b44db58cba43249744d7f998213b45234cbf83a60acc658d2990aa11c261c183110e1240b44f7830b12e131be2f68d44984b4cbc9744bff89c213b45274bdb9b6a0e425dccbb909d22f0a3d3d28f0f4d0e4615289fd07224cca54ac30d245d260e5ff84e11801222e9258cbe8f4f32c4660428f8c8e19443ed86a50faa43b44428531245e17b49578de1062e0a3a384d2df0c2a1c2235ac6b514a2139451e46b589ce13cc64e4557a54a155c2798ca287071e9c1c1898317b6222c2f1858b03c615942b5863906c60e246cc8117152a375461286b4952b04542c98a9515de30963238a2c97b70e0c44590c705fa2abc4458383218e0bf42c98aaa962b31bc4e4830514d928c62808d41021e05fa516c6651afd06061b18180941728b4505830317b528b617d82ff14390e0e08a8383145a164c54a888b874e1e9a1c1cc25162a222c51685990f4e37ec0948a31160613ac1c18ade9bf730945188a2d1116166458184ed13ad30963d384b3162926564dd92cb13292c5658a888b145a16645188aed0b3213a45814b15911628b458a8a30979f17b43844b158b321e9c5768b0f09e213bc4eb8adf08f217b43849395157928c64458647145a1664a0b8b0e911738543d38a3110022f3c5cb87a7145a164c58a888a946328b42c987a7162a2f3c5828647184a35841c484ed1b7a28c258ac5cd162a20046fd4bd189c62f42716ccd116d2071c6044a2d8f4e12a45164c69889e4b72629c9271aba2492516c7a70c9e28b41d3858e979f12b43d34299847e0a62516c6430f4e28b44008bcf1ac22b942778af2945b1ad46ea8647179e28b4612cc251ac128b66ea8647145a1e9c08a82310b16193c5e78d6109de2b941c2941d0e22178431a853705ce31a2516ce15145a2f3c3d3864318a628c44008c771ac1314e3218a2d179e314c9e386b498a728b45e787a7100231dc88b4bcf8f4e162c7168c53179e078c3884e2d9002500c5af4a2d945a385625487a6945b190c4ee8af309e235845168b10874b079c1d243a387464cca706ca7522d22ada6aacd55148e13bc51e4d5589e213cc64a4c7798ee35526fdc5cd275d375608a8a9894b7296c52484ed1985296e27484f114b5355664b84f31491349e0d08e8296970b842da4b3996960c0417d8b38975b3bd474e8e2d1eb52d2614e90f8966f2cdc5a44a3b94762eb45224cff939e17444ed438b825236f415b837987160de49994caf89de2e62656c2b5057604949994c7d9e0a0ae263acf0526660ada633c9f509e22e6a5f5cd5515ba13b44e74a3b89e213bc51d4b5780a600ba570c2a52015155e9528a58899b155c27884cc93b32b8c27989da912331d44488aea8f4f1e9c2cb48a593b213cc570489f97d6091a3d3c1150c9e162c44f87a72806083a3d3c7a716ae227c08a864f041e04a429a823127ea3db41ca91f518ce22923d3c58b16ae227c08a864f041e32043d3889f195a31f43238b551ac132b65388305139931f644f8c7c994b17945c64c9f993e28fc2728a52993f13cc2738c9e913f227c2538b56992713cc88b4c818a6a316244fc58b1902500c2cf858b19022d5c29a8c5916be045454c8b0915ca2a0455784eb113d32261c082a513f932062cf859d162131b620083488d03190c3404b578b1631b4a018b5715922d5c2cf8af298d30b847e84b5798da14d46348b5719020ab402488a5914a18ea640c23107563f425abcc6918da162c96091190bc232041ab8b569903193c25c4c69822a32045aa8a71151227343238c68990304542cf8c8115862a0454c8b1b18d62aba5f0cbe105f60c0459e4be1969e0bf45f04c818b3e31b4644868b15022abc17e8c8109de138c5728aff1917178484a4c81822a167c6368a990c8e162c6408d609913167c5f9858b18da167c640811515022a6444f8aae9903172c817911898ff27741828a80989333b46248bc516ea31ac60c4b579d1a4e1c0288d4096ab2d5464485d316ad31f608a8a8896ab17342ec8b5498ef13c42778a3e98eb13c427489d498e70c141818a6e98e30bf41038ca90c5a35ba179cb07155a276c1798afc98df0bfc17e89c498db193c7474b3785f60c0459b4c6b840e3652634c305278d16268d5858898cf08c4632c3ab2665318e2f181e30ad531861bf941c98bb092c12380f90b212fbe8468bee98b74c640964bcf96fa164c5f847ef979e175c3f74b7f86020bec5364b7d96fa2dfa629cc530b264eb458d4c5398a633fc2e88cae98b30e3ca0e4b7d8b9a17645be49739382174c4b94c538b9a175c6564be997d2330c2758c9697d313a46524a3193ba164c4ec41159462165c2568114946328c44c1866b17cb14d49a24a31874e28c25e8c4ef193d28c64c1858b223214d4a018be5268a)) (q (ReplayFast.packedGroup 6 0x2ef45db8a2d10550e2e1c1801921fa1f5487687a50c9e0b8454985cf0a62484c48a81d306c64c8c9938f43022e2a3473e8a8a8613006432782e10706227487e83090faa2e7c26a80430f823ff45e58b9b022e0d8c1bf8caf09350c2629885cf0c9e0b8487e92130faa074c3d290ed26464c9c48a811717360d8c73e8bb0803300644a78bcf12c100663e78bcf0f9e173418480190706191c32887d50e5a142c32386510faa1a1431e896f108e272c5378c7311320e2c27385e1071e311455c81df0cba36944fe85271a0125be323865119821f5249ac1a3168d1f3e56183090e5a0e0c32386510fbe1d444ee8a8103422282396c3090032193c17087cf0c9e1cb23e7c1e30f823cd47fe472d9d62187e0f187c11ffa322415a4575856a0154999838116890c262ba8bcf06110e860cf8338861315d41c186470ca21f5439b83091502452c55743098aea0e8418480190706191c32887df0ea21f5426a87370c9e0b842f18eb103c61f047fe8bcb24fe045c1b1837f1812126c7168bd08aeb0e0c00c86470ca22b0c3ed872b0c9e0b844238bcb07562afc29985eb0ae90e8618487cf0032187c39686470c9e0b845bf941709be353c5e583a109711cb65f0872c8f9f0c2400c83830c8e187c4c587ce9247077c97a47cf95762adc5378a9d05fa3d2230fc64f05c23ac47fe8bcb06f612e2184c0190c9e0b84021cdbd1eca0e045e540198032010c1c186470ca21f4c81b8995157a2f3c50e8a608033010c1c186470ca21f543d2864f05c2173c88d81d3183a00644a789351e72137c18487cf0c3e25ba184c9ab0fa2251200ccc1d0706191c32887d50f4a446c0e985cf00860c2432782e1183e0064491941709be191c32887df0ea21f54266861f144206843e88e0c9443272463589c48033191c32887d50f4a446c0e985cf14423ce47d58018983f30741c186470ca21f542e780430a15187e327861f2645248e327870f1e024c8c27f861f8c3e2d12285c9cb153a3aec55b438b9396506c55a40438706191c32887d3206e010c4ca838b179e3074021838b061214641c186470ca21f548768c531992248c697850b183d34be17d8c1e983b129c18447cf8c8e0d464aa829b9fae254a021c3830716191c32887d50f4a446c0e9864f05c24c9c15a829b179e173c32386510faa43b400c8d6117c240846e340198c8e19443ea87a5122a18f429887cf06a2446c02190ed1aba1f4c319801918110e2e55e83830c8e19443ea87a52236074c32782e1264e0ad414d86510faa1e9448a83632236074c29885cf21da1f4c60e8ab7153a3d0c3198d2e8613193c1c182e1061221b47cb83cb0b610c261c186470ca21f543d2864f05c2365418489b507163a724cac99513793a764ac89551e92385e17d894c87174c9c0e9911b12b50c26327838307160c226eaccad03b631d26e3c2fb1dfe3f5c5fe438b85c24c9c094838b009216c472f8f4d02763c72184cd950c9e0e0c32386510faa43b43d287d305c2371c5bc830916fe14c488d89151aba3ce40e9804309be4bd46a7829b195a18cc1a680191545371e3238dc7160606a49948aa89b8f19443ea90ed0b9e40845cb8d6105f62a8c7eb8aa09b2b193c1c1864705c219443ea90ed0f4a2af455d911b03a64c9c55b8c1d153a13a48108d2f8a8629ba660c63d13962aec6c88a6e966f0e04999496f929a31ac4a443098706191c32887d50e6e2cdc4b78309155131268749359017930ee99381291a5e36f261bce17048d307655b8fd715693066186927297a717342f68827245e2e0c938861897633d0c5cc47098706191c32887df0ea21f6c35287090706270460c8a6696e332542758cc096873a7452f4b41976204b259ecc1d1fae2fea597cef51839262e2e985cd169d1cb63238383189237547a485d312e63f4c59e42cb968630ec61b869717a9082e17d8301165d04365a082fd17a5006681a87d30e5a1f5439b86470c7a0a749a38d9504161d9c165810d00310c2663583091b8e2dc24b7c96f2296262a810c5cf2041401675885e3200928b615d8ffd022e0d8c51650058aca18e48025021910a14c470c900b83a60d8c7a149e986060c044f45005a59a4cda4f9c30305f627ca7e9c3091b8d36462e99414988b364445d8c44925324a45af8d91188b08ac6cb4a1d86064982309c8e70c2607c431c81308c033ac42f19375267615ac1ca8600936728744d991fb18893f46327820e88e303d42384c8381c6320a375c0250dd536066308d809e4f3c9c6de438b9eca0e2a0fcc53d03f13ebe0cd91129d4717547514df189f237c2685c02b1a153dde336935a98c314dc6304e8b80fa3a2a744c63d1d113d863358f5b849a1aec1254f4b8baa4f2213ac05b21b1039e073827483ff13cc0ff42ed8c420bb27a4c4e90ca5382e1518e0a9203042c4804dbb8b9a48fa3bbc5d10eed1bae00f86ea801f063400741f784be07da003c193000d03b60768dba9e8b17549df457f9d6215fa309ceb10c252f2e7e88cac97932f2c2ea85cd17913d0e7ac9305262d287650e89410352295a79ac055168924de49b8b4305fa2f5249bc30105f62cc249ac93706060bec49a4ef585f619943318383182e3bd44c68a291b3a06a47e98bfa93032e1417f89f4926f24dc17f89809e4f3d948fa4b4d96762d3417e8bde96770c0417d8b3a942f) (q (ReplayFast.packedGroup 6 0x3cac7bf8039065f059c197456f8ade118c2348ae48adf2c242328adc89cb39a47768fa2839f073c65742d3875646ac2b741cf855e200c16f866f0cd219c425c922511ce04ac88a92e90c76347c4fe83af039e034412380af11ce200c0958403055e4ba416f82d30c76347c48389fd1956073c03b8a8309ca2ec2657c2d9069232bc8628590995f0b7c25c812b11ce0d24157880305b210049748d1f19532a4c1d74ca39f3e399409e8f54964f2c9c4af4c798ace0f4c29c85371e0931ce229848898d7323462f846718f1319e2828507072d31469cf8e3a989b33e40059123218a4a12620c38315ad26865aa8ac714e22b5c4e684f3060a4d2a4cdc9a11336119c4ce4c1f983e277261bc3d30256100a60fc63d15fe3a9c5574c1d9eae0ed47aa49b79c760b0472849a392be48bc4b04945928a26dc23289a2868b42f484183448ac714d495e866b0ac52d868b3834a964f25644a9896116c2255a4d3d333164d25162318469134d2506251837d219627f249eca59041d24ee281843e926725144a3893b08ca3b4222dc9451282251c499893d0c8e116a60bc5d908112f7e16f868906951d163a2894892ff47946f9834892f7015462d474594f629fc4e2874514e925964bf897b12662594182883e97a33e7c7be8ee10452399254bc053038618ec643853703d12a2e5458f9285e70bcc54b4bcf84b2098412f8fe293870e0c58e499f938627044cf89a91376190c22d4971938217644b847f58fea0d0a5e4d2e107392ef622090d0976f00ac010812c886b07c42f184351ab52ec658a934a974f0abc31d4435a706014421a8dfd2542346c0678c368feb2a4c3fa90c309112e8658a865284ef09dc8d14b9f81d606ba5cec40106892e6e02a805705752e665cc83b507723b825cccee7076e3b7a401c2d910052e160808d2a96e3179c94d843885a73a3c6b482d296b724b49b084a494b329645ad83b90766396a5adce5f076a400a59dc5ed0f412cbe496804905752ca62f08b8c91d3037406888e88a7718e429d853d164f27f415b43e995ce0fa4580491f8d161e5a3a2c4f102320dac3a2891e94ab13c42718a54961f118c65a4a9381ba45e2545c3b51f1d240e48184b11639240e56089031639298602a879b005604b2481cb1b0956240a52cd0091cba0edc8004a2d8d121e5a481ca2d15e21a2416f890314af1e5c528cffd03c6291679a82ba92072b4c257868905be196c2c58797161e25bc2ea836b148a37044818548948b12041cb900108d211946514903948a0bfc52c890314a1291660b8c111207143448145498c821b2438c836b0a9218b4654479786961e5c1a34a2d85be4edc9dd82a305ba1a44376816b174e0b5431d8a218af64d3250fc481012927ae65d84e71491279e32e84fb21bd13964f384f309ca27aa4f3c9e709ce2d6a50ec9d309c627424fbc7a521da245496892fe93eb27dc65b84e7148927ce4ea84e715ed265675b8f5904ca4e5a4c5ceb7115243a405e81c127664d9492e42ed85da194a4c0cb2709d22ca24b7cd7f09d213c452c496b96e213bc2748ca291fb021c04190f091f31e9426a85490c5a12620c0d10d231e045c0c0489d810e020c1254899808a3932445c1e30bca0ae444586392285222e0f18eb105720f9c31c9226908f14c470c900b223520fe2e9934a872718e415382a50ad20dfc1c9802e9057222c92584e319ad1fbe7d484a5072a4caa3e7ccd709ce295a3e0c0cf04351cb602283db04991c262758bf4833b06748f8461f83b60f9a2bfc57f1d62078c3098d991f520e54999450b98c2413c6c0438b8bc244549fc42c78ba617444b5423783c60e24309401980322a5c00c895f003208dc1638f250e120e2a163c019046e0b1c1c186470ca21f7c3a88e9313b50b1e11b83830c8e19443ea84d50032193c1708a1f141e2f7c1638c3909e2046424d83631ffa313497c8c50858f234432782c70c3e3132163c3830c8e19443e987d5143e18f462885d51d4e0b1c620423780320e2c11b8b3b0706191c32887df0ea229fc58d8aad04fe4dda11bc38b0706191c32887df0ea21f5426a87370032193c17082370bc63ac402181e30f823ff45e5927f022e0d8c1bf8c0717f613bc24d423780320e2c28582368aeb2c3c2ea8b1a846f0e0c32386510fa640dc58d9145046e2ab2285c01907160e0c32386510faa1e9432782e10cc615d42858b0f00322bc405585e505f6199433187dd0eba1f541c18d9d11fa0d8c7e88285165d142e32782e100320e0c32386510faa1e943318575161e0e0c00c86470ca2142c3ea457587060654587450b95e223e4571438b80322b02184c043187506560ca932680330c2400c838307160064543438b953229ac13f88268613193c17083090716078c3e08ffd1d6215d21c5c383071643f43ea83090032193c17089f31792142c9a590fd0faa18f441f8a93138e14c4909941b09ce074c5458a8f056a37c41c8450b951a1f444e3438b8612006432782e1070618f444e89f5174243f42e687d50f4a0e2c15a8981170a4d2ca0d8ea717322e746f8839118cd0e2e0e981e322362e7a184c0190c9e0b841c1830921fa1f5426a838b00863ac43e08ffd1796045c1b1837f0a16198424d87ee8a173ff41b190fd0faa142c545872d09de48bc1868b8a8e5b135431e849b1dfa1b5a285c1e30c86) (ReplayFast.packedGroup 6 0x3e7c7e58ca31c4d02ce01b803102260b7c16c8e8f041e307405981cf0e020ebc0158021025a07620e7c11300620b6416f80370682083c0598e8f183a073c0ecc4e510f5073e24f92f6816700dc05988030756073c15c80592665073e089803105be00dc1a0833d10060eb4059816d097214ac27a8e8f065a289c3618ca317a105b647382d302560162089c0370202044c229820882cf1c041d74113970a00da018c43510060b7c37f81cf04260bcc40186ff039e084c15c803706820b7c25c833f0ab6345c01880f91bf900c616f82d9006e0cf437f81cf1006084c15c82a5068225fc25c833f0ab6345c26f84f50a824e0c2d782a50b161b441e0811318ca00c45af816702da2eb475a8b15179e07641618653051d0cfe31c856903e219cc5c2852a839f0b7c37f82af039d0a3e55883171535073e95e85ae82cf2c540e740b58af2316a01bc2df006e0acc2cb80b5097a0fd41c191df08aa132c0b389de816b02d401b82b305be0a3c6cb82f39df212e2147c03705be0cfc1a4868b016a0acc8ae84b90eb61b3c15682d9051e48cc8ec428f806e200c02b80b506fa076c01782b3020a0b7c1a48e8f0d1619c4337859705b20cb41a9813f12f231ec6b389b505e625844ad8963051e252a4bcc13f12be2584476895a86a7398471d8e571c6a39a472289b70e4a4e7c4bc897d08d20d4a3adc33f06921a2c16f8037016a0acc8ae805710bd1b3e401803705be0cfc1a4868b016a0acc8ae805709720df416c82ad0cde354c367824904060d8c196875b041d240e09f887b92ba25844a689631d42252a09fc13f1c351d6e0e9845d1d1e18ec29683bb0eb61c843d290ed0fb6153487e89031bc233f20a2ce611c7638d47188e45136e0512367c43b25d2346219fc597016a00dc15982df05b20cfc860887b09fe0b9c8228e8f041e10ec29586050a320c1c21089a31a62058409d8063027e3e947c28f8b1f423d8c36782531ce104fe09f813d1ddd04ee09d8e6a90f700dc19f80b505660ab416f915d0972127402b905f20d207a209dce35027639122cbc03705b21bfc0f381e30b2e19a41a48b87218a02b23a2ce8f07e9165e01b84358dfe0ab421a40b5806e26840f182df055a0acc43d868b0692079c05a8b87257a2b746268b5f060e129c2cb92751a3634c463689c307061d12636cc1d09ca268a60ecc1d1c75313643d868b06920b649ec832b15264f825d8c003273e3a6256ec037055a26840f381e3016a2e1c21ad2bd0869268637f82df10f61a2c1a48e8f094e0c1c4d089a289cb1394651939f076a38d24d0c3970d86328a43dc2df10f612e2483cbaf075d21ee01b82ad15ba079c0f180b5170e21ec47ac5590c7521ee01b8add03c6079c05a82ad170e4af447a82b305be12943388349060e36942408bb110f60e0c4d0890697634ec481d8ad6970f19a46364add91ea00dc15682df15ba2e1c0ed800507ea18ec68f853e970f00141fa8baf16c718ec0e1853e95bb00dc156880305b22b749ea92e3112a015c24e8de71b6a313256ec037056623d416f82d9094a19c41a483071d1e120410789a3134315bc27248f585be23d425c490792c6257491c895e91eb00dc37f855f0aaa0acc15684a50cda18ea43dcb1d16c61d1658c83e919211bfe16f85b08b2f2b5c2cb89a0886b0b7c2d743519aee375c79141cfa696277a09dce3f1cce45cc71d4037806e1a2c1a8813b1df231146458ae120f6002c9a98e4282770d4401b82df05b2073c47a84a705720f4c57086370c7210d443d8219094e1a2c1a483071a664e4c3a280771c561bfc1c1813b12c523d61a881cf006e129c843856b2582159c33985370d16346429541cf91ea00dc1a882df0b5e0ae431b84a715c214d421a82190b161a2c4018349060e3194483855b10f6356c26f8b5f039e38ac37f813b1347268c4b1413b827604f45c349078ad201643398f2e91eb0d4416f80370b5e14d425382af210e1de62b4866b0c751d164a48a7714ea27145358b151b1229b21a8c0370d160b7c16c85b11d1e0fd41a882e7208a129c570820f0432129c27f868b0e8a01dc219852a86a300dc2538ae105be16c4747868b05b20b161cb897f0d8639947f98f551f963e7c09e877912b6258c1628350839f2ec4541403785be00dc0e78c450971073e01b880305be073c197c2b91ce612e20e7c2df09720b7c91281cf0ce219a4473812b055e200c974866f006e0cbc6df8436865f073c338866911ce04ac157880325d219bc01b832f01f631ca3f7c5cf0b9a2c42197cdbf087d08a6015839c839f0b7c25c812b11ce0abc40182df05b20d242d88e8f07ea4ba40e7802d1951073e1fa82af1006064668f89fc81db16c4747856f1cd240547fa8f2b1eae06447e6403785b20b7c0e788030972084c107832d006e19c419f84a5090216c474783630ade39a470f8fb3202a3e8c7fa8f2b04aa472409f80ed11ea254a109c2130fdd00de0e782b905be0b6410783491a660cb411485ad000a12042b78e691f663e8c7ab8f2b1efe00dc197422985be241c16c81cf041e0ae41a48d33065a2b7402884810b623a3c2b78e691f463b9c7bf84e50451241e16f81cf05720b6410783491a660cb44838add006212042d88e8f0ade39a47d18f571e560cbc7bf4add8572200c6324907841e16b400284810ade39a480d8fa31eae)))) (q (q (ReplayFast.packedGroup 6 0x1a2425582dd18b60b542bd8344821302541aa93bb276e00c425c82a31a3e048c0e18f6724660b5204ac031012a12ac3838109024e16ac6df85550aba18ec6e4850909ba34cc38d41278e0e41bc1d5868917be1c6c3cb8dd103c2034c999410980621c1c25582bb168a008408483af0b4200c425582bb022e29143838a3502261b0c5678ac9153e2b544e685d505fe1c0a089c4810d8615bc98840958972120401881130b5e025415d82b7103a0a9c097820f020a296204ac1130b5e0254018812b0246049c2da90b51ae218ec1588c89186d049e08985af0062120409382a5103a083c4fe835714b1049e04a812b0246044c01882b5024e076c68f8f66824f1c0448341138062025408982bb056e0a9c093813b0afe42d4097413b856e12041078a59173639d49974127856e0aec2d8857f03ce42d4632411380620254240812b0246044c15892e9257a39d42d8893c822704ac950803109020ad41528113075627f41cd884f01123b5a089c2b5054a0eac43c89fc812b12e4018809515260d0a04ac4810062044c15d812703c6083c2b78094824f00c415b82a70576023c09385af120e04be82793750ce63ea2093c031056e0a9c15d8481024e0eac082904f1279049e15d85b10abe1294338834a822700c40898127011d044e08982b1054a048c240803113fa0eac2d78357186e24f2089c031056a044c0ed8191024f021c06592c3113d044e01882b50246023c54b410995261c6a082cb9b265d03b613082591fd100c601880b385b2197483d800b067a16e426582770d1e02960c68676806300c405280b30d160b9c82280ed272a04040848113052634c45188ee901b242ba076c0a5006202cc17380ed1a8210cc9ca40ed8062029405982e727be1a2c7f58121272a10cc2109313215e3ba2059c0a500620b7c0598be702c102ce01880a510060b7c09d84b9244a073c0938e731ba610ec834812e814b00c405283410166041428090df01d9041601880a5068202cc0b381051e4e1584690416785be00c405280b302ce2e149ca813a82cf078c794900482c336f425c40b3814a00c40598c67072e345c0948ffe81670294018813b261202cc6a0824301db2e149ca40b38062029409d9309024a3764059828d272a1404242845127b2135c6d640b38bce4c22052c031014a02cc07685010d164f7c9848feb0ac2059c0b0817c82cf129c09282af1a3503b605980a502ce029401882df1e4e12e2059c0a5006203b409d85010d164f7c0be90df20260584059939482c30ae47168dee827700c46de810585be12e2076c031014a200c16f8121024a0acc157840325d216ba052c0ed0062041463383970252060c0528357073503b616c82df041e00c40828c67072e4f5425384810252200c97185e705723b2c076818323b60144612410580620b7c6de84b90a021a2c29582df006236f425c852727be179c9ec8e8f0b621a2c16c82c5005a49e46988dad01f62a4c10440b385664ffc6a040379b6a4d72018c037067a00c432e9134806300dc16f80b3020a06140de803109160bca018c0b3006e0d0416f816d006e02cc08281bd0062200c16f82d903b20ab4159805708762f2497480051ace0584481813a83b300dc0598105030a0d0440182df028a073e912832e837b109c2124185885a10aa082c0b3006e0d0416f81051df22ca425c4105816600dc1a082df020a05b682285e5171a12e2082c0b3006e0d0416f810502da0acc0c2416d820a02cc01b834105be05b40c2c14522b905b601b8341067a0414059880305be4a7421c8dbf08ae05b4975814589fe14aa082c0b3006200dc13d82df05b21174080810902263a3c6138701052639fc06c826504d6129c698911316f2083c08281d3056604ec09f845b133e3a440a291cd1e8a26fa0a2c9bd06d626aa082c2d905be083c7478037067a09ec0c28145022e0ae473d810510f5061601b833d05be0b6458e828f0b7905165bc91cd0c8619443ea87db0e6e13543908dfb221a0eec1b58cde822710cc2188d168213108420f8d16816700c40598109022605146cc81e30c7250020a2c109016605140b3c2ad11e905160848113016600c401b834110060b7c5c28213057212e431c85650ce614aa089c4a1210d0426059803118c602cc01b8109055a4af468f8166821300c405980370ace4b0429b8166816700dc1a080b3072e127433a810904824b8a084c03701660e5c253849d09020d0433a82d9112a25fc2508031067a09ec16f820f02263a3c121823b020a0422089c0b3072e00dc24e834125ed042649989451dce3e8c0b78f2a800f04240034105976204fc7258145044e3952059c031006e0cf413d880305be0b6408980b3055a0acc8b391af037a08740ed81e11d1e083c31d8d1f028a3074017813f17320414499853f043a0eb49c59275030a04cc36c916f0ede0d440b785fc837b00dc16c80b3235e459c159833d0062044c13d82df0876073c7478c1d09ca24cc2f38d1709be25940ec81bd02b507665d682c11d69073e16c82df041d02ce089803105b20b7c01b833d01663a3c10781d905163cc46df8c1d039e30742538d670ade2c9c734813d1f45076616c803701660a2c089803105be0a341078f31075a07642c882b90c1239ea0ecc33d10060eb416f8e8f05b20a2c7988c1d02da073e3618e652022) (ReplayFast.packedGroup 6 0x10949db864f2645131626285df15420c3455a45678b5e159a14ac00b052a4daa212c64f0706165c62280190062200432184e50c6a3be432887d50c7a2c54448842526962fc45be85d91d4229aa047c08f0031165e00c849d0b2d18061d2866b18b60ae22fec31721c9179e0cb86e08b7b12cc5f5459796be190c1c184cd174116064b985cd12e115e65ba84e916d115de53c84e914e915d653785d3158115be3f785748a93021c11880830a910b1e163895e8ac3178c37685610d7631722b0c6ed07a215843e085908acb178429a897b0ad1158612382450bc601345a0455b810e020c06580d51c51152603b93aa89cb178427285648a77054c0af82488a57458c2c0409393be2b9c0498a828a17258423389528a130c0c72344e5a46a16ba0c2c9d1030a25541858ab6854b0a9449144dd8c3e00ba251c4b300610eee53a8ad907762bca24ec4a90061122e17d873488eb078c11b85af0c01116e2348f06886b168ca0143a3874a0e8a216c6391c7910ae8858535048233da1f5c20707d5109e53f8b07282a276a212ca6d154e2ab46c889c888430e0c59e8c06883f176c64b440382620ad40ed89a687770bf46a6413d9f023cf409e8e4a8753287427384f115d10e565ff87ce872304ac974437d8b361522134c5d904d10d4e67d85cf24290d46796843e869709ec93b4345819601c219fc63f0f790cbe4a2899a86430e044fe42e781623c220f5d16b03d615da147c1a9051d0b4e08a934a85871f4c81b82e70fa640dc3ed86a5058a13c416982c285e73ab4859878a85a72a549878a6285870b0c1698a0d0be63802063c0c7086d0b9e16e84f114ce284460c8a6485bb089c4318c0885970b2c61c42c5844e38041628b3085a72f542788a00858b4c3c5b242c393c613c459842c188ba27da15dc9eb09e2138c52942af89d23052153c4ef18010a6696c8cdb09c6330a147c1a113d90a360d48f0682db05b414681a914b90a364cc816d14450a2e6148bb31d0628ca13bc2fb0dae199c3a4873f24fd09a618087c6848702ac1bb8e84847f04f47a8416782ce251a09fc13f18a238d211dc23f047509061ca8b36847f0bf41808be284772cfc17d8b50844f333c666420b9dba405420a9010821b082c0864213a832091a0ecca55197a139c52541cfa63a0c341888b8a837b224c10388c28323409c635418593d2285a0b6c1a30342312a0b3c9b9034a26620b0cf1b132104ee5458e40822719c40bf40439cbe3e5c09e8f4c806300c4021868b165e01d416c80cf019a03f487a40958c6e012449682b8808702540214109a72e091204ac2d9006201d406680fd019e43d401882df0ce22d6c25c4043965e00c6018809500864edc1aa81131de214043458eeb1b0e0c7c18e81090cd647fc14c84752729042677593b726120904084411380864edc04a80312782044c25c82dd27762f7c32e866905460d5409d81e30b421c041a282d1029e0c7c18e919d1aa2434209dc66d0b5604ec0ed823f0756329a09dc65d0e022ebc928814e8227010c9db809500624f0415183550226078c599816105ba16ac097c2a320dd044e04a80432776048401893c1276e044c5ee90b517be12e2089c04306aa4edc089802503d1044e02182a3012a4eec0908a97276d010e01880431dd6044c8bb814e8227025402180311b0e3bac3458ef126123fac084812707524e2a084ceeb1b0e09a414981012729010e01881090c6e0ad408981e30085044e0188095021218dc15b812909721c1c88f812f0085042604a8031008604240f18ffd1d620d5c65641098062042404a80430d123b3c24084ab072e04ec0b381130e0d059e04480831dae235a089c397022504ee04a8109008600c4383812f824e0eac2d54109812a042400d80271eca0e740b041098212010a093ccad03b6078463a4109812a00c40b08b9b06ae3752021c043006228b2021c0950062042402184b88213049c0188108824f02540188c3a821328b425c40958062042431b82b50cba02543458b61173a41ec0a74109812a1a2c018834b0212025401884a705460d549dd93b718b60b542c29082821302543458031095e049c084904503c616c474784a7072e0c82093c10900620aec04a868b024e437c52884a30c25049e04a8031056a1a2c15d8109208a18e425785b11d1e129c4bd8320821300c448f8095806205ac04a41058cda1974335800b27fa2ef205ac5b10e890256018810509561c1c04a93bb06aa0a8c3768c5b26e6288416a40958062041434480950956295a04ac031020a21c401881050e0e12ac5168095056e0ad40f080b4812b02540828031145a1794152810903c202a49c14109945a179438385a109563194013839d0211041608284b88213020c08490ca820b04149db812703c616c40ed80950bca4eec018850312824dec0974127820a0d549dd93b7012a0a8c25c812303862a5c45d81e88213022406580d70e8e10e2082c4b9012a00c42818109024e16bc6df813b025e0adc082915a825f049c6df85030256048c285812f075e3d9c68c80d103b639e433788e8825f140c1be8baf075204bc69e80a3041104ee281810905760ad4622812b020a0e441d4812f1cfe1fd2097c4370cde17945b8834a824f0eac09341098212023a093c53b072218ea084c5e5219502560188095276e4eec1aa82a30212)) (q (ReplayFast.packedGroup 6 0xc149f78af08697190c2f6821e867743f43ea873713920cec4ed81c7138d0cee4f789e123c627c2185c9f309da286a154c33b0aca05dc0e9834b0cc6150419d830b0c7e190c87e90490faa14c4154434b8a8205dc0e9830b06d20d2c93743698a8232aa1a5c17703a6485c2ab433b8706006401884a902ee074c2ed90fd0faa1e942a8836d0c86464c2988a471032301a185c30b0aca006401884b3061605dc0e98cab0c8641243168531192a28f41dd89a4861700641c1830b0c8e00c42ed817703a6464c32885310faa1e942a8836d067649bc2598a4705fe301a19dc4b31aa90c2e018817703a6176c32190fd23261f5429887a50aa212cc1b68bba82ef005c185817715bd0b2608e82c882ef05dc19d8017061605042b0838314164d2a19dc30b002e28ec0bb838306d24d2c18189d682ef050400c82a307060da418580170cc6172c33085d11486297c87e82b90faa1f7c4dd81170de21d440d0833b069605da2b0c4a719410da60a08017157a0c2e1b4830b028228521b4c1410ac204541858597141e190c70c83690952205a2cbc30b0ac204540a0880b140d15d672990fc8acf0db424c430b8616273c2b0830b0282045455a8aa11ad606844a9430b86162fac2e1430b8ac216f42cb82a30bb6045487e87d50fb643b435285670d6a15d4298830b193d159e27985db0ace12cc1b489cc8b7b16f42b045c38b2e15822dec4cd0b2f176c1694575a60e1ad22b3c11521fa1f5448e8cf68acb16645724561828200622a4c6152111139608b88f88937007c30f41d18a7a074223ac1e3200910ae0f1861288431904638421f8ba6087a204c5cd11bd0eee27886a68747139c3c342cb85f61d920eac17f0306043c9ae4141870600c4165801702820de416281d521fa1f543d289150a6232ac3e990370fb61a948768643172e4d2c1dd86b11b860c2c1718aa083ab0b2c0a082c500620de42124141802e0b2c01883b1065a0b142548cab21fa1f7437187d3206e1f6c35287d521da1e9432183a3146a4d2c2048531122a446c6e192af1b9e1ac42f6830b03aa095417192ff0c322fd45028985116634ec0a04409946a190c2108409168510965838ae314522bc21d1d0fd0faa1e9431e8c770746109440c8c2328263022212ca67282629221ddc64307750fc6015812107cd0eee5798fd715c90e963218c131812284491b898e874728fc9dc8bfc861717b43ab42cb87064edc00b8adf093a0b1487e87db0d4a005c3278cab15520b2c588846707e24ab49758cf285972f0c67391e319d10b16256803085870db42a842a98aae28f49dc8bfa852b037439941d185520742141c0fd049909062f1824c83e3146c30c41d784c246b20c2c4f30831005e00b8eb1011e401416e81f1030a0f5c0184185802e0064151808f259a3ac416e81f10c9e4014793818503ae168c141839883af005c04780191a263ac416e81f10f3e40120c2c2a3259a3ac416e81f1040202ac2728f770d25023e3278017011e178c2b583cb2229023e00b808f006208dc57085e3071a0e14109938318aa086a047c64f002e4c8c2f1808f0c6a18e429a853908ea00645f7856105ae261c9a98b8905c9023e327801726463ac4a00808f0b4624b40c28c4504820e045d28cf9257a002c0a789870b2210020c2d323125a2b8484385651ec236bc0059353029e0b92047c0172802193c1eb85ae802f061429a808f0546344c15c80170ad219ac5d34017802e023c15182b9024206149db8291259a150495e866b0cba36e449682950b7215c49ab80b926b2101422f81b103ad023e0478185002e3c9c1c18019006236e41d186730572045c090808f07460e9487e87d50e6e1354163910d1b6a0b120c2c64f030a005c793838305960a8c9db82b9022e0b0c28385e109ca4dec16e42c385860c2c5af90fd0fb61a943ea90ed09aa126c24b934b0c5a2d340868b391d362f82185d36909de2b8c55a8a9515c90b7631c85370a7231f2165c185002e023c63c8019079600c2162ca8f15fa29dc0e38aa4858743f43e990370fb61a943ea90ed05960b1416e418586160e141b1801705860a8c15c81171e4e0e0c87e87d509aa12b40c2430b85864edc148801705460ae4090864f0b5e0c2c00b8f270c9e16bc16182a305720e0c49683f506b64e1a163ca8d14ea2a8c0e38af08587005c047801900620e341bd933305723c9c1c180310c8619443ea84d5022e0e141b1818500620dec1c2838d1bb506165cb849b15de0eec5514017858614d42128017054606143008db8830b005c21293b70706193c0c2838b058d0616212801707060d8c2158425276e0b0c00b8383030a43f43ea84d50b2e045c2b2849b0cba0ea2262c95f129225744b08697129910ae9db82c78e1e1334163934a8587005c21293b707060b0a185c5491b010b0e387863d21fa1f543e9903706161b5c1618ab727de272a185cbf10aea2df498785cd1559061655b8b230309005e21282a3002e0c2c29a87788617005c3278425061624a49db8c4507061c3c2de934a86170a8c15c812b024633742b34017884a0e249b08c45276e0a8c00b8535085633e414a863a802f0e2400b42c78e1e15d467f84c506160b1a00bc38321fa1f4c81b87d521da10949db870f188a193c14889290b5e180c9a588a513b214cc2fd8e250b863ed400b8ff68b2f) (q (ReplayFast.packedGroup 6 0x37aca04461185b24edc0e0920d26a60d0a245c14309150b9e2588030844b0d3c208869d044a025a058c0b105cd152603f8b8e82a34dfc0a8446d8c2211b21f1c2f10e7e1ffc9538694879f078c00b437386463eea1a2c383242507962e68383255d006e00d834483bb07940ee802e841700c41704145958a0c34558400382a6000c09c8e95028a1cd4105837307c601cc0108fd501a20f3a2a3c25322990f3e1f183cf075e1c1c380856d0e35000e0a281530e6a082c1b983e300e600847ea80d104f60f3c1d7856d00061c1a1b9c6910289082e0a283e312590516399872105b2051439987211a52405408a820b04623db48078703158a0acc0d08fb113be151c63c8b12841734a479081391e9d0516390873305b21c0c39a8f6d08ba1ccc3a28e0f02a6082c3a390fd0fa640dc39a8757028a1d4c561414582a611747b683730e6a06a40a2854916111d5e57287538c2a1a023a3c27b02a62b9c1b98349158a06a4585904512251d1630b8115163d1cd61e684fd125a3c5c09c8f4686e719bc1b947338e421c0c17083cd00611c8662383cd1259000e0018f171e1a1c6e0d987e1281d1c0e38184b10c3f012430f47079e2204e47a04703895e1c6c44347019e1a04e479d443d8106022421e46ed977e13a45e346cd8b9e18fc23f92d70d920d8c0e987411e8516d621a80308a8b074c99143978c824a22189c3891b790666191800a81231c0c569809115aa17b42be8f988123024456b83831f2d02462578acd0332273427680911f2e36a44a884ab0e0e2b2455981190e023c0c5db85b50f362b3c7c785450a121b34183830e836b12ac5644199895e024432d86890dda1c04202821d1ba602ac4968eb31c8206d43b74091895e2b3425580311566024408b90a7064620cc7c640918cae00c455987211b5636a4781892d1c8202447c7839714c23b3c38040919592170c56584e9159e212436180391b8229c42ee83010fce37dc048819906265132390c5a10e051c06559870115a91c0e5688ad50be6180c7cc46ed959a1bb456a4701852229c413f8f888dff00c455946ed958e12042338f928dc71114203878e8dc306844a846d19eb6091c07c8b888d9f037492746cd939a2a246938ab28c3f24b40a980750c3e0ae406684fb26291aee56a8ab30f522b4235ac687208908a600e82288d4f24bc27889548a9f18fc3208aec899f133c2a78b168ceb1784821461f82a6060a30cc115211106f60de892a84e7429c0298273268909266bc92030491184e68888a88c1325844a4827f129d02a60548f5a8c034cc4017863b23be499a139c6350a6e4cc413940dfa77a0d0c890831d01bd14e62f1853903ba15a22fdc65d09f23f822e1cd9f2132443228dd2ad0a3648ea2dec6510fb61a9417945978a6635ba1c5c38f0715159628385e123fd15865f885d90b9a29fa2abc58f0b52244c14885428723048c1c845438c061fb47fb451593be0bfc55845138c7e2d4a21cccf109d23352213ccd309d233ba212cb0b09d22bd216ac2d515d6138c57b42d589c247020f7c7b703de36ea06fc0a301bd08b655b84e9157502c600180b1045a3c4a155c2ab05a90fde796905a87bb0ddc98b437d8baa0df20cec4f903390f5e2f98d8a832306446788b0f1919031e28180c71275062695d81888777221466c43a58cba1a4a1c3c087010609221b4c6371d9d0d2e9a9921105a1009e00d8027073a4dea163c4ef1869029e28380a7070d0aa60a08018836b48246be41899866138461a414187060b1401884a9031205040e990fd0faa1e9488d84248313026c16380ab0a0e00c41d8832d02ca374c0bf8121024a02141a586690552049c0168c4908f601b40da818886973b3c6e0919d22690cee05585e500621a2c8228f7705090b1e04d8031058e11e49ca40a188f60282163c031095243f43ea8737058e37ec5e284e914050b1e2a08b7921fa1f5439b840500620ec419682c70faa0cec1a58543225a2ab21a5c4e909c60eec583433b8fa640dc3ed86a514fe20e441b8bd2858317b46e18b3b05821fda0c4cf971cbe010c7a68ed903123fe215dc3f7087107b68de81ed246202f2154c5e50a0e345c1598eb6836b0f5c1ee90e882c7037c5ae92b8813700641c1803109520aa40b1809b21fa1f6c2f287ab036a43f43ea85cf0c7e0aec52d93b9155d0aee2ff82bb27720e920dac2a902c6026c87e87db0bca1eac4ee409b8552058c4ed809b006212a44b790fd0faa2ab473b8b1a813700c42f290fd0faa190c34590450bfe026c25981b50292263491b8c06836b338c6088cb909e239da0b1d0fd0fa640dc3ea82a9080a18fc2a08b79067600c41d8834b06d206d454085ed02c63a9c8818b3482c7373c87e87db0d4a17b430c84470c861f4c81b8dc303324abc12a80f50faa43b46ae8e190c7e0eec7a584ed02c64ee443986cc836b43f43ea87a506d2446c298834b00620cec2a08b790fa640dc3ed86a521da190c31f84271d4e144c54085ed1b9e4abc6f086190a2a03d443981b5208d109e1548519076215045bc840515020eee3218e1921fa1f6c35287d521da17b46e792af0c323d2c07a84470ea61efa1b4ca7f069700c419d854116f243f43ea87a50c7e0c14a0a93ef06d214c488d834b15e612cc5844369a1fa1f542a08b790c7e109c19d854116f200c425990fd0faa) (ReplayFast.packedGroup 6 0x3f1c7e2857d0421039e0098fc11f86111c02580e100f63cfc02e819701cd055690e8fc707823f12073c75f25ba1dc425d846b080a10340d5404b8762004c7e080d10196372c0738fc507720ecc7268fbd01fa03dc02583571f723af47c183af1f86185c28f818d1e7e01740f782571f8e160c5d1815483df004c7e0844700f6038435092dd080a103425d81aba0fa3efa0aac255218a3eea073c3b100263f0406880e7078215f40aa8dbf1e7e3f0c07e80f71da645ec02e8fb91d7a3e0c0f786b9001e09442058fb681cf0ec40098fc101c203440658dcb1f8e3f0c1028fbd1a1e0d5c8378f3f00ba065c0d580e71f7203e475e8f830f06147c1358f0f00aa3192135c16f179a4e42073cfc31f8e033406780cb01ce3af40289331065619f47dd40e780263f047e386151f86065c02e84490cfa3eec74f80e71f6d06ae0098fc10892038407e80f71f723af47c1825700f648640d542059f86004c7e0844901c20ed472680fd01ee3ee475e8f830c2a10540f7851f23d906ae02581ef080a10347df835903560e642508f0e83df45443488fa6835709ac382855f1f4d004e07d80ff1d7a39341578d0703de3f1c07f8e4d1f0603ec75e81011f72034406780cb1b96004c1d882c11e1e06ac7de83b71f8a15f430341ab8942415c1ab83c100aa160c14c8e8c8027004c7df81ab1f85004e0808fb901f63af47c180ff1c9a07bc7e382af04ea0b0478783c51e7e1abc36e86ad10fa00cc0658dcb06ba36fc69181330222004c64382051f4d06ae7c181ef1f8e09d407081011f7203ec75e80ff1c9a0abc1608f0f078a1acc37386ad00b6033436f82c7035605940b48dc51ed10b1e0808fb904fa2b52160c6af22de05bc3828d4719063e9c10e827184e23eda157c0ff0f050a9e72682a58f06369a14cd319190d09d60c68fc284d70e6c3cd8405045b457c78741ef82023ee412b80ff1c9a03ec75e803300f63e0c0708fc30f06113c0c6827482ab39347e083b51a1e3ef2082c63f0baa1b52081c531015623b422e81ee81bf037c0aa86610cca2fcc081822d020a09fc18682070bda0f8c31590328403193418885f3206505565cb82a502aa137c16a90c911220b6415190a70d8e33da0aac201028205541358299177109ae13582a482ab08040a082a502aa09ae400803082ab05542f6826a854b0804152810317e63a8460642a585ba080408a80df0cc2040c5f98c0d0c8a19443ea87db0fa643b435290370d2e146c583429981be0a9c18b82010d021fdc0aa8737038d08061738424832717b4330866505e21a5439f86270ffe370a0aacce709d2331a082cb0709d22bc2081caa709d22a8a06fc891020a2e5c0aa8577040217940c980df020620ac08a829881bf2e5c77b84df112204142bb8b9703260b6486485e5098e037c0ab938a832705540828665054a0504376864b084e064c18b82af028646e439f87ff1b8610e2157c891172e131c2bb42a5820a22445cb857704020554332837f17720e0c32186510faa1cdc15282a7855e300a152d1b90286131a0f8c6610bda07c45c141dd8c0640320aac1550aed062616f85a5006105565cb81050bf60b52082c155020a0b1c0c481dd0fa640dc1538c99054a25ac321830d1b862fa20eed0fd193106260aa81050bca22441608155020a0774244818885330a6470a87a683bb0554082845f03ba122632e85e505f2224222fc155020a199444882c7083b43f418687d50fbe1cdc3a884c7066a09ec0a1863111510f6e2f282f886ff332c2748cea858f22441c18c990bca0b06081865d05f1064e60584e9183504160aa82c1020a4d9c18682c7130218640c985ed0af10b1e15e801885832dac2748b7682ab15dc16a8891172e03640aa82c109d22bb2160c0d9160505561bf8891172e137c86482c70cc2197c3328bf3150a0b042748aa7053a192c58385310bda370c1f187f704061e943b38f5909260552160c891172e137c86482c7150a2fcc1bf80ab02b2179433086651546192c14e81ed15e217b416083e30b1616341018c0d1eb222a40f091af0b110dfe4488b9709be432416382dd951a13a454842c78156056432e877b05460b6c0ed8de7024e0fe498b42a798560b1c61742a5854a0a9c5fb42a589d21c22135ccc909d233a211cc5310cc219946a2862b0d2907b611c826b03d908e675b897711510776596898283af0b6c3bd81c902d5064e5b984e916cd041659884e9166902e613d82e4807b18d401e81e3280100f6336865d017200f42af823d20f634f201ec0b9242203648ef91470cba18dc31a84050bc608743bc838506fe1cb49ee85710ae6017c082824d08be053c01e841d23ba19dc2fa867b0326075a082d2110ae6017c32e821d085e08e42fa85b9020a1b1433d41058c2a34dc92b8afe817318d4913865d01b2178c0f1824b1bc60b9405c83db029d029605284ca81b302ac1008dd3098e043c0ee8ecf13ce15949ae935101b2036c082821b0c25077615286691ba6131c087808501560b740ee837f0fc64c5c796925b1bdd0b7675b82650cd24e5a152cdd3098e043c042820101563d6445481dd245a1f8c857420188ea0a9410085a700610a9604480cb01ae3bc405e9317070a1222100c0ab0bc6078c445820107a23d6416e8569024a09941c2837f006200bc6888297054a22049b691d08d3b))))) (q (q (q (ReplayFast.packedGroup 6 0x10a475e8f3f00263c3c030819726aa1b648b7915f1f05012e0098f0f020e05bc01d80610fe24e4201fc451001e00fc72683df090900fe22880131e1e003c075803f0d661b9c025816502de3af4028c0af00420ff2025c451001e121c030851904ea06b201fc0eb00263c3c01a845100c2003c03383b1090900e60098f0f080a108c8af8ebc80671014206839900a23af200ad38f1a1a1b8a009c039002a372c02d801300663ef402a84a106ae04cc3d79387022213fc2f092bd283d00ce01f800f002a2db4726805b1d7a00cc071851900c23e0c7e1818d00963efc225834f082201b47b480e7173e03dc061876281ef0cb47df803907de12ec0ae819b1f760cc48888fb881cf018437e80c3a30a341a036c1690449012e009800f16da39340308dcb006201b41db8fc500960a8c04f837280db004c0308950802700fc007803916da393402d8ebd0066038c03083b1078a0f2c1df80671f823f147de86b7230a058438580f900263ee45c88fc6807f016c75e800f16da3934030821d00da3f0401f83b1077e25d420a8fbc807f01b47e0800f002a00e45b68e4d094e3f0c223803f1f7a01543d781e3168901b600780151b96114c1e2826d0a4d016e00780150072372c95185910bca016c2938fc080b70054253800f16da393402d8fbd007e111c7e1405b80b6003c01c8591080a01341ab83bf02660e74014810f1e7e3da410281f51d19016e00a800f0072164495185e516da39340308dcb22ce08f47dc8fb70a4e3f0c3928fc1088e3e0c01f80f71f7a0ee425087c91f8900fe01c80150a3201840b0938f1a1a1e3a01cc0150a3201840b2803f1d7a01340bc8f831ed2061c02d8fbd00723f0407981ad0dfa46149c7806d1c9900e602d8fbd007e3af47c181791ed2061c00a81650a3201840078dcb1076393401c80eb035a1bf48c280670762114c24284330a4d016e01f8ebd001e016c21780e680b7003c02d90651c99016e01f8ebd1f0605e47b48187002a146403081651f8203cc0d686fd230a016c6d04097880a10a4061846a80b70d5c01f8ebd1f0605e47b48187002a146403081651f8203cc0d686e7009a020c1d883b91f8a12843cd93870f9207d42638155005d00fe00a81650a3200fc7de805b1c9a3e0c04b8f69010a06ac1d8835717961e6a0d5c0e300c2369c3598fc30dce3aba073c3bd1c41025e04580150a02493202dc03f01ce3ef201fc03f01ca3e0a01fc015001e3cfc5b6803f02ca1464030800f1c9a2f5c7e08f830e461bf437d918522de490c04b8fc5080a114c3bf401580b60f1400a40fd9c9a01843d8405b9f82003c0d5805b1f7a3e0c0798015076201849c786b70e1603f40b08fc30a3e35b20b0c00f080a10542c88ebc81fb018402d8fbd271e1acc3738f8301e605945eb8ebd02f23da40c381ad0a3e3f0a02dc3bf002b3e0c07e8061002a00c40b08938802b003c0238e4d002a3ef4030816503de3f0402d8bd71d79016e0e08165001e01340bc8f6900fa061c56a807101e601840078e4d00b600e49c791890d5a1acc19686e7035a11843af824f04fa0a5c7dc41ef801e31ca07ec0151f7a003c0e08c731f81005602a80151b961ebc1ab8399080a03f47b481ef026600a40888f3f257a08161ab80611b7e0ebc3f58fbf01ba110c7e18c8509921b6492f83f3043620d20facdcb0aa64c62099d10700aa04cc3d741ef802a01541ab83990f5e141c717801500aa1ebc1ab8bca82ab1acc35f80eb00b601f42028061001e3e9c3758ddf28aa0f0475e8fb91f8e10bc6d78293089a093c1ea40fd802a03f2099c3572666413c15a40fd80aa1ebc042810f06ae2f2c02a812c802b12a407e8fc1002a10140aa401581fa3f042508fbd03821244030800f133a011c7268039271e1ab4357887d0dca0dc400a8fc30a2204cc79f41c1801e0ed40d5cb6d1c9905562508fbd001e105475e81290b2103f600783c518e501860308f8281f3105435e87750ede45440fa821d04463e9c1388fc680c3003c0308e4d1e7e04e45b68f0e80db003c036406180c21e0a07bc05b031a111c74091851b41039e1ec892c81a33db472640c3888a3efa009c44908d9003e0098fc11f86003c05fc51f1f05015e1e58a2a80970f2c3ca400f80263f047e18447001e015c7df835d00963af407b80f91c9a3ee412b81ab1f8e1dd41f09185085202fa025cfc300263f04223804b0d7a1b048c2870b03563ee407e80d11c99012e7e1800f00ae3efc1ae80cb0096393407e8fb91f06095c1288fc71f6e0f84202907b22a2457c27c8fa71e1e4fdc0e08b568097015c7df80c300263f04223804b01c2034435686b70f261c2c23584050a2d0346030804b0549015e0098fc1088e012c07387750ee6461492f916f00ae3ee407c80fd054e3af202bc04b00263f046e5825504ae09447dd8fc71f6e055475e840d22a23e9c0e081ef1f7a015c6be8e4d01a208b47c141efa35227ec25d84c902ca3ebc7b440d181a2032c1ab83c3005e0ebc2c1931882ab3edc0098fc101ee39340aa8fc51bba3e9c11e908482ab3f1c0098fc1078202fe05f8fbc81cf012c0098fc101c211ac20684071d7a3ef407c8fb904ae0552007c0131f823f0c22380e71d7a03dc07c8fb9035639347c180131f82012c070878300b61dd43b89185001e000403341ab8096004c7e08471243a) (ReplayFast.packedGroup 6 0xc4559830104fe4a1c569411b823a13bc2758ac9096a2b3207bc031156604740aa877b15aa2a2408d8ad102ba29c407b8161860208020aec11d012205543bd8a8915aa12ac5648031156604cc06c85e3158e13bc2eb8277153d055608e8091095600c4559813303c629c40aa815d0b1615742d08ad501ee0a446f4931b01be4ec4134415d9096077c04881e702aa31d40188ab303c629c4180811d09562b240998c61158e13bc2ef86670ea203dc36d415583c629c408e84ab05b612bc06f8ad500622acc09988331c2504ce08e8641036902460998a8901221dec08e4133823a06d40188ab3139a04cc56681a509da1904741803115660c4415e89cd02662b340d28303023a2b5435d85d502362b3a099c4af0239024604881331fe22b3a099c1e316a902464e6811d026602440da413380621b84559409180622acc4e687d10e9204749408a8905b6024208ecad7023a2b1c0188ab315a6174409989cd0606324a099c11d158e2b4c2e88ad7070600c400c813303a604443ea87a522362b3c1e780f7255e2b52099c11d15a62b5c1c18017159e190c70c83631b7a1b0a08ec03115ae04746208a7115aa03dc0aa411d956605744e6830302662b3456b83cf023a2b3a0aecad702ba179406c8acf0552045408887db15aa1eac569415d94e22b5c07b838315aa05562ec92af15a504ce28c895115ae2acc5668df5153d047e2e78846823b00c456b85411d1e2b542ea934b094e2b2427889cd153e2acc87e87df0ea2107407b91fc823714d42d0811b279e50045aa85e115aa29c456384af09562b34564895108ce130437f411b9512192c56a811b0062078c55980f714e20c44873411b8bda2b4a088c11521f9019626a878900c9040e18b809281fb0e3c2818bec81f3129c34640f795aa3c6455940eb8c06155c3f68543043a3ed47368fcf0a8e468482540bf860a02fa073c5a12805039675187a50f861e8c81b85d50be6487c12d923b228a4ed430d40e38a620cfa06ac1150551034600b81e30b01030e29b8568817f13cc2ef869e812f17b428385e50205024e103819320ed016e07d805a80ef17342f6915880db081c11c40678ab21292032c48d03010186266905d0751015627f8da280a343241d2404b9cc208fc7ce403f861a186201cc3a7006a0f340b582730072003c15e83cd010a021c03c8083011208c476c8e5f1fb2401c7bc80e304b200fc7a6900d031e042c72c403f81ae03541d3860c80730e9c01a83cd23b242ec06a816b04e500d63888017096232cc01c8b1d163e2b9c54183a7163212a457a803507d222ac3a08ab105fa0e5a01ac711002e12c401f856b0ce612a457a8b1f007200d425684d91616050c63c801715ce13bc3208a8313be0c1486b83d30dea045c0b88962807f12c43888017163a2c7c1d38b190bd614cc01c8a8315ce00d41b1838d07120dec57a8641007e012c4ef8b1f03fe0f9469887171615012e00b8b1d1a1613ec6b884d926da050c54d8b49156100fe57384ef06c62c7458f85eb0a662c0402583e9091a1ddc04580931156050c3da87810932045c0bd403989621c4400b8d832802178c1b1838d07120dec29a8b19007200fc23a8212809732cc58e8b1f15ce0fa42f5839f0b8100fe0458cb304062c7458f8ae715ea07ec27787b90e86106420d83e507d2119c6988b0a8073178ca008535002e2c646c18cb30482092c13d8203163a2c7c57381fb0bd643b43e1861d08ce376c5854035810e020c01a85e3049500d61188083010e42d403b88928067261c16b401599c6143467640138eb207cc08f400f9f063f0c0258fc10a3e03cc01f8ebd002a3ef40078055080a352c0b2805100723efc0098f0f06ae00cc2488f3f023a00d444c405580ca012c7e080f300723efc7e1844b031a02040098f0f00c2015479f40659e7e093c0258fc31f82147c079818d00c2003c0328fb900ce44fc37e91f9035d019e00993911e1d01960098f0f1f86012c7e0851f01e600e47df844b00ca11bc3ba913f272101960098f0f020e3f0c0258fc10a3e03cc0c6806104fa06bc37e913f22e10056028804b007e3af47e18fc10a3e00e47df8061002a2262028cfc300963f0428f80391f7e01840288fbd002a0f3472640518762012c01f8ebd1f863f0428f80f3031a018400783d901fa1bf43ba80510359016e219826d1b6101560838dec80973cfc0098f0f27220154726804b1d7a0f240224055a0ea1acc00980651e1d01460b280971a9500fe0098f0f02de016a01ccfc31f06063401f8ebd00263c3c0b7805b08a20394030800f078a01b479f86d904d645bc28c8039090500fe01f84231f823e0c7e1851f088e03cc20280551f7a018403386ad0ee24e3c2358e4d0762011201fc4571f0600fc7e080f300c2003c7e1818d0a3e02fc0d6816500a102fe37c806790fa01b47e1405580263c3c03380551d79016e0098f0f017e3f0407480131e1e00ec03080d11c9a016c7df87b31c09016e02d80c281a33db4061cfc11f7a27ec35e86d300c2004c787803b0236004c78780bf820e3cfa036c0131e1e01842478f3e80cf003c2148d4b01120d64093907e80b7004c787805580c201547e18f3f032e4d5483a86b31b4e034201fc03f1f0501567e183b1001e015483e84bb00b614a47e0405b80263c3c03084471e7e02fc2f34055880a)) (q (ReplayFast.packedGroup 6 0x5a40b880f702d202fc4a78077002e256c0a1894d12be450404b830d129201b41104169802e256c4af853100ee03dc2ea814312c616648a08643012e0d1410f894880ef03dc4a9819512be06044ac8169096a034400b895b0baa18fc34f876112aa47cc03b418181a2005c4ad80f712a613ac0ca84ab12aa12c40c0416982d2065600b895b01ee17540a180d10c7e258c2cc90fd0faa1e9428986d712b2137c2778955025206542518cbf264505a627784b512a9050e07b816905ce050a0c9c47d1291050e07b819312b2005c4ad85d5125e03440a1895527de1d244a78e1d129905a600b895b0baa050c35380d102d2258a0c9c01712b603dc0a186a712aa03440b78963096e06061be809082e3166c03b416f802e256c2ea80d102d316649a54143925e034400b895b095202440a1859d0c8603dc2ea8a25094e25620a1c963095200c44a7892f002e256c07b85d5012218fc35484b512b103f62ea80f681a3034407e84a912a903f60a1816901fa258a0b4c01701aa256a0a1c01712b603f44b186430536050c4a482fd1299050e07e89630bca005c4ad80f71c2a257a07ec4b101a1005e07e801701a300c40b44077896e024200bc017094e050c4aa80d112a613bc07b807712c619041e780fd0c1202441c18db2828700c407ec4ad002d03464af807712c60e0c00b80d101ee45049a581e520761a9c13d830701b24f7c30440d181a2258a03bc4af002f005c07e81430b4e05bc497807701ee256404885a10b16255432080df032611a41eb895c80ef0c0c03b416f81ee256400b81430b4e024423485a112ba03f42c580df12be3ab42f585330f9636ec3ae83e50a424c4c28689568287257c0b7818101b2252407b81430bc203f44aa864101be005c4a682fd0d921d04262914f06c605c20c0c0f70302064e2e6895e830324bc07b80fd12aa190400b89590302253c3548187896202420c0d0cf002d05be4ac80f701fa2554320801712a6142c2eb816f125e236c867894e82df03dc4a985d701fa255406f8017096202441b3816f0bc6257c4a4894d02e34504210416f92a603f44aa8017096202444ac88071a06255c27d936509ae23dc31c92cd1ae105a670b894e8287175c2ec895301b2252207ec4ab002d01de173894e80cf425c87e8647022a252a00bc9631af61f5403b895912c618f400b83cf00ce03f44974067861214140948dbd0626187c1568067071e120419785f50c7503f64a48d9112bd01de4b1895900ee254c07b850b0bae259c975895c80ef17844b1895901ee01dc0488801070a25741c180fc80ef167c234807712bd03f632187f90a1a255c27c85bd12bd03de07b8ac3011e03f454c40f781ee0b9c58f408f81ee2c7c17380f7163e12ac07b8b1f05b6429c07b8b1f05b60a8c434808f0cb612c4496816b02860ad40aecbe504e5050e496816b20de16aa047c11715e62b0c07b8b1f05b60a8c0478b0910d219a4338877b00a6195c2588ad512c206a42e18aff09b2043c5ee92e9028630840ee40f78c9e03dc0ae8ac302d22a640a08b111af61f4c81b817102de2bfa0b8c08f16124e0418b8aae82df005c0f18d7b0faa1cdc54084fb03762aba0b4c15d158600c42548af30c9e21a415182d9276e4eec08a8355022e04842ba8aff0cba33dc5ee92e9038616a4301927b16360d2c8e2415d811e28bc58441558bc20e4a0a1c3b1099d04ce27785668047008c1f840c78602031a08ec0250935046e0cd8dee818f1764119408f92c2031c257808e81ef023c4b040c7818e12bc58f40c7818e046c5798961058a2b0c07b8a991e6e14644338865022a04443ea87370caa2bfc9c98143155e366c17d8d6b0d5600fc12e81a7033e31a208dc0c7058a2b0c4b080f727822a62063c0c715320b1456180fd81ee2582063c0c71502129c5798501058a2b0c16d8b1f02221f5439b90ed01fa19842718aff16362abc180830d040e38dc9b181430c5e136a07ec115058a2b0c54083010ac24d2a063c2db163e0f3c16d8b1f022a129c5798b11018e202c57240c796220b6c58f81150c8635ec3ea87a521da2c6c2b78846817f12dc018408f963e27740478af3023235ec3ea87a502362c4404d8115163615bc88d87d103a64edc561408f963e023c588809b02221f543d281150c86277458d856f2236074c9db84a715860a7c584408f963e35ec1e78a81011e077c0f3863d13ba21a43ea8685017e2b942f0838f01fa031c1fc902f183d046e4ee84f1079e0e0c63f856105d903de07b81a902362c2207bc11b161203dc5798aaf023a0bec25f850d15fd0476188864b1cde19946db411b865a0af42578019163d03de188864b0c82124443388651612037c0d48db70a1a2bfc07b811b13ba0464284830325024f0c783874908261bc40ce8ae4823713ec26c848b155d03de188864b1b6e1444287877d0f0a135481b87510f3a488419c88a10a4a095c8f34091823a12bc08e80910956254407b8031156620cc5678ad50baa04cc56680df035205743d640918546047416d811b012201240b581d301ee2b3c56a81eb15a2212c9678125024219fa08dcad5023a1dec0aa8ac7023603dc56785d51512192c0188ab3106604cc56985ed21ca057617d8a9e82ab055453880f7012204743bd8a890c9600c45598833159e3d641018c6f15a5055608e877b1512) (q (ReplayFast.packedGroup 6 0x7dc2c38ebe80f301e408380eb00f6020403f8ec701ba3a2c06d814681d701e409f80dd01b6116419380eb023504fe03c810702ae357c83e88a9245a42bc015810f1ba60fea08dc1071abe01ec03f8d4300f204fc902811b11520fda09fc107027d055e03c91dd02da35e4075c0eb020e01f403d8ea902ae3aaa0b6c07924b5055e33e8ea4827f01ec03f8ecd1d9219f476240ff8cfa3b8a03cc0ff020e131c03c865d03da05642f28157049204fc1fc8995038618a209fc08100f63b6c772867d0cf205b42f6813f11a505b603e807f117a1a0c467413f861a230209dc8c91b3622e209bc4ab15d5041e05580ff826e041c25880fe826f01f4040807f1196245c48d8d8d0f761cfc6cd8aa6820f041c23184eb00fa020403d807f026e234c49388c10ba2366c20b87430e7904de03e808100f601fc67a876b22fa0264091c8bd1b36233a083c07d010201fc46288f111d636343dd873f1b3622d207fc8dd11aa238404c8ad481f3185407b40eba4b6497485740e990de192c34140e1a3be451a069c2e710d502ee87b8d8c8133020403d807f19ea36146c6408da0561db49cd408785f62a8a023c047093a021a023c0870bba193c023808d022a04443ea87a50a0a04a499181d3196102360238087043a193c1708308808f011c4e580470bba275416589c8810f037c2ee82a9022a02349db80312776074c08b8087237e0bf487e92130faa18b426a8497074e3012046c2a903fa021e08a80df00bb17749a5404782ca026c2ee8047060a04540e9934b02ca13b49db886d157604443ef875122d203da023c1650136045418285dd24de13b487e87d50f4a446c583403b863a0d0a00dc31d105d001e00282e1000e02d400284a70035001e0038087016a12a40028da9094e011c5678a130076026c2ed828a808f12a42538eb3000a08742408f9301d201ec0468f8f027634b41d986b91f2e011c8cc93011e663e547c48f8d00ba02ea046c357252d00ee567809b18bd001e00280b5094e0b8400d8087094e12a4002821d24ea3ccc7ca81971e06041c759807b1f22112c003898901c2040498080ff1f123e3471982551bd9001e7c88f331f2a065c781810700ba3acc01d80071f2603a4046840d049e026435e913f26aa04dc18c8329188d001e2db8f031f263e547598f5f000e3e42043c0b51a7e12a400280870bde034c25084a7003604ec10740d3800a0b82043c00505c202d469f808681974e2c06840b5825212a401880050952141425582e103060114043ce33002d006e0b3809b136500267e68fc9076e393a002c4a90546062405a80090956001431d835f16c5001600285ad00920fd2004c0b503c20a8c004801b194a032c04382d70bca140c1558ecb01d5032e004801b0bca140c1518de5016a070c974906d019610f410488fc80370a8c0048de5016a070c0c484ab094e0e6c06984a50246321c83680cb0906321c00d82b30b6205b2069c2a30012379404380b50ce603e40918c870566034c1c3803124060b4207cc009054613dc2828087006203e49748e4905ad03e69338faf05ad021e0c480b500120a8c6f2863b0af603e428184f7010e12ac2bd81c902633a3c09f8016810f070c02982b3134e00c4724808681f30a8c004863b0af602d401880f9094a0e4415980830112442c7248d3d010d03e600480b5031243bc01882a31bca0e6c82f80eb895603e2004c0090cda197405a82bd07560eb483d925301d612948ce9147009244cc26186a302d619dc22a82cf0896042c3e28573029e08f48ab85b922ea45fa075d253016a19b4877866b03120e6c075801b087a0e1c68e816a81d702d433690ef03120e6c32e907b0c6a0a8c20181db26c21f1415980ab0c0102d625482a305720a8c05a866b0c7617940c484ab057a347c94b8131030e0b5c6de8123006239243498005125a16b40bb83af0d9e03aa0c3cd1f215a48cc29f40b5854604c40c3889d13fa0a8c05a863b030e128429e81cd1b7e34641258247093e10dc6de92a08327407c81183b51cd5061e1518d1f016b061c0c484ab016906261518d990546062431d85e303c6227411541898c6a488c2549371031212a431a92230546064c00582cf057a01cc2df8d99098615cc0a78081233a16e422a80a522ea094c085917f0d1e110c3054193807a19742f181e326ad062625384a90c6a488c01e865d09560a8c2b6807320fa05ac15e800b0b7e0b3c0a684c30ae616e41298d99244a467429c845526a650cc0dc85b280e305ac85c8070830f0114141807082db2964048416782da059a043c2310112021c04282eb116e401a099c3c70c5a04ca057c0ad05ca02ba0c0c181126225a40d2896c83030a3c49a89e482e318fc3ec416f8b4e11d20b4c4ef1b65050e2ed87a509de0db42728a3881a3076c1264077831e1a3a036c1e30ef5019e32e90e12269005e00b895b028603dc03b806700da258c0b780d105be1a240c482b512be25741b4819281a3050c036896302de1dec4a5806702d203dc03b801712b61754068863f129e257c29886cd0cce252439f914b129905be0338169002e256c06881d325ae257a036c06702de03da033c16900da050c03b8507002e256c07b85d5100e037c0948bdb05720adc65f84ab0e32258c3ed806682d303dc00b895b0b32258c05fc59b030d01b607b801712b6) (ReplayFast.packedGroup 6 0x1dea040ca5902d604ba03fca5902d60a8c2d792bd0b6101f603e81a3034230f203ec993034a26b203dcadb06da2ba2036d2d314ed01a6229805680270004072400d8ba61c9a000c013000201b41968019001a0004036832d003201f403f81110faa1cdc04c4013800201b419680190026248408887d50e3e051c1e7888880270004036832d003201a4000806d065a006408887d50e6e004a03cc5cd0dad01b6000806d212e190c000406d908a1f54876806d18a6230400087d500f21c7c03d807f079e4edc0e9888f05fa08d42e9892680f300041e787371182020403c886e810301f403f82fd05ee0a74456407980fa01fc6ac406d8faa43b4040807f1b1a2182034c001010201fc8fb8110801b04446b28d5c8003034c422800100d221ac00684af110500360008069001a01f403f8d630dde45f46cd887480d3003403481a1100901a6006830310d601f403d80691ac605cc42b84f1017501a637a874f00d220f4940800c80d30034181886b00f601fc07b827f018e0bbc3a68335060e0b6c187400d80d22052000c06d001a21ac03c8001026e241406988cb060601f4040807b091a0e8c0d08810817712d442840b78342005a000c079001a01f4040807f016e1eec3dc873f0eaa02ec00080c109ce355c07083031b2645242e6892481c321ac06984ab118d030600680d300fa01fc09d4001801a01e44358687016e1ee43aa80bb0e861eec37b874100d2038406980c111922444000867511c90306006807910d602dc3dc875501761c54069807d0102139c6ab84d30c4a12d446388ff0606173436a40b790d6003403e808100fe02dc05d8d8d122212d46ab88fe817701f4040890d1aae129c47d40b7810201fc84980b70176363462940bb801a034c467890d12420c0c2738105124d02de3c8873f01a601f403f812310d6020403f85c9017501e6034808100fe01e43c68741105a3634418407990d60034034882500fa02046ab84ab104501b6006806901a601f404080791042209426880b70f1a206c3a0886b00d201b44148d5d105901e600680d300fa020403c8303119213443c68741119e21ac069808100fe35742e488cd0177039c42d407989da0034069807d010201ec03c88c909a21e4437b81730346203a03cc4ed001a21ac03e808100fe358c0d286ef0dea424c3a784d100f201b44849149121901e603c8336802318fc90d400d801a249c00680d30022004e03e807f1182366c4694011801a020403f873b0e8235742e4885b10d6039c492400d80d2020403f800d002220b405d8012802301f4040807f09da00446b186f30dde1d048be8d8d0133366c45e401181a621ac040807f1162233c17f87f322920c5c07f806d11990036040807f001a36343dd87b90e821bdc39f87430022004c0008098802701a4069807d00fe207c6cd882080230044435806901c2034c46286b511950046040807f1b1a1eec39f886b00d2038403e8d9b154e1ad445a400d81a621ac03480e100fa01fc41688bd119e245c6cd873b0e5212dc470800d0d6a23aa006c08100f613cc98640018b9a0044006800100fa020403d807f060613cc0c283971ae645240ba817308ca068400983748133034c034882109e6174443580e1010201ec03f8d8d01321ee446587430d0e13d46b9841921be119446c406990d6034c2578068816f0c4403e808109a21f5c9c040798622228a034c07905b601e4034807d010201ec76a811b1ee901e60348079010201ec03f832301d602dc43a889706223f7476d88c104fe3fbc132920e816f01e403480eb064601f4040807b00fe366c186873b0e7e3dec76d8e0705de1ffc0bc8f1f1f3602dc70480e9018102de03e807f1b361cf43aa8081016e229c2689313114502de03e807f1b361cf43aa873b05de1ce4398830d02ca020432580b711061344989887e816f0a7405b800100f601fc06380f901be147424882c881f341dc49340eb80fa020443b88b11196226c17e91b90e7a1d542689313119103a606388ac818301f403f80e910e901a603c80c100fe03ac07c8f8700d222c40d4880c80d301fc07c80eb00d201ec7648179020e4b3c191889b062e3f7a083c07901f201fc0758f87020e0c340ab4107910621dc0d4880881f301e403e807f01f2220c43b88751b361cdc3a48e23101103e607c808100f601fc08388b11182031c38e90370e2a34d445e410780f2030407c807d00fe0bf417a87370e921cec3a082ef0e7e04fc083814682af01f403f82fd05ea1cec177807b018e03da0a3c07b00fe249c06388ce827f020403f851d066e234c6c688ce820f020403f85d30b8e188c33340f981d601a408380f901fe046e0bc92ce81f3041c07c80fe820f0c4491540ff91360c3444b40f980f601fc16d8ec281d701a403c91c318ad036e2f980f680d301e4034821704320374016906080d301a403f807d1ee6357c03c8d7505223dbc07c8f6a80d301f403f8f7100f201a2060c07d00f601fc4658aa71106366c39d82ef018e246a034c5e91abe01f403f80691ede030428f8f5c818301f4040807f11962a9c44189171b36174c87b85c480f301e408380eb1d1601ec040807f1d8e030476d898717b1030604080eb00f6041c06080ff1dc9030603c810701d63a2c040807b0f9a3b6c040807b1d2e01fc763840b016e0304040807b0ada)))) (q (q (ReplayFast.packedGroup 6 0x1b457e8b01070643f43e990370fb61a9402a8af714ee07c4037407185b2007a036c68b08122bf202ac3cf160100ce05d84b100ee2c0425580310012024401989d315f22ae457483a9151e005c0d0836b02321d2c940403d80da2bfa019c08103c6178c758803d046e15fc2158c4500660024018812b0642416c1098199039900f607b808103c601dc038808b007a10d4388858b0b4e076465e8b190fda339432080790b9a165c3e182030172186a01ec08103c63ac40458155056a002401e80e7041500f6040808b007a178c04c805501be00c4004809100e22ae45478af710da0c4422d4099806200242d78b4a8117020404c80af0122002401880c1015a022c57440c18b161654a018afa8117190403886d70fee020405d80e70116326c5da91451859022e320846506ce05a4479827b01160f4205dc077160102be03b84b1160102b62e685d71939020603b8b010962020204cca37191e13cc520408180e201fe018800901ee2a3c55c806d250e2bf203bc07f00ee01c407b8a770bb2445a03fc30b075201f6259804c80ef01fc03e80810baa04443ef8751182601dc529890b136101f603f807105a601f41d484b30011020603f800900fa0f3c038808105a612cc4fa4081879e293c607807f02221f7c3a88043187e242c4d7407f879e01fa03ec3cf00fa01fe04d8af880fb0f3c31e81110faa1f7c3a8807d181e293c1ca8cd7277238740218c3e80fb01fc19681110fbe1d4404c807d269202045534099941229346fa893e810304443ef87511c3a2a9203fc1150c8601c403b82d314324edc0e983ba80ef17540218c4280e3274c17f8aa480df0e0c17e883e80874eec1aa8043001212a40964043a76e078c17382d90b960a8c308853b02d60d4c4da81150c76423c9ce857b008501a6254800880cf06cc68a8d2480c70cec05585e508f202f46a486cf1315018617d885480b313ec2f280ab07f20ddc21f4057812a0ffa027c27f26f9013601880090031009e27f802708f210f2020c35b06a100e62958f14806f163429781110fb61cac75c40338702030a000c0010d3500a6000875e8043000486e401f8b4600e2004c0090121002e0c0804713650026005800926c20d5c1518031003e00840148e491bce2d64017402980120d5c01882a3001600a41d79361003e00da010c2a300620084014c0dd052a0eb4421402186ae4d8400f9325003a0a8c1d785350452001402d88e6803f0a8c018816b00ce0b5c14a8098801700241ab82a30062002c29e81cb075e0a5416b400ba6c200a4012801f06ae0a8c0188021257e0e748278cf70c7641ec005814f0b7200f4894402180520d5c67b84a120f618ec08e800b0f8a44244c3815123350026151800906ba0d7c010800b0c750086004835f00420a8c039803300e218ea019c00106ba0d34015802d05460b3c68f80c90b76130c2b99109029e4d4c22a85b31c86042c0dc82b3097a0104265869902722402004c031009a00244c3807480130134018898700fe0134167803305b60a8c01882bd052a0ebc2b6804f013241bc9a28d23257a0024137805700b23d5c1db8e3880b301841db8059032e064a030ce8f1cd1016602f83b7032640947f3844f1e2a1c348c890750a92018c09a405780020af480e8e6320323d4c130844f032e005c0318798809f00c40268295075e15b403f82cf00660b6c15182bd009e015c31d85631a4609bc02c8b8900023a3c60e81931fca3fcc7e58197088e06e407a8fac80b30ed41d98c1d1ca239ac3028197088e39b40768e551e2a06e48c894330a9238fc07a92051cad013e01886a30b76130c0a683b30b720fd404086c500ee1152026c2a305ae01341d69253006d01366df83af001603749f6403380fe00c42298d1900de02640198037854618ec2c282d6806700c40198b890066114c018807f1a3201bc04c82a3006e0134027819b00b2018402d80290a7a33dc9ae4061806209b4124405988a600cc0278bd900623924026807f1a320b6c0e8802f021e4c8a027c07f006600dc0188e491a32013c02c82b31e0a07446bc936f0a0e140496a4059a4ce34e2027c04d00fe114c0188e491a3201bc04c82a3009e0acc743404f809a01fc019803708a600c47248d1900de0264151863b00c210b2026c07f006600dc22980311c92346403780990546013402780ad00b201861c8830705b60a8c01880690c7612e4960826f002e153c0308527048a172c38782d3158a277c54181a10fcd02b6018807f0546114c037809905b60acc0f380690261013e092817a809b007400f8e4903364d740ad84fb164900de151804d033600dc00e804f0636056a01bc04d03363bec22980311a3201bc04c82db054638848ad843108464c8c01b802900b602ac8898d310971016e31d853503d1013622980311c9234640378099054602ec02d80ad009a0acc782863b04de02ba056c2a305b601bc0188453013202ec02d8e4924ce00bc027932280b7114c68c82db003e07e4710805b0862449c05640bb9a463462056c11d02fa02b204cc6a324a605342dc84c3010211540c7919f0d1d02063e680a50d1d00ce037845301f60404019840124a500ce0408031054600ca040c0811a3101fe03f81bf1a3201bc0b58081854648ca03fc07f00ea0c3c02482cc80ff29640b5807f010216ac1d780d702ba) (q (ReplayFast.packedGroup 6 0x1fa46e68361054605ac31d402d805a12a415185e505722edc0558f5a8053173c298911b03a60ae47a18bb6802b0aa402684a90546002c08887d521da1e9408a80150b9e14c448a911b06c6074c7a18ae1005248449a982d680530a8c2f28f5b276e0b943688d0904ce0b5a013c4e70c86009c91b8af0804f265c03889c0802b193c00582a9022a04443ea87a5009a009c01c84a90fbe1d442f2863d002a00a42ff8a0f007619844ed93ef008d00ee50787df0ea21a143ea85410d3e05c462789b514ce242c6114029809a005423c84ff00161794014907b086d00a61df804c802b01341df864f00160134154811502221f543d28027007200a400580a3009a12a42f2864f002a370427c868d276e0b648b3803b277a058a00ac0df02221f743ae80150fa900a6005804d0952193c154811502221f543d28027007201643ee875d0bca3d6c021828501be010427c80158052283c4a1817119da00542914029801a037c08887d500524eea020c5e5050a49942208dc1008211ec346801b85b2006c18740438016074c08887df0ea21f5426a87a5022a0d8c2a685510c5a19840218495148e011e4d48c07121630e201cc3b105460af42f28405043a15040b285070156049c19982d9007211e4742836300c619740ac84dd005e0acc0d880d11eb242049b79211198a16a40238551027a26d2023c051008e4f9c4fc809c80730b641518333015600e403d83da80a33b9c73493e723a5011e76e8e311d82097c0778066807302ac28381db194d009e02684a9001604443ea87a5022a17942a080850106022444e80271726074c3e2911b102622fc48c8df511a24eec8838113209900a608b84d5221a00966038a471cee3342007c4e100c9002e005814102221f543d28115001e00a488d400f808e0094005814102221f543d28115057a150432793b706aa0b640e9827903d246c4389800f038a00e47ec85a900a217a4a054051822a3f642be8fda808f0094005814102221f543d281150052446c5c0402983a64eda012c047001605042a0804d276e0d545d4843b03d20c7c18e802508ee0b649ca84b31c15002e005807d01aa0aa408887db0d4a00a470080f680530aa408887df0ea21f6c352800b008e146402e8405009a0ec406a807d00a2023c00b80f7205a09fc2fc85f7050211ac0368771108200a203ec00b055204443ea90ed158203dc1448a9c801701442a0863d009a002c28c82a902221f5425480df0131002e537800b14da035402890fd061a1f7c3a88335010201f402e4081a58a2dd203ec05114da0c3406a90fd0fbe1d4419a804d095229d42a082a92112095c6b580f1225e113c0c687d3206e1f543d2864301fa11e4487934b010219bc00680a7004e37fc9b2802f036201f45c089150c660d941b782a1111a000203ecdc314fd0176154807d02221f7c3a887db0d4a1f5406a82a300ba2adc0a18ab480bb035407b804d076201745398e01205a0afc8b4844901e611ac131818b0ee22134014405d828629d459182be8017002c03e805d139601744e2809b011e272202ec09b02221f5402e80a5029613c4551808f82221f7c3a8830d057e023a052c09b014a13c453a40a582221f5402885410c7a02665bc86d680bb04443ea8ab709e201745958e77169d017608a805100b9002e04d811500a215040238b47154e002c6b5408b895a0132040c4e305a501461548051167200dc5f0405180fe24dc38782a902221f5415181150286043428386430f4a020415c831b022e04843078051001902060e9911b169901fe254804c80f3176c161405f879e29f2010c0790cd601fc126815300f219ac03f8247242219a410e832d0b7205ac2b9805f04a602941a491750d1e0a1c010407f80f201ec055815302d60cf45d5407b8cda19ac7ad935102fd01e603c815f0cda1974334834902a6075203cc0b302d501de3468ca480e318fc42e405983b62b8201ec0ab0062179402c8f0b1dee056401e404188e60aea01ec0cb005d00ce27c800c8027175420f400d801a2ae401e8030801b004c57c803d001a00cc0738a77060201fa01ec4b1001900ce0388a8f00820cb457d80f7228a17cc3fd86a5006600f40b08a768067003401980d908ea05bc56d858b07da0242038c00d00af12c4004404195f2004e57e8033001a015c15180130ef6075c5bd82db00824b3c08b8ae915b6074c682401380262a3c019800d0a821dec967812503ae217a020c5070bca02ac0208d4f024d015e5478013802618fc07b8a77154a2bf414e8102802703dc00985d50622192c31f8afd0bda439417d8aa48027003425584df0026003418882bd065a037c3438adb096e0c8c02b905e8027003400984ef09562ba2009c85301ee176c2028033043a192c05a807b00e2004c552863f05f61b5c36a847f0e5e45f40464071801a02fc07b406f8b2a024200cc1170a890036580806f079e2be40388afd1602003400c81110faa1e941c1911b03a62454019804d06f201ea038cb010c860034037801902221f5487687a5070600cc08f8afc80df2c0407b800d070600f44138afc80db0c541d0400d801a01b45808141006e04443ea87a5022a4edc0e9911b19c501b657d8055874e00c2006caf9154a01b4580838321fa1f54876873700aa2dbc6718207038e00c40068bc100e23382036cb010706) (ReplayFast.packedGroup 6 0x36033802107ca006402c8029006600b401e80830022004c015800c802700bc02983e680230064014803300420f94009806303a6078c0008011041a0d8c01c4011807a028c04180030032004c0188473004e00ec008801b002900f6014803300420f94001801900b2004c2f28063270634f40e981e306c6000401cc04d008d00b62f281e1015100a601083e5003217940018031005208bc23c91df0ed2054c83340298032018c013803b001e052417f80370a1a0312010c0f70032004c00180630042002c2f6802705fe1b246c78741000222ac014401181ee018c17f83170021008601d80198bca000c01880f7058a008476780ab0a0e006401c8127005a0ddc98b83e500161b2c01b4039810a044a016c03907b900660108ecb068201ac159805a8007003c001803b0032018c3e8874900ba0c0c05b8336800700b401e80190006018c00780170012190401380610352001a016c02701ee000c005803f005a0364000858f012d00fe00580091002000401f85e5015617b404b88fd0b1607b402e81f91c223d6c17c81d308f23a1405e836307ca22ba01fc00b005b010400c80230bda00b2001c02700060062008c64b21ca17b40054003802a0044001803d804a13bc007400385f60c8c01e8063002e0b846fc87ad00061f92008c323007a018c0348011007e0a4434e401185f6018c10e80d900023a2432580f702e2004487292ef0e5e1cfc2f6808c80d30c8c01e80df00d2179406c88fd05c2049c12185b11d1e3fea034c03f01ee0bec943800a80c703dc2e6800a801b1ba4006405b8ffa0932029c10f0019001e2568036800b12ac00280010952001c02180f6808f038c0054007893a12ac2538047016a01a417080631b56001a023c005095212ac03480310b6200fc148820b1fd9001e00284ab000e129c03b4005895612a4034820b095212ac00284a71b2e011c50f4005893e12a403685e1071e00146408c6126f1001603784a9125a1554158806d0956014c15981e303be05ac02d800480df12a4255838b00db12ac24e8129095201a42538481008e0b840318f9280cf1904007406580de03da027c4690121010e2cd8090801b136c006403987f20032016c04f061a18843158092805316d402f40138052129c0094029807613c40074013805a002c2f680df095200c4004806500864bc40098028805b00e4276802c802713b400940658062018a000c0011625018e000816680bf000458c405d80020512028c001037901360008514808f00040c8404380024a52020c001047500fe0008912807b00045ca403b8002277a01cc00114d100de0008b0a805b0004678402980022f1a013c001156100960008ae680470004541401980022b1200ac0011535004e00089fe801f000457a400b80022c72002c4a90b5e3162000c07f000a0004005801510b2275c5548aed0c86425c3ea801900260bec17e8abd14f6003c006916d0079004e002851901be004a00cc00115be001432190970fb61a9402680f71956119c95683a716190056002851901be0f3c0118a6d002a008c6bd87db0d4a002c00c804d0cc600942f0850710020e14555838301ee0bcc5564025800a35ec3ed86a5009a2a8407b8467255a0e9c5554023801600641e780230cc60bf40128a7301ee35ec3ed86a5009a001423392ad074e017a012cd7b0fb61a941e7804d0bc2141c400838514fa0e0c07b82f314fd008e32183cf000a146406f83830ac2194a00cc3cf000a146406f8b15138a005600a9116801700040b2800b162a0bfc1e78aa88017001428c80df0002002c55483cf222e29b400ac5d901ed002e07b80050a32037c00580138ade445a005c0050016146406f91170bae004c400804c8017001428c80df0002002c586805f0c86305a005c0050c8a164c0058a248027000456f83cf16bd002e2b783cf0ac10016026800101ee022c58183cf14f2176425480df222e0bf4553400185520004002800a80030aa40058015022a150465581110faa1e940098001004a009c2a581d302ee193c00c84d505460ccc991855b0046045c886800d0cba1a4c5fe803717f1009e00c80150a622b8a000c01302221f4c81b87d521da1a1400a85410c7a32ac012864300322b8c000869f05f630c46e182e30d61000608a81110faa1e9448a836506de446c32187d3206e43b400a8633036e0a840008c311b860ba4358400182221f7c3a887d3206e0454854934923fa00fc54a844f01e2063412b88ef0001006608887d509aa1e9408a864f0266006403c4025802a004c9db93bb022e0a8c08a8541195604443ea87a503a6152c29684d519ee443400640138026005456c4013804a005401382a30016004c08887d50f4a04540148021276e074c2a5852d0c7500a60438ab6804f0a8c012800b0666005400981110faa43b43d28685022a18f477985130dae003457582c51a162bc448a911b081e074c97f855b074a089a012c015002604443ea87a5022a18f40bb81d3223600946aa86d6804b00540bb811502221f543d281d32236199401240158552005402684a9001604540168039176e4eec08887d50f4a43b4151837700521a142f2803b08f237fc006802713b500ee00582a9022a04443ea87a521da0a8c02684a9002a0ddc014802d00722edc9dd863d01be00ea01cc3770bca141c05593170142))) (q (ReplayFast.packedGroup 4 0x6600280df00ca004400acaab003e2c14009c2fb0025003e00280f70016008c001800f0012037c008801516fe00640098a78803309fc6f58e12802b001401480150032006c01085f10049003600e800c8003039c000401180222a12015c011157900a60088ab6804f0044191402580222b02011c011052100860088aba803f004455f401d8cb2000200dc01114dd00660088a9c802b00445434013809e0a32006c00100ae0032008c2e70001003e0188322801b005c00082e70646003439087e4801b0004183800d0d120d1a006ca850017015c0004009895e0002003c045001200c419180490c3e24b40398075012a13f4002801d019e03340ad8109042a001c75a88e31389001e04f81cf064a2c8408c80b0800712c4000c005004e03dc0068007001617b4007800300220002001c0030c220b649db8031000e007c3018fdb1c0601440ae400f81ee002c2f680030062003c1d3805e80230044011400f8c92009c006800700c6008c007801505fa19042fe401185fa0faa006c003058a037a003c003006203dc031800d004a004400a864b000e00040f185b5058a00d402f80370b1617cc23387a1062e009a003c0030062001c007800d004a0db407b846704b6017c02a80028023003c006802500064edc0f180012776045c0e98d050015) (q (ReplayFast.packedGroup 1 0x3c00580270006001c00480df002a0004008804b00862c0c01580131551005607b800b0006002400c80270022005406d8603202d005600280df0029) (ReplayFast.packedGroup 0 0x3400b800501ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35945 : (runProg 6 (evenMask 217) (s35945,get4 s35945 0) p35945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h80 h84 h90 h93 h94 h99 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u105 := (R u108 (R u107 (R u99 Z2217 99) 107) 108)
  have u111 := (R u108 (R u107 (R u99 Z2220 99) 107) 108)
  have u123 := (R u108 (R u107 (R u99 Z2223 99) 107) 108)
  have u75 := (R u108 (R u107 (R u99 Z2224 99) 107) 108)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35945 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3914,(R Z7743 u28 28),(R u1 Z4 1)⟩,⟨(R Z969 u67 67),(R Z4966 u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1922 u117 117),(R Z5544 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2848,(R (R Z6560 u28 28) u111 111),Z2848,Z2848⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4224,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1202,(R (R (R Z5070 u20 20) u84 84) u120 120),Z1202,Z1202⟩,⟨(R Z2077 u120 120),Z5696,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6893,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4580 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 Z1515 62),(R (R Z5170 u20 20) u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2390 126),(R Z5864 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3488,(R Z7070 u80 80),Z3488,Z3488⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4813 u76 76) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1746,(R (R Z5307 u117 117) u120 120),Z1746,Z1746⟩,⟨(R u99 Z2649 99),(R Z6228 u75 75),(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3710,(R Z7409 u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4071,(R Z7834 u111 111),(R u65 Z23 65)⟩,⟨Z1078,(R Z4988 u120 120),Z1078,Z1078⟩,⟨Z1953,(R (R Z5577 u93 93) u117 117),Z1953,Z1953⟩,⟨(R u57 Z2933 57),Z6688,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z288,Z4332,Z288,Z288⟩,⟨(R u57 Z1254 57),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2177 108),Z5732,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3328,Z6921,Z3328,Z3328⟩⟩,⟨⟨(R u90 Z472 90),(R Z4679 u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1600 u93 93),(R Z5208 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2475 u44 44) u64 64),Z5984,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3531,Z7140,Z3531,Z3531⟩⟩,⟨⟨Z770,(R (R Z4846 u76 76) u120 120),Z770,Z770⟩,⟨(R u107 (R u99 Z1793 99) 107),(R Z5440 u120 120),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨Z2694,(R Z6296 u80 80),Z2694,Z2694⟩,⟨Z3763,(R Z7477 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4133 u20 20) u84 84) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1115,Z5013,Z1115,Z1115⟩,⟨Z1976,(R Z5628 u117 117),Z1976,Z1976⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6783 u28 28) u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4411 u93 93) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1358,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1358,Z1358⟩,⟨Z2302,(R Z5770 u117 117),Z2302,Z2302⟩,⟨Z3380,Z6969,Z3380,Z3380⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4745 u76 76),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1650,Z5236,Z1650,Z1650⟩,⟨Z2560,Z6052,Z2560,Z2560⟩,⟨Z3609,(R Z7218 u75 75),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1847 99),(R Z5485 u120 120),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2740 u61 61),Z6384,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3826,(R Z7592 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4175 u20 20) u84 84) u117 117),Z141,Z141⟩,⟨(R u7 Z1148 7),(R Z5044 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2038,Z5664,Z2038,Z2038⟩,⟨(R u62 Z3191 62),Z6854,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z334,(R Z4499 u117 117),Z334,Z334⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5143 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2351 62),(R Z5829 u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3430,Z7014,Z3430,Z3430⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1704 65),(R Z5265 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2605,Z6136,Z2605,Z2605⟩,⟨Z3663,(R Z7298 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u90 Z907 90),Z4922,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1863,(R (R Z5518 u93 93) u120 120),Z1863,Z1863⟩,⟨(R u126 Z2815 126),Z6476,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3866,Z7658,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3983 u76 76),(R Z7761 u28 28),(R u1 Z10 1)⟩,⟨Z1038,(R Z4971 u93 93),Z1038,Z1038⟩,⟨Z1926,(R (R Z5548 u93 93) u120 120),Z1926,Z1926⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6580,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4239 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1207 u20 20),(R (R Z5090 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2081 u120 120),(R (R Z5702 u117 117) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3303 126),Z6899,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4627,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1554,(R (R (R Z5175 u20 20) u84 84) u120 120),Z1554,Z1554⟩,⟨Z2396,(R Z5886 u75 75),Z2396,Z2396⟩,⟨Z3500,Z7083,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4819 u76 76) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1752,(R Z5420 u93 93),Z1752,Z1752⟩,⟨(R Z2661 u123 123),Z6244,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3735,(R (R Z7434 u28 28) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4099,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1086,Z4994,Z1086,Z1086⟩,⟨Z1957,Z5596,Z1957,Z1957⟩,⟨(R u57 Z2940 57),Z6713,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z292,Z4344,Z292,Z292⟩,⟨(R u121 Z1276 121),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z5739 u117 117),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3339,(R Z6929 u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4712 u117 117) u120 120),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1604 u127 127),Z5215,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u108 Z2497 108),Z6000,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3548,Z7158,Z3548,Z3548⟩⟩,⟨⟨Z777,(R (R Z4864 u76 76) u117 117),Z777,Z777⟩,⟨(R u107 (R u99 Z1802 99) 107),Z5446,(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6309 u28 28) u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3780,Z7503,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4143 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1126 u94 94),(R Z5018 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1987 7),(R Z5635 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6795,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4439,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1364 u28 28),(R (R Z5128 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,(R Z5776 u120 120),Z2310,Z2310⟩,⟨Z3386,(R Z6979 u111 111),Z3386,Z3386⟩⟩,⟨⟨Z609,(R (R (R Z4751 u20 20) u76 76) u84 84),Z609,Z609⟩,⟨(R (R Z1656 u80 80) u94 94),Z5241,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2581,Z6068,Z2581,Z2581⟩,⟨Z3615,(R (R Z7248 u28 28) u75 75),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1851 99),(R Z5495 u117 117),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2745 u61 61),Z6408,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3830,Z7607,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4180 u20 20) u84 84) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1163 71),(R Z5054 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2047,Z5670,Z2047,Z2047⟩,⟨(R u126 Z3195 126),Z6876,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4528,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1458,(R (R Z5149 u20 20) u84 84),Z1458,Z1458⟩,⟨(R u62 Z2360 62),(R Z5840 u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3445,(R Z7037 u75 75),Z3445,Z3445⟩⟩,⟨⟨Z654,(R Z4771 u76 76),Z654,Z654⟩,⟨Z1724,(R Z5274 u120 120),Z1724,Z1724⟩,⟨(R Z2611 u122 122),Z6168,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3670,(R Z7322 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R Z913 u84 84),Z4927,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1879,(R Z5524 u93 93),Z1879,Z1879⟩,⟨Z2825,(R Z6496 u28 28),Z2825,Z2825⟩,⟨Z3875,Z7687,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4023 u76 76),Z7774,(R u1 Z14 1)⟩,⟨Z1047,(R (R Z4976 u93 93) u120 120),Z1047,Z1047⟩,⟨Z1931,(R (R Z5562 u93 93) u117 117),Z1931,Z1931⟩,⟨Z2884,Z6600,Z2884,Z2884⟩⟩,⟨⟨Z264,(R Z4244 u120 120),Z264,Z264⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5095 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2136,Z5710,Z2136,Z2136⟩,⟨Z3318,(R Z6905 u75 75),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z421 65),(R Z4639 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u63 Z1560 63),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u63 Z2411 63),(R Z5942 u111 111),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3506,Z7098,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z719 7),(R Z4826 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,(R (R Z5427 u93 93) u117 117),Z1756,Z1756⟩,⟨Z2669,(R Z6256 u28 28),Z2669,Z2669⟩,⟨Z3741,(R (R Z7447 u28 28) u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z35,(R Z4111 u120 120),Z35,Z35⟩,⟨Z1098,(R Z4999 u120 120),Z1098,Z1098⟩,⟨Z1965,(R Z5605 u120 120),Z1965,Z1965⟩,⟨(R u57 Z2947 57),Z6729,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z296,(R Z4371 u93 93),Z296,Z296⟩,⟨(R u90 Z1322 90),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R (R Z5747 u117 117) u120 120),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3353,(R Z6934 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z514,(R Z4734 u76 76),Z514,Z514⟩,⟨Z1614,(R Z5225 u93 93),Z1614,Z1614⟩,⟨(R u57 Z2512 57),Z6024,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3575,(R (R Z7178 u28 28) u75 75),Z3575,Z3575⟩⟩,⟨⟨Z811,(R (R Z4880 u76 76) u120 120),Z811,Z811⟩,⟨Z1818,(R Z5451 u120 120),Z1818,Z1818⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6332 u80 80),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3801,Z7534,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4151 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R Z5032 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),(R (R Z5647 u117 117) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6816,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4456 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1389 u123 123),(R (R Z5133 u20 20) u84 84),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2319 u61 61),(R (R Z5783 u117 117) u120 120),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3413,Z6990,Z3413,Z3413⟩⟩,⟨⟨Z621,(R (R (R Z4756 u20 20) u76 76) u84 84),Z621,Z621⟩,⟨(R u1 Z1668 1),Z5245,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2586,Z6100,Z2586,Z2586⟩,⟨Z3619,(R Z7263 u75 75),Z3619,Z3619⟩⟩,⟨⟨Z859,(R (R Z4911 u20 20) u84 84),Z859,Z859⟩,⟨(R u108 Z1855 108),(R Z5509 u93 93),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u62 Z2780 62),Z6432,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3854,Z7634,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4196,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1171 71),(R (R Z5061 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2055,Z5685,Z2055,Z2055⟩,⟨(R u126 Z3202 126),Z6885,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4543 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1469 u61 61),(R (R (R Z5153 u20 20) u84 84) u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 Z2367 62),(R Z5850 u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3452,(R Z7053 u80 80),Z3452,Z3452⟩⟩,⟨⟨Z675,(R (R Z4780 u76 76) u117 117),Z675,Z675⟩,⟨Z1734,Z5292,Z1734,Z1734⟩,⟨Z2626,(R Z6184 u75 75),Z2626,Z2626⟩,⟨Z3689,(R Z7340 u111 111),Z3689,Z3689⟩⟩,⟨⟨(R Z940 u20 20),(R Z4934 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1894,(R (R Z5529 u93 93) u120 120),Z1894,Z1894⟩,⟨Z2829,Z6512,Z2829,Z2829⟩,⟨Z3879,(R Z7702 u111 111),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4056,(R Z7809 u111 111),(R u1 Z18 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4983,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1949,(R (R Z5569 u93 93) u120 120),Z1949,Z1949⟩,⟨(R Z2899 u64 64),Z6668,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z270,(R Z4316 u93 93),Z270,Z270⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5099 u20 20) u84 84) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2161,Z5715,Z2161,Z2161⟩,⟨Z3323,(R Z6915 u75 75),Z3323,Z3323⟩⟩,⟨⟨Z453,(R Z4660 u117 117),Z453,Z453⟩,⟨(R u63 Z1571 63),(R (R Z5185 u20 20) u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2454,Z5968,Z2454,Z2454⟩,⟨Z3522,(R Z7128 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z725 7),(R Z4836 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1760,Z5432,Z1760,Z1760⟩,⟨Z2677,Z6276,Z2677,Z2677⟩,⟨Z3757,(R (R Z7452 u28 28) u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4123 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,Z5005,Z1105,Z1105⟩,⟨Z1972,(R Z5613 u117 117),Z1972,Z1972⟩,⟨(R u121 Z2962 121),(R Z6759 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4391 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5119 u20 20) u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5764 u117 117),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3372,Z6950,Z3372,Z3372⟩⟩,⟨⟨Z547,(R Z4739 u76 76),Z547,Z547⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5230 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2542 121),(R Z6036 u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,(R Z7204 u75 75),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z823 1),(R Z4887 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1837,Z5467,Z1837,Z1837⟩,⟨Z2729,Z6356,Z2729,Z2729⟩,⟨Z3808,(R Z7578 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4168 u20 20) u84 84),Z87,Z87⟩,⟨(R u7 Z1141 7),(R Z5038 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z5657,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u108 Z3117 108),(R Z6839 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u71 Z330 71),Z4475,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1421 90),(R (R Z5138 u20 20) u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2344 u105 105) u111 111),(R Z5819 u117 117),(R (R Z2344 u105 105) u111 111),(R (R Z2344 u105 105) u111 111)⟩,⟨Z3424,(R Z6999 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z632,(R (R (R Z4761 u20 20) u76 76) u84 84),Z632,Z632⟩,⟨(R u65 Z1692 65),Z5256,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,Z6120,Z2596,Z2596⟩,⟨Z3637,(R Z7293 u80 80),Z3637,Z3637⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z4916 u20 20) u84 84),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u108 Z1859 108),(R Z5514 u93 93),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u62 Z2787 62),Z6452,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3861,(R Z7650 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z194,Z4212,Z194,Z194⟩,⟨Z1177,(R (R Z5066 u20 20) u84 84),Z1177,Z1177⟩,⟨Z2067,Z5691,Z2067,Z2067⟩,⟨(R u63 Z3229 63),Z6889,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4572,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1473 u61 61),(R (R Z5166 u20 20) u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2382 126),(R (R Z5857 u117 117) u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3469,(R Z7058 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z683,(R Z4801 u76 76),Z683,Z683⟩,⟨Z1740,(R Z5299 u117 117),Z1740,Z1740⟩,⟨(R u99 Z2642 99),(R Z6200 u75 75),(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3696,(R Z7360 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z958,Z4955,Z958,Z958⟩,⟨Z1902,(R Z5537 u93 93),Z1902,Z1902⟩,⟨(R u63 Z2834 63),(R Z6533 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3883,(R Z7736 u28 28),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3976 u76 76),(R Z7746 u28 28),(R u1 Z5 1)⟩,⟨Z1023,(R Z4967 u93 93),Z1023,Z1023⟩,⟨(R Z1923 u117 117),(R Z5545 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6568 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4227,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1203 u20 20),(R (R Z5071 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2078,(R Z5698 u117 117),Z2078,Z2078⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6895,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z386 u80 80),Z4584,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u62 Z1516 62),(R (R Z5172 u20 20) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2391 126),(R Z5866 u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3489,(R (R Z7072 u28 28) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4814 u76 76) u93 93),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1749,(R Z5308 u117 117),Z1749,Z1749⟩,⟨(R u99 Z2651 99),(R Z6232 u75 75),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3713,(R (R Z7413 u28 28) u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4083,(R Z7846 u111 111),(R u65 Z28 65)⟩,⟨Z1079,Z4989,Z1079,Z1079⟩,⟨Z1954,(R (R (R Z5581 u93 93) u117 117) u120 120),Z1954,Z1954⟩,⟨(R u57 Z2935 57),(R Z6704 u111 111),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z289,Z4339,Z289,Z289⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2180,(R Z5734 u117 117),Z2180,Z2180⟩,⟨Z3331,(R Z6922 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u90 Z476 90),(R Z4681 u120 120),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5209,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2477 u44 44) u64 64),Z5988,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3545,Z7146,Z3545,Z3545⟩⟩,⟨⟨Z771,(R Z4852 u76 76),Z771,Z771⟩,⟨(R u99 Z1794 99),Z5441,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2695,(R Z6300 u80 80),Z2695,Z2695⟩,⟨Z3775,(R Z7481 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4136 u20 20) u84 84) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1118,Z5014,Z1118,Z1118⟩,⟨Z1977,(R Z5629 u120 120),Z1977,Z1977⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6788 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4416 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1359,(R (R (R Z5124 u20 20) u84 84) u120 120),Z1359,Z1359⟩,⟨Z2304,(R Z5771 u120 120),Z2304,Z2304⟩,⟨Z3382,(R Z6972 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z599,(R (R Z4747 u76 76) u117 117),Z599,Z599⟩,⟨(R (R Z1653 u80 80) u94 94),Z5237,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2566,Z6056,Z2566,Z2566⟩,⟨Z3611,(R Z7225 u75 75),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4899 u76 76) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1848 99),Z5488,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2741 u61 61),(R Z6392 u111 111),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3827,(R (R Z7594 u28 28) u111 111),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z4176 u20 20) u84 84) u117 117),Z159,Z159⟩,⟨(R u7 Z1149 7),(R Z5047 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2041,Z5666,Z2041,Z2041⟩,⟨(R u62 Z3192 62),Z6858,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4516,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1449,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1449,Z1449⟩,⟨(R u62 Z2354 62),(R (R Z5832 u117 117) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3437,(R Z7024 u111 111),Z3437,Z3437⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4766 u20 20) u76 76) u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1712,Z5266,Z1712,Z1712⟩,⟨(R Z2607 u122 122),Z6148,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3665,(R Z7305 u80 80),Z3665,Z3665⟩⟩,⟨⟨(R u90 Z908 90),(R Z4923 u93 93),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u108 Z1864 108),(R Z5519 u93 93),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u126 Z2816 126),(R Z6484 u111 111),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3868,Z7659,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3984 u76 76),(R Z7762 u28 28),(R u1 Z11 1)⟩,⟨Z1041,(R Z4973 u93 93),Z1041,Z1041⟩,⟨Z1927,(R Z5549 u93 93),Z1927,Z1927⟩,⟨(R (R Z2876 u120 120) u127 127),Z6584,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z247,(R Z4240 u117 117),Z247,Z247⟩,⟨Z1210,(R (R Z5091 u20 20) u84 84),Z1210,Z1210⟩,⟨(R Z2082 u120 120),(R Z5703 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3306 126),Z6900,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4632,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1556,(R (R Z5176 u20 20) u84 84),Z1556,Z1556⟩,⟨Z2403,Z5906,Z2403,Z2403⟩,⟨Z3501,Z7084,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4820 u76 76) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1753,(R Z5421 u93 93),Z1753,Z1753⟩,⟨Z2666,Z6245,Z2666,Z2666⟩,⟨Z3737,(R Z7442 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1087,Z4995,Z1087,Z1087⟩,⟨Z1961,Z5598,Z1961,Z1961⟩,⟨(R u57 Z2941 57),Z6717,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z293,(R Z4356 u117 117),Z293,Z293⟩,⟨(R u121 Z1277 121),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5740 u120 120),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3341,Z6931,Z3341,Z3341⟩⟩,⟨⟨(R u90 Z486 90),(R Z4716 u117 117),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5222 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2504 u80 80) u111 111),Z6008,(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,⟨Z3550,Z7165,Z3550,Z3550⟩⟩,⟨⟨Z779,(R (R Z4865 u76 76) u120 120),Z779,Z779⟩,⟨(R u107 (R u99 Z1805 99) 107),Z5447,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6312 u28 28) u80 80),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3782,Z7510,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4144 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1127 u94 94),Z5019,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1992 7),Z5636,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6804,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4443,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1365 u28 28),(R (R Z5130 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2313,Z5777,Z2313,Z2313⟩,⟨Z3388,Z6980,Z3388,Z3388⟩⟩,⟨⟨Z615,(R (R (R Z4753 u20 20) u76 76) u84 84),Z615,Z615⟩,⟨(R (R Z1658 u80 80) u94 94),Z5242,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2582,Z6080,Z2582,Z2582⟩,⟨Z3616,(R (R Z7252 u28 28) u75 75),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4908 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 (R u99 Z1852 99) 108),(R Z5496 u120 120),(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,⟨Z2772,(R Z6412 u28 28),Z2772,Z2772⟩,⟨Z3831,Z7610,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4183 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1165 71),(R (R Z5058 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2052,Z5681,Z2052,Z2052⟩,⟨(R u126 Z3197 126),(R Z6881 u111 111),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4539 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1459,(R (R Z5150 u20 20) u84 84),Z1459,Z1459⟩,⟨(R u62 Z2362 62),Z5841,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3446,(R (R Z7043 u28 28) u75 75),Z3446,Z3446⟩⟩,⟨⟨Z656,(R Z4773 u76 76),Z656,Z656⟩,⟨Z1726,Z5275,Z1726,Z1726⟩,⟨(R Z2612 u122 122),(R Z6172 u75 75),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3671,Z7332,Z3671,Z3671⟩⟩,⟨⟨Z917,Z4929,Z917,Z917⟩,⟨Z1885,(R Z5525 u93 93),Z1885,Z1885⟩,⟨Z2826,Z6497,Z2826,Z2826⟩,⟨Z3876,(R Z7692 u28 28),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4036 u76 76) u117 117),Z7785,(R u1 Z15 1)⟩,⟨Z1049,Z4979,Z1049,Z1049⟩,⟨Z1936,(R (R Z5563 u93 93) u120 120),Z1936,Z1936⟩,⟨Z2885,Z6628,Z2885,Z2885⟩⟩,⟨⟨Z267,Z4248,Z267,Z267⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5096 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2141,Z5711,Z2141,Z2141⟩,⟨Z3319,(R Z6906 u75 75),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z430 65),(R Z4640 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 Z1562 63),(R (R Z5181 u20 20) u84 84),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u63 Z2415 63),Z5956,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3517,Z7107,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z720 7),(R Z4830 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,(R (R Z5428 u93 93) u120 120),Z1757,Z1757⟩,⟨Z2671,Z6260,Z2671,Z2671⟩,⟨Z3750,(R (R Z7448 u28 28) u80 80),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4112 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1100,Z5000,Z1100,Z1100⟩,⟨Z1966,Z5609,Z1966,Z1966⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6738 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z297,(R Z4377 u93 93),Z297,Z297⟩,⟨(R u90 Z1328 90),(R (R Z5115 u20 20) u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2279 108),(R Z5748 u117 117),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3355,(R (R Z6936 u28 28) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R Z515 u43 43),(R Z4736 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1620,(R Z5227 u93 93),Z1620,Z1620⟩,⟨(R u57 Z2518 57),Z6028,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,(R (R (R Z7192 u28 28) u75 75) u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z814 1),(R Z4883 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1830,Z5452,Z1830,Z1830⟩,⟨Z2722,(R (R Z6340 u80 80) u111 111),Z2722,Z2722⟩,⟨Z3803,Z7559,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4157 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),(R Z5033 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5653,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6818,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4459 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1390 u75 75) u123 123),(R (R (R Z5134 u20 20) u84 84) u117 117),(R (R Z1390 u75 75) u123 123),(R (R Z1390 u75 75) u123 123)⟩,⟨(R Z2320 u61 61),(R Z5784 u117 117),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3415,(R Z6993 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z623,(R (R (R Z4757 u20 20) u76 76) u84 84),Z623,Z623⟩,⟨(R u1 Z1677 1),Z5252,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2589,(R Z6104 u75 75),Z2589,Z2589⟩,⟨Z3620,(R Z7267 u75 75),Z3620,Z3620⟩⟩,⟨⟨Z864,(R (R Z4913 u20 20) u84 84),Z864,Z864⟩,⟨Z1856,(R Z5510 u93 93),Z1856,Z1856⟩,⟨(R u62 Z2781 62),(R Z6440 u111 111),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3858,Z7641,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4197 u93 93),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1172 71),(R (R Z5062 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2057,Z5687,Z2057,Z2057⟩,⟨(R u126 Z3207 126),(R Z6886 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4548,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1470 u61 61),(R (R (R Z5154 u20 20) u84 84) u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u62 Z2368 62),(R Z5853 u117 117),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3455,Z7054,Z3455,Z3455⟩⟩,⟨⟨Z676,(R (R Z4781 u76 76) u120 120),Z676,Z676⟩,⟨Z1735,(R Z5294 u117 117),Z1735,Z1735⟩,⟨Z2631,(R Z6188 u75 75),Z2631,Z2631⟩,⟨Z3690,Z7342,Z3690,Z3690⟩⟩,⟨⟨(R Z941 u20 20),(R Z4952 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1895,(R Z5530 u93 93),Z1895,Z1895⟩,⟨(R u63 Z2830 63),Z6516,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3880,Z7710,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4063,Z7810,(R u65 Z20 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4984,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1950,(R Z5570 u93 93),Z1950,Z1950⟩,⟨(R Z2900 u64 64),Z6672,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z271,Z4319,Z271,Z271⟩,⟨Z1235,(R (R Z5100 u20 20) u84 84),Z1235,Z1235⟩,⟨(R Z2162 u44 44),Z5727,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3324,Z6918,Z3324,Z3324⟩⟩,⟨⟨(R Z461 u26 26),(R Z4663 u120 120),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1574,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z1574,Z1574⟩,⟨Z2456,(R Z5972 u80 80),Z2456,Z2456⟩,⟨Z3524,(R Z7132 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z745 71),(R Z4838 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1761,Z5433,Z1761,Z1761⟩,⟨Z2678,(R Z6284 u111 111),Z2678,Z2678⟩,⟨Z3758,(R Z7455 u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4124 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1106,Z5006,Z1106,Z1106⟩,⟨Z1973,(R Z5614 u120 120),Z1973,Z1973⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u123 123),(R Z6762 u75 75),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u123 123),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u123 123)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4392 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5120 u20 20) u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2295,(R Z5765 u120 120),Z2295,Z2295⟩,⟨Z3373,Z6957,Z3373,Z3373⟩⟩,⟨⟨Z548,(R Z4740 u76 76),Z548,Z548⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5231 u93 93) u117 117),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u121 Z2547 121),Z6040,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,(R Z7206 u75 75),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4890 u76 76) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1839 u35 35) u44 44),(R Z5469 u117 117),(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨Z2731,Z6360,Z2731,Z2731⟩,⟨Z3809,(R Z7588 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4171 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5039 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5659 u117 117),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R Z3119 u122 122) u123 123),(R Z6840 u28 28),(R (R Z3119 u122 122) u123 123),(R (R Z3119 u122 122) u123 123)⟩⟩,⟨⟨(R u71 Z331 71),Z4484,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1424 90),(R (R Z5140 u20 20) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2346 u105 105),(R Z5820 u120 120),(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3425,Z7003,Z3425,Z3425⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4762 u20 20) u76 76) u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1695 65),Z5260,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2598,Z6124,Z2598,Z2598⟩,⟨Z3653,(R Z7294 u80 80),Z3653,Z3653⟩⟩,⟨⟨(R u90 Z895 90),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1860,(R Z5515 u93 93),Z1860,Z1860⟩,⟨(R u62 Z2789 62),(R Z6456 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3862,(R Z7651 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4216,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R (R Z5067 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2069,Z5693,Z2069,Z2069⟩,⟨(R u63 Z3230 63),Z6890,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4575 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 Z1504 62),(R (R Z5167 u20 20) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2384 126),(R Z5858 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3470,Z7059,Z3470,Z3470⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4809 u76 76) u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1741,(R Z5300 u120 120),Z1741,Z1741⟩,⟨Z2643,(R Z6212 u75 75),Z2643,Z2643⟩,⟨Z3706,Z7364,Z3706,Z3706⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z4958,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1919,(R (R Z5538 u93 93) u117 117),Z1919,Z1919⟩,⟨(R u63 Z2836 63),(R Z6548 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3884,(R Z7739 u28 28),Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z7754 u28 28),(R u1 Z6 1)⟩,⟨Z1027,(R Z4968 u93 93),Z1027,Z1027⟩,⟨Z1924,(R Z5546 u93 93),Z1924,Z1924⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6572,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4228,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1205 u20 20),(R (R (R Z5088 u20 20) u84 84) u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2079 u120 120),(R Z5699 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6896,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z387,Z4623,Z387,Z387⟩,⟨(R u62 Z1520 62),(R (R Z5173 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2393 126),(R (R Z5869 u117 117) u120 120),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3491,(R Z7073 u80 80),Z3491,Z3491⟩⟩,⟨⟨Z705,(R (R Z4815 u76 76) u93 93),Z705,Z705⟩,⟨Z1750,(R Z5418 u93 93),Z1750,Z1750⟩,⟨(R u99 Z2655 99),(R Z6236 u80 80),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3715,(R Z7421 u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4091,Z7848,(R u65 Z29 65)⟩,⟨Z1081,Z4991,Z1081,Z1081⟩,⟨Z1955,(R Z5594 u117 117),Z1955,Z1955⟩,⟨(R u57 Z2936 57),(R Z6708 u111 111),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z290,Z4340,Z290,Z290⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2187 u105 105) u122 122),(R Z5735 u120 120),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,⟨Z3335,Z6923,Z3335,Z3335⟩⟩,⟨⟨(R u90 Z483 90),(R Z4683 u120 120),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5210,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5992 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3546,Z7147,Z3546,Z3546⟩⟩,⟨⟨Z774,(R (R Z4855 u76 76) u117 117),Z774,Z774⟩,⟨(R u99 Z1797 99),Z5443,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2700,(R Z6304 u80 80),Z2700,Z2700⟩,⟨Z3776,(R (R Z7486 u80 80) u111 111),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4139 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1123 u94 94),Z5015,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1981 7),Z5632,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),(R Z6791 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4427,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1361,(R (R Z5125 u20 20) u84 84),Z1361,Z1361⟩,⟨Z2306,Z5772,Z2306,Z2306⟩,⟨Z3384,Z6973,Z3384,Z3384⟩⟩,⟨⟨Z605,(R (R Z4748 u76 76) u120 120),Z605,Z605⟩,⟨(R Z1654 u94 94),Z5239,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2572,Z6060,Z2572,Z2572⟩,⟨Z3613,(R Z7227 u75 75),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4904 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 (R u99 Z1849 99) 108),(R Z5491 u120 120),(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨(R Z2743 u61 61),Z6400,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3828,(R Z7595 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4177 u20 20) u84 84) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1158 71),(R Z5048 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2042,(R Z5668 u117 117),Z2042,Z2042⟩,⟨(R u62 Z3193 62),Z6861,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4523,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1450,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1450,Z1450⟩,⟨(R u62 Z2356 62),(R Z5833 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3441,Z7026,Z3441,Z3441⟩⟩,⟨⟨Z652,(R Z4769 u76 76),Z652,Z652⟩,⟨Z1720,Z5272,Z1720,Z1720⟩,⟨(R Z2608 u122 122),Z6152,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3666,Z7308,Z3666,Z3666⟩⟩,⟨⟨Z909,Z4924,Z909,Z909⟩,⟨Z1871,(R Z5521 u93 93),Z1871,Z1871⟩,⟨(R u126 Z2818 126),Z6488,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3873,Z7665,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3995 u76 76) u93 93),(R Z7768 u28 28),(R u1 Z12 1)⟩,⟨Z1044,(R Z4974 u93 93),Z1044,Z1044⟩,⟨Z1928,(R Z5559 u93 93),Z1928,Z1928⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6592 u111 111),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z259,(R Z4241 u120 120),Z259,Z259⟩,⟨Z1222,(R (R Z5092 u20 20) u84 84),Z1222,Z1222⟩,⟨(R u57 Z2089 57),(R Z5705 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6901 u75 75),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4635 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u63 Z1557 63),(R (R Z5178 u20 20) u84 84),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u63 Z2404 63),Z5910,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3503,Z7086,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1754,(R Z5423 u93 93),Z1754,Z1754⟩,⟨Z2667,Z6248,Z2667,Z2667⟩,⟨Z3738,(R (R Z7444 u28 28) u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4107 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,Z4996,Z1088,Z1088⟩,⟨Z1962,Z5600,Z1962,Z1962⟩,⟨(R u57 Z2945 57),Z6719,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z294,(R Z4359 u120 120),Z294,Z294⟩,⟨(R u90 Z1316 90),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5743 u117 117),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3351,(R Z6932 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z488 u76 76),(R Z4724 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1606,(R Z5223 u93 93),Z1606,Z1606⟩,⟨Z2507,Z6012,Z2507,Z2507⟩,⟨Z3572,(R (R Z7173 u75 75) u80 80),Z3572,Z3572⟩⟩,⟨⟨Z780,(R Z4876 u76 76),Z780,Z780⟩,⟨(R u107 (R u99 Z1808 99) 107),Z5448,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R Z2716 u84 84),(R Z6316 u80 80),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3784,Z7513,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4145 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1128 u94 94),Z5029,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1993 7),(R Z5639 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),(R Z6808 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4447,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1369,(R (R Z5131 u20 20) u84 84),Z1369,Z1369⟩,⟨(R Z2316 u61 61),(R Z5779 u117 117),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3390,Z6981,Z3390,Z3390⟩⟩,⟨⟨Z618,(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),Z618,Z618⟩,⟨Z1659,(R Z5243 u117 117),Z1659,Z1659⟩,⟨Z2584,Z6084,Z2584,Z2584⟩,⟨Z3617,(R (R Z7255 u28 28) u75 75),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4909 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R Z5500 u120 120),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨(R u62 Z2774 62),Z6416,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3833,Z7625,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4184 u20 20) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1167 71),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2053,(R Z5683 u117 117),Z2053,Z2053⟩,⟨(R u126 Z3198 126),Z6883,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4540 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1461,(R (R Z5151 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u62 Z2364 62),(R (R Z5847 u117 117) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3449,(R Z7048 u75 75),Z3449,Z3449⟩⟩,⟨⟨Z657,(R Z4777 u76 76),Z657,Z657⟩,⟨Z1729,(R Z5288 u117 117),Z1729,Z1729⟩,⟨Z2613,(R (R Z6176 u75 75) u80 80),Z2613,Z2613⟩,⟨Z3675,(R Z7333 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z935,Z4930,Z935,Z935⟩,⟨Z1888,(R Z5526 u93 93),Z1888,Z1888⟩,⟨(R u63 Z2827 63),Z6500,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3877,(R Z7695 u28 28),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4051 u20 20) u84 84),Z7789,(R u1 Z16 1)⟩,⟨(R Z1072 u117 117),Z4980,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1937,(R Z5566 u93 93),Z1937,Z1937⟩,⟨Z2888,Z6656,Z2888,Z2888⟩⟩,⟨⟨Z268,(R Z4313 u93 93),Z268,Z268⟩,⟨(R Z1232 u120 120),(R (R Z5097 u20 20) u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2157 u44 44),(R Z5713 u117 117),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3320,(R Z6908 u75 75),Z3320,Z3320⟩⟩,⟨⟨(R (R Z436 u75 75) u105 105),Z4644,(R (R Z436 u75 75) u105 105),(R (R Z436 u75 75) u105 105)⟩,⟨(R u63 Z1563 63),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u63 Z2417 63),Z5960,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3519,(R Z7108 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),(R Z4832 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R Z5429 u93 93),Z1758,Z1758⟩,⟨Z2672,Z6264,Z2672,Z2672⟩,⟨Z3754,(R (R (R Z7450 u28 28) u80 80) u111 111),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4116,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1101,Z5002,Z1101,Z1101⟩,⟨Z1968,Z5610,Z1968,Z1968⟩,⟨(R u121 Z2958 121),Z6746,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z298,(R Z4379 u93 93),Z298,Z298⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5116 u20 20) u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u108 Z2280 108),(R Z5750 u120 120),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3357,(R Z6937 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4737 u76 76) u93 93),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5228 u93 93),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u121 Z2535 121),Z6029,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,(R (R Z7200 u75 75) u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4885 u76 76) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,Z5456,Z1831,Z1831⟩,⟨Z2725,(R Z6348 u80 80),Z2725,Z2725⟩,⟨Z3805,Z7566,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4160 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),Z5034,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),Z5655,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6827,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4471,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1391 u75 75) u123 123),(R (R (R Z5135 u20 20) u84 84) u120 120),(R (R Z1391 u75 75) u123 123),(R (R Z1391 u75 75) u123 123)⟩,⟨(R Z2321 u61 61),(R Z5786 u120 120),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3417,(R Z6995 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z625,(R (R (R Z4758 u20 20) u76 76) u84 84),Z625,Z625⟩,⟨(R u1 Z1678 1),(R Z5254 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2590,Z6108,Z2590,Z2590⟩,⟨Z3633,(R Z7270 u75 75),Z3633,Z3633⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z4914 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1857,(R Z5511 u93 93),Z1857,Z1857⟩,⟨(R u62 Z2783 62),Z6444,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3859,(R Z7646 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z4199 u93 93),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R (R Z5063 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,(R Z5689 u117 117),Z2058,Z2058⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6887,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4560,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1471 u61 61),(R (R Z5155 u20 20) u84 84),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 Z2377 126),(R Z5854 u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3456,Z7055,Z3456,Z3456⟩⟩,⟨⟨Z677,(R (R Z4799 u76 76) u93 93),Z677,Z677⟩,⟨Z1736,(R Z5295 u120 120),Z1736,Z1736⟩,⟨(R Z2634 u35 35),(R Z6192 u75 75),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3691,(R Z7356 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R Z942 u20 20),Z4953,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1897,(R Z5532 u93 93),Z1897,Z1897⟩,⟨Z2831,(R Z6524 u111 111),Z2831,Z2831⟩,⟨Z3881,Z7725,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4064,Z7811,(R u65 Z21 65)⟩,⟨Z1076,Z4985,Z1076,Z1076⟩,⟨Z1951,(R (R Z5573 u93 93) u117 117),Z1951,Z1951⟩,⟨(R Z2902 u64 64),(R Z6680 u111 111),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z272,Z4320,Z272,Z272⟩,⟨(R u57 Z1248 57),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2173 108),(R Z5728 u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3326,Z6919,Z3326,Z3326⟩⟩,⟨⟨Z462,(R Z4664 u120 120),Z462,Z462⟩,⟨Z1584,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1584,Z1584⟩,⟨Z2458,Z5976,Z2458,Z2458⟩,⟨Z3527,(R Z7135 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R (R (R Z754 u75 75) u80 80) u111 111),(R Z4842 u76 76),(R (R (R Z754 u75 75) u80 80) u111 111),(R (R (R Z754 u75 75) u80 80) u111 111)⟩,⟨Z1762,Z5435,Z1762,Z1762⟩,⟨Z2680,Z6288,Z2680,Z2680⟩,⟨Z3759,(R Z7459 u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4131 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,(R Z5008 u117 117),Z1108,Z1108⟩,⟨Z1974,Z5625,Z1974,Z1974⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6764 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4407 u93 93) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1341,(R (R Z5121 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2297,Z5766,Z2297,Z2297⟩,⟨Z3375,(R Z6961 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z551,(R Z4741 u76 76),Z551,Z551⟩,⟨Z1637,(R (R Z5232 u93 93) u120 120),Z1637,Z1637⟩,⟨(R u121 Z2548 121),(R Z6044 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3595,(R Z7213 u75 75),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4891 u76 76) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u99 Z1845 99),(R Z5470 u120 120),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2735,(R Z6364 u28 28),Z2735,Z2735⟩,⟨Z3823,(R Z7589 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4172 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),Z5040,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,(R Z5660 u120 120),Z2030,Z2030⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6843 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4487,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1427,(R (R Z5141 u20 20) u84 84),Z1427,Z1427⟩,⟨(R (R Z2347 u105 105) u111 111),Z5821,(R (R Z2347 u105 105) u111 111),(R (R Z2347 u105 105) u111 111)⟩,⟨Z3427,Z7007,Z3427,Z3427⟩⟩,⟨⟨Z647,(R (R (R Z4763 u20 20) u76 76) u84 84),Z647,Z647⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5262,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2599,Z6128,Z2599,Z2599⟩,⟨Z3656,(R Z7295 u80 80),Z3656,Z3656⟩⟩,⟨⟨Z897,(R (R (R Z4918 u20 20) u84 84) u120 120),Z897,Z897⟩,⟨(R u108 Z1861 108),(R Z5516 u93 93),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u62 Z2790 62),Z6460,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3863,Z7654,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4221,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1191,(R (R Z5068 u20 20) u84 84),Z1191,Z1191⟩,⟨Z2071,(R Z5694 u117 117),Z2071,Z2071⟩,⟨(R u63 Z3231 63),(R Z6891 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4576 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 Z1509 62),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2386 126),(R Z5860 u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3471,(R Z7068 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4810 u76 76) u120 120),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1743,(R Z5303 u117 117),Z1743,Z1743⟩,⟨(R u99 Z2645 99),(R Z6216 u75 75),(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3707,Z7375,Z3707,Z3707⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z4962 u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1920 u117 117),(R (R Z5539 u93 93) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u63 Z2839 63),(R Z6549 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3885,(R Z7740 u28 28),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z7757 u28 28),(R u1 Z7 1)⟩,⟨Z1032,(R Z4969 u93 93),Z1032,Z1032⟩,⟨Z1925,(R (R Z5547 u93 93) u117 117),Z1925,Z1925⟩,⟨(R (R Z2874 u117 117) u120 120),Z6577,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4236,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1206,(R (R Z5089 u20 20) u84 84),Z1206,Z1206⟩,⟨(R Z2080 u120 120),Z5700,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3302 126),(R Z6898 u111 111),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4624,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1553,Z1553⟩,⟨(R u126 Z2394 126),Z5874,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3498,(R Z7080 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4818 u76 76) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1751,(R Z5419 u93 93),Z1751,Z1751⟩,⟨(R u99 Z2658 99),Z6240,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3733,(R (R Z7431 u80 80) u111 111),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4092,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,Z4992,Z1082,Z1082⟩,⟨Z1956,(R Z5595 u120 120),Z1956,Z1956⟩,⟨(R u57 Z2939 57),Z6712,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z291,Z4343,Z291,Z291⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5736,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3337,Z6926,Z3337,Z3337⟩⟩,⟨⟨Z484,(R (R Z4711 u117 117) u120 120),Z484,Z484⟩,⟨(R (R Z1603 u93 93) u127 127),Z5212,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u108 Z2491 108),Z5996,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3547,Z7150,Z3547,Z3547⟩⟩,⟨⟨Z775,(R (R Z4856 u76 76) u120 120),Z775,Z775⟩,⟨(R u107 (R u99 Z1799 99) 107),Z5444,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2706,(R Z6308 u80 80),Z2706,Z2706⟩,⟨Z3778,(R Z7491 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4140 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1124 u94 94),(R Z5017 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1986 7),(R Z5634 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),Z6794,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4431,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1363 u28 28),(R (R Z5127 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2308,(R Z5775 u117 117),Z2308,Z2308⟩,⟨Z3385,Z6976,Z3385,Z3385⟩⟩,⟨⟨Z606,(R Z4749 u76 76),Z606,Z606⟩,⟨(R (R Z1655 u80 80) u94 94),Z5240,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2576,(R Z6064 u28 28),Z2576,Z2576⟩,⟨Z3614,(R Z7239 u75 75),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4906 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1850 99),Z5492,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R Z2744 u61 61),Z6404,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3829,(R Z7596 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4179 u20 20) u84 84) u120 120),Z163,Z163⟩,⟨(R u71 Z1161 71),(R (R Z5051 u117 117) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2044,(R Z5669 u120 120),Z2044,Z2044⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6872,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4524,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1455,(R (R Z5146 u20 20) u84 84),Z1455,Z1455⟩,⟨(R u62 Z2358 62),(R Z5839 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3443,Z7029,Z3443,Z3443⟩⟩,⟨⟨Z653,(R (R Z4770 u76 76) u93 93),Z653,Z653⟩,⟨Z1723,(R Z5273 u117 117),Z1723,Z1723⟩,⟨(R Z2610 u122 122),(R Z6160 u111 111),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3668,Z7309,Z3668,Z3668⟩⟩,⟨⟨(R u90 Z910 90),Z4926,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1876,(R Z5522 u93 93),Z1876,Z1876⟩,⟨(R (R Z2821 u117 117) u120 120),Z6492,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3874,Z7680,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3999 u76 76),Z7771,(R u1 Z13 1)⟩,⟨Z1046,(R (R Z4975 u93 93) u117 117),Z1046,Z1046⟩,⟨Z1929,(R Z5560 u93 93),Z1929,Z1929⟩,⟨Z2882,Z6596,Z2882,Z2882⟩⟩,⟨⟨Z261,(R Z4243 u120 120),Z261,Z261⟩,⟨(R Z1229 u84 84),(R (R Z5094 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2105 u43 43),Z5709,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3317,(R Z6903 u75 75),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z418 65),(R Z4636 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1558,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1558,Z1558⟩,⟨(R u63 Z2409 63),Z5918,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3505,(R Z7097 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4823 u76 76) u93 93) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,(R Z5426 u93 93),Z1755,Z1755⟩,⟨Z2668,Z6252,Z2668,Z2668⟩,⟨Z3739,(R (R Z7445 u28 28) u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4108 u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1089,(R Z4998 u117 117),Z1089,Z1089⟩,⟨Z1963,Z5601,Z1963,Z1963⟩,⟨(R u57 Z2946 57),Z6720,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z295,(R Z4360 u120 120),Z295,Z295⟩,⟨(R u90 Z1317 90),(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5744 u120 120),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3352,(R Z6933 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z499,(R (R (R Z4733 u20 20) u76 76) u84 84),Z499,Z499⟩,⟨Z1608,(R Z5224 u93 93),Z1608,Z1608⟩,⟨(R u57 Z2509 57),(R Z6020 u111 111),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,(R Z7176 u75 75),Z3574,Z3574⟩⟩,⟨⟨Z783,(R Z4877 u76 76),Z783,Z783⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5450 u117 117),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6328 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3789,Z7520,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4148 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,Z5030,Z1129,Z1129⟩,⟨(R u7 Z1997 7),(R Z5640 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z6813,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z321 71),(R Z4455 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1372,(R (R Z5132 u20 20) u84 84),Z1372,Z1372⟩,⟨(R Z2318 u61 61),(R Z5780 u120 120),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3412,Z6983,Z3412,Z3412⟩⟩,⟨⟨Z620,(R (R (R Z4755 u20 20) u76 76) u84 84),Z620,Z620⟩,⟨(R u1 Z1666 1),(R Z5244 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2585,(R Z6092 u111 111),Z2585,Z2585⟩,⟨Z3618,(R Z7260 u75 75),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4910 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1854 99),(R (R Z5503 u117 117) u120 120),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u62 Z2777 62),Z6428,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3835,Z7632,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4195,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u71 Z1169 71),(R (R Z5060 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2054,(R Z5684 u120 120),Z2054,Z2054⟩,⟨(R u126 Z3201 126),(R Z6884 u75 75),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4541 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1464,(R (R Z5152 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u62 Z2365 62),(R Z5848 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3451,(R Z7051 u75 75),Z3451,Z3451⟩⟩,⟨⟨Z663,(R Z4778 u76 76),Z663,Z663⟩,⟨Z1732,(R Z5289 u120 120),Z1732,Z1732⟩,⟨Z2620,(R Z6180 u75 75),Z2620,Z2620⟩,⟨Z3677,Z7338,Z3677,Z3677⟩⟩,⟨⟨(R Z938 u20 20),(R Z4933 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1893,(R (R Z5528 u93 93) u117 117),Z1893,Z1893⟩,⟨Z2828,Z6504,Z2828,Z2828⟩,⟨Z3878,Z7699,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4052 u20 20) u84 84),Z7796,(R u1 Z17 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4981,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1948,(R (R Z5568 u93 93) u117 117),Z1948,Z1948⟩,⟨Z2897,(R Z6664 u111 111),Z2897,Z2897⟩⟩,⟨⟨Z269,(R Z4315 u93 93),Z269,Z269⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5098 u20 20) u84 84) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2159 u44 44),(R Z5714 u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3322,(R Z6911 u75 75),Z3322,Z3322⟩⟩,⟨⟨Z440,(R Z4659 u117 117),Z440,Z440⟩,⟨(R u63 Z1566 63),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2423 u43 43),(R Z5964 u75 75),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3521,Z7119,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4834 u76 76) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1759,Z5431,Z1759,Z1759⟩,⟨Z2674,Z6272,Z2674,Z2674⟩,⟨Z3756,(R (R Z7451 u28 28) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4121 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1103,Z5004,Z1103,Z1103⟩,⟨Z1971,Z5612,Z1971,Z1971⟩,⟨(R u121 Z2960 121),(R (R Z6754 u28 28) u75 75),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4380 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5117 u20 20) u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u108 Z2285 108),Z5762,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3359,(R Z6944 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z519 u43 43),(R Z4738 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5229 u93 93),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u121 Z2541 121),Z6032,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,(R Z7203 u75 75),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4886 u76 76) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1834,(R Z5461 u120 120),Z1834,Z1834⟩,⟨Z2726,Z6352,Z2726,Z2726⟩,⟨Z3806,(R Z7568 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4163 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),Z5036,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5656,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u108 Z3114 108),Z6837,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u71 Z326 71),Z4472,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1393 u75 75) u123 123),(R (R Z5136 u20 20) u84 84),(R (R Z1393 u75 75) u123 123),(R (R Z1393 u75 75) u123 123)⟩,⟨(R (R Z2342 u105 105) u111 111),Z5817,(R (R Z2342 u105 105) u111 111),(R (R Z2342 u105 105) u111 111)⟩,⟨Z3422,(R Z6996 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z629,(R (R (R Z4760 u20 20) u76 76) u84 84),Z629,Z629⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5255 u120 120),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2593,(R Z6112 u80 80),Z2593,Z2593⟩,⟨Z3635,(R Z7285 u75 75),Z3635,Z3635⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4915 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u108 Z1858 108),(R Z5513 u93 93),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u62 Z2786 62),Z6448,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3860,(R Z7647 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4203,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1175 71),(R (R Z5065 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2061,(R Z5690 u120 120),Z2061,Z2061⟩,⟨(R u63 Z3228 63),Z6888,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4564,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1472 u61 61),(R (R Z5165 u20 20) u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2380 126),Z5855,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3458,Z7056,Z3458,Z3458⟩⟩,⟨⟨Z678,(R Z4800 u76 76),Z678,Z678⟩,⟨Z1739,Z5296,Z1739,Z1739⟩,⟨Z2635,(R (R Z6196 u28 28) u75 75),Z2635,Z2635⟩,⟨Z3694,(R Z7357 u28 28),Z3694,Z3694⟩⟩,⟨⟨Z943,Z4954,Z943,Z943⟩,⟨Z1899,(R Z5535 u93 93),Z1899,Z1899⟩,⟨(R u63 Z2833 63),Z6532,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3882,Z7732,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4067 u93 93),(R Z7815 u111 111),(R u65 Z22 65)⟩,⟨Z1077,(R Z4987 u117 117),Z1077,Z1077⟩,⟨Z1952,(R (R Z5574 u93 93) u120 120),Z1952,Z1952⟩,⟨(R Z2904 u64 64),Z6681,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z287,Z4328,Z287,Z287⟩,⟨(R u57 Z1253 57),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2175 108),(R Z5729 u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3327,Z6920,Z3327,Z3327⟩⟩,⟨⟨(R Z464 u26 26),Z4668,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1585,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1585,Z1585⟩,⟨Z2463,Z5980,Z2463,Z2463⟩,⟨Z3528,Z7139,Z3528,Z3528⟩⟩,⟨⟨Z764,(R (R Z4845 u76 76) u117 117),Z764,Z764⟩,⟨Z1764,Z5437,Z1764,Z1764⟩,⟨Z2683,Z6292,Z2683,Z2683⟩,⟨Z3762,(R Z7466 u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4132 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R Z5009 u120 120),Z1114,Z1114⟩,⟨Z1975,Z5626,Z1975,Z1975⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6777,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4408 u93 93) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1352,(R (R Z5122 u20 20) u84 84),Z1352,Z1352⟩,⟨Z2299,Z5768,Z2299,Z2299⟩,⟨Z3376,Z6965,Z3376,Z3376⟩⟩,⟨⟨Z557,(R Z4743 u76 76),Z557,Z557⟩,⟨Z1639,(R Z5233 u93 93),Z1639,Z1639⟩,⟨(R Z2556 u117 117),Z6048,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3596,(R (R Z7217 u28 28) u75 75),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z840 65),(R Z4892 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 (R u99 Z1846 99) 108),Z5471,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2738,Z6380,Z2738,Z2738⟩,⟨Z3824,(R Z7591 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4173 u20 20) u84 84) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5043 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2036,Z5661,Z2036,Z2036⟩,⟨(R u62 Z3189 62),(R Z6846 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4491,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u90 Z1433 90),(R (R Z5142 u20 20) u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2348,(R Z5825 u120 120),Z2348,Z2348⟩,⟨Z3428,Z7011,Z3428,Z3428⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5264 u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2602,(R Z6132 u28 28),Z2602,Z2602⟩,⟨Z3661,(R (R Z7297 u28 28) u80 80),Z3661,Z3661⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4919 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u108 Z1862 108),(R (R Z5517 u93 93) u117 117),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u62 Z2792 62),Z6472,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3864,(R Z7657 u111 111),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4223,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1197,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1197,Z1197⟩,⟨Z2074,(R Z5695 u120 120),Z2074,Z2074⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6892,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4579 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 Z1510 62),(R (R (R Z5169 u20 20) u84 84) u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2388 126),(R (R Z5863 u117 117) u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3472,(R Z7069 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4811 u76 76),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1744,(R Z5304 u120 120),Z1744,Z1744⟩,⟨Z2646,(R (R Z6224 u75 75) u111 111),Z2646,Z2646⟩,⟨Z3708,Z7390,Z3708,Z3708⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z4964,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1921 u117 117),(R Z5543 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u63 Z2840 63),(R Z6552 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3886,(R Z7742 u28 28),Z3886,Z3886⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35945 ok35945)
